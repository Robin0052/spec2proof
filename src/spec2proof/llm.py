"""Optional LLM translator with a Z3-guided repair loop.

Disabled by default: the deterministic parser + catalog works fully offline.
If ``SPEC2PROOF_LLM_API_KEY`` (or ``OPENAI_API_KEY``) is set, an
OpenAI-compatible chat endpoint is used to translate *unseen* specs into an
arithmetic expression + properties, which are then verified with Z3 exactly
like ``--expr`` specs. A failed verification (with counterexample) is fed
back to the model and the attempt repeats, up to ``max_attempts``.

The HTTP transport is injectable so the repair loop is unit-testable offline.
"""

from __future__ import annotations

import json
import os
import urllib.request
from dataclasses import dataclass
from typing import Any, Callable, Dict, List, Optional

from .ir import CheckResult
from .z3_verify import python_expr_fn, verify_expr_properties

Transport = Callable[[List[Dict[str, str]], str], str]


_LOOPBACK_HOSTS = {"localhost", "127.0.0.1", "::1"}


def _validate_base_url(base_url: str) -> None:
    """Refuse to send an API key over plaintext HTTP to a non-loopback host.

    HTTPS is always allowed; HTTP is allowed only for loopback endpoints
    (e.g. a local Ollama/LM-Studio server). Anything else raises ValueError.
    """
    from urllib.parse import urlsplit

    parts = urlsplit(base_url)
    if parts.scheme == "https" and parts.hostname:
        return
    if parts.scheme == "http" and (parts.hostname or "").lower() in _LOOPBACK_HOSTS:
        return
    raise ValueError(
        f"refusing insecure LLM endpoint {base_url!r}: use https, or http "
        f"only for loopback hosts {sorted(_LOOPBACK_HOSTS)}")


@dataclass
class LLMConfig:
    api_key: str
    model: str = "gpt-4o-mini"
    base_url: str = "https://api.openai.com/v1"

    def __post_init__(self):
        _validate_base_url(self.base_url)

    @classmethod
    def from_env(cls) -> Optional["LLMConfig"]:
        key = os.environ.get("SPEC2PROOF_LLM_API_KEY") or os.environ.get("OPENAI_API_KEY")
        if not key:
            return None
        return cls(
            api_key=key,
            model=os.environ.get("SPEC2PROOF_LLM_MODEL", "gpt-4o-mini"),
            base_url=os.environ.get("SPEC2PROOF_LLM_BASE_URL", "https://api.openai.com/v1"),
        )


def _http_transport(messages: List[Dict[str, str]], model: str, config: LLMConfig) -> str:
    body = json.dumps({"model": model, "messages": messages, "temperature": 0}).encode()
    req = urllib.request.Request(
        f"{config.base_url.rstrip('/')}/chat/completions", data=body,
        headers={"Authorization": f"Bearer {config.api_key}",
                 "Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=60) as resp:  # noqa: S310 - user-configured endpoint
        data = json.loads(resp.read().decode())
    return data["choices"][0]["message"]["content"]


def _parse_json_obj(text: str) -> Dict[str, Any]:
    text = text.strip()
    if text.startswith("```"):
        text = text.strip("`")
        if text.startswith("json"):
            text = text[4:]
    start, end = text.find("{"), text.rfind("}")
    if start >= 0 and end > start:
        text = text[start:end + 1]
    return json.loads(text)


class LLMTranslator:
    def __init__(self, config: LLMConfig, transport: Optional[Transport] = None):
        self.config = config
        self._transport = transport or (
            lambda msgs, model: _http_transport(msgs, model, config))

    def translate_with_repair(self, spec_text: str, max_attempts: int = 3) -> Dict[str, Any]:
        """Return dict with expr/args/properties/check/attempts, or raise RuntimeError."""
        messages: List[Dict[str, str]] = [
            {"role": "system", "content":
             "You translate integer-function specs to JSON only: "
             '{"name": "f", "args": ["x"], "expr": "x*x+1", '
             '"properties": ["f(x) >= 0"]}. '
             "expr may use + - * // % abs min max over the args. "
             "properties are arithmetic statements over f(...) calls."},
            {"role": "user", "content": spec_text},
        ]
        last_error = "no attempt made"
        for attempt in range(1, max_attempts + 1):
            raw = self._transport(messages, self.config.model)
            try:
                obj = _parse_json_obj(raw)
                name, args, expr, props = obj["name"], list(obj["args"]), obj["expr"], list(obj["properties"])
                check: CheckResult = verify_expr_properties(expr, args, props, name)
            except Exception as e:
                last_error = f"attempt {attempt}: unusable model output ({type(e).__name__}: {e})"
                messages.append({"role": "assistant", "content": raw})
                messages.append({"role": "user", "content":
                                 f"That output could not be verified: {last_error}. "
                                 "Reply with corrected JSON only."})
                continue
            if check.status == "proven":
                # sanity: the expression compiles and runs as Python
                fn = python_expr_fn(expr, args)
                messages.append({"role": "assistant", "content": raw})
                return {"name": name, "args": args, "expr": expr, "properties": props,
                        "check": check, "attempts": attempt, "python_fn": fn}
            last_error = (f"attempt {attempt}: Z3 status={check.status}; "
                          f"counterexample={check.counterexample}")
            messages.append({"role": "assistant", "content": raw})
            messages.append({"role": "user", "content":
                             f"Z3 refuted those properties with counterexample "
                             f"{check.counterexample}. Fix the expr/properties and "
                             "reply with corrected JSON only."})
        raise RuntimeError(f"LLM repair loop failed after {max_attempts} attempts: {last_error}")
