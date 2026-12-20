"""Plain-English spec -> template matching (deterministic, offline, no LLM).

Matching strategy, in order:
1. exact template id/name match (underscores/hyphens/spaces normalised);
2. alias phrase substring match (longest phrase wins);
3. keyword-token overlap score, used both as fallback and to report
   confidence + runner-up alternatives. Low confidence raises instead of
   guessing silently.
"""

from __future__ import annotations

import re
import unicodedata
from typing import Any, Dict, List

from .catalog import TEMPLATES, BY_ID
from .ir import ParseResult


class UnknownSpecError(ValueError):
    pass


_STOP = set(
    "a an the of to is returns return returning computes compute write create function "
    "that given for with integer int integers number numbers value values three two list "
    "all in on and or if iff true false".split()
)


def _norm(text: str) -> str:
    text = unicodedata.normalize("NFKC", text).lower()
    text = text.replace("_", " ").replace("-", " ")
    text = re.sub(r"[^a-z0-9 ]+", " ", text)
    return re.sub(r"\s+", " ", text).strip()


def _tokens(text: str) -> set:
    return {t for t in _norm(text).split() if t not in _STOP}


def _extract_params(spec_text: str, template_id: str) -> Dict[str, Any]:
    params: Dict[str, Any] = {}
    if template_id == "clamp":
        m = re.search(r"between\s+(-?\d+)(?:\s*(?:and|,|to)\s*(-?\d+))?", spec_text)
        if m:
            params["lo"] = int(m.group(1))
            if m.group(2) is not None:
                params["hi"] = int(m.group(2))
        m2 = re.search(r"\[\s*(-?\d+)\s*,\s*(-?\d+)\s*\]", spec_text)
        if m2:
            params["lo"], params["hi"] = int(m2.group(1)), int(m2.group(2))
    return params


def parse_spec(spec_text: str) -> ParseResult:
    if not spec_text or not spec_text.strip():
        raise UnknownSpecError("empty specification")

    norm = _norm(spec_text)

    # 1. exact id/name
    for t in TEMPLATES:
        if norm == _norm(t.id) or norm == _norm(t.name):
            return ParseResult(t.id, spec_text, 1.0, [t.id],
                               _extract_params(spec_text, t.id))

    # 2. alias phrase substring
    phrase_hits = []
    for t in TEMPLATES:
        for alias in t.aliases:
            a = _norm(alias)
            if a and a in norm:
                phrase_hits.append((len(a), t.id, alias))
    if phrase_hits:
        phrase_hits.sort(reverse=True)
        _, best_id, best_alias = phrase_hits[0]
        best_len = phrase_hits[0][0]
        alts = [{"template_id": tid, "alias": al, "phrase_length": ln}
                for ln, tid, al in phrase_hits[1:] if tid != best_id][:3]
        ambiguous = bool(alts) and alts[0]["phrase_length"] == best_len
        matched = [al for _, tid, al in phrase_hits if tid == best_id]
        return ParseResult(best_id, spec_text, 0.95 if not ambiguous else 0.7,
                           matched, _extract_params(spec_text, best_id),
                           alternatives=alts, ambiguous=ambiguous)

    # 3. token overlap fallback
    spec_tokens = _tokens(spec_text)
    scored = []
    for t in TEMPLATES:
        alias_tokens = set()
        for alias in t.aliases:
            alias_tokens |= _tokens(alias)
        alias_tokens |= _tokens(t.id)
        inter = spec_tokens & alias_tokens
        score = len(inter) / max(1, len(alias_tokens))
        scored.append((score, t.id, sorted(inter)))
    scored.sort(reverse=True)
    best_score, best_id, matched = scored[0]
    if best_score < 0.34 or not matched:
        known = ", ".join(t.id for t in TEMPLATES)
        raise UnknownSpecError(
            f"could not match specification {spec_text!r} to a known template "
            f"(best token overlap {best_score:.2f} for {best_id!r}). "
            f"Known templates: {known}. Try e.g. 'maximum of two integers', "
            f"'clamp x between 0 and 255', or 'absolute value of an integer'."
        )
    ambiguous = len(scored) > 1 and scored[1][0] >= best_score - 0.05
    alts = [{"template_id": tid, "score": round(s, 3)} for s, tid, _ in scored[1:4]]
    return ParseResult(best_id, spec_text, round(best_score, 3), matched,
                       _extract_params(spec_text, best_id),
                       alternatives=alts, ambiguous=ambiguous)


def template_or_raise(template_id: str):
    try:
        return BY_ID[template_id]
    except KeyError:
        known = ", ".join(t.id for t in TEMPLATES)
        raise UnknownSpecError(f"unknown template {template_id!r}; known: {known}")
