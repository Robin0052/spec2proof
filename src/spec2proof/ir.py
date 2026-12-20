"""Intermediate representation shared by parser, generators and verifiers."""

from __future__ import annotations

from dataclasses import asdict, dataclass, field
from typing import Any, Callable, Dict, List, Optional, Tuple


@dataclass
class Template:
    """One provable function in the catalog."""

    id: str
    name: str
    summary: str  # mathematical statement of the spec, in words/symbols
    aliases: Tuple[str, ...]
    args: Tuple[str, ...]
    python_impl: str  # complete `def ...` source
    lean_code: str  # definition + theorems (Lean 4 core, no Mathlib)
    spec_predicate: Callable[..., bool]  # spec_predicate(result, *args) -> bool
    domains: Tuple[Tuple[Any, ...], ...]  # bounded-exhaustive values per arg
    examples: Tuple[Tuple[Tuple[Any, ...], Any], ...]  # (args, expected)
    domain_note: str = ""


@dataclass
class ParseResult:
    template_id: str
    spec_text: str
    confidence: float
    matched_phrases: List[str] = field(default_factory=list)
    params: Dict[str, Any] = field(default_factory=dict)
    alternatives: List[Dict[str, Any]] = field(default_factory=list)
    ambiguous: bool = False


@dataclass
class CheckResult:
    name: str
    status: str  # proven | counterexample | unknown | unavailable | passed | failed | skipped
    detail: str = ""
    counterexample: Optional[Dict[str, Any]] = None
    cases_checked: Optional[int] = None
    elapsed_ms: Optional[float] = None

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


@dataclass
class VerificationResult:
    spec_text: str
    template_id: str
    template_name: str
    confidence: float
    params: Dict[str, Any] = field(default_factory=dict)
    checks: List[CheckResult] = field(default_factory=list)
    artifacts: Dict[str, str] = field(default_factory=dict)  # python_code / lean_code text

    @property
    def z3_status(self) -> str:
        for c in self.checks:
            if c.name == "z3":
                return c.status
        return "unavailable"

    @property
    def proven(self) -> bool:
        """Proven by Z3 (sound SMT check). Lean status is reported separately."""
        return self.z3_status == "proven"

    def to_dict(self) -> Dict[str, Any]:
        return {
            "spec_text": self.spec_text,
            "template_id": self.template_id,
            "template_name": self.template_name,
            "confidence": self.confidence,
            "params": self.params,
            "proven_by_z3": self.proven,
            "checks": [c.to_dict() for c in self.checks],
            "artifacts": self.artifacts,
        }
