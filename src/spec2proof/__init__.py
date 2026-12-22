"""Spec2Proof: plain-English specs -> verified Python + Lean 4 + Z3 proofs."""

from .ir import ParseResult, VerificationResult
from .pipeline import prove_spec

__all__ = ["ParseResult", "VerificationResult", "prove_spec"]
__version__ = "0.2.0"
