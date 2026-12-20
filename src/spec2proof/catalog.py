"""Catalog of provable templates.

Each template bundles: English aliases (for the NL parser), a reference
Python implementation, a Lean 4 development (definition + proof, core Lean
only -- no Mathlib), an independent mathematical spec predicate, bounded
test domains, and worked examples. Z3 encodings live in ``z3_verify.py``
keyed by template id.

Lean proof style: definitions use explicit ``if`` so every theorem closes
with ``by_cases`` + ``simp``/``rw [if_pos/if_neg]`` + ``omega`` (all in Lean
core -- verified against Lean 4.37; ``split_ifs`` is NOT core). List/Nat
templates use structural induction.
"""

from __future__ import annotations

import math
from typing import Any, List

from .ir import Template

SMALL = (-5, -2, -1, 0, 1, 2, 5)


def _list_domain() -> List[List[int]]:
    vals = ([], [0], [1], [2], [-1], [1, 2], [0, 0], [-2, 3], [5, -1, 2], [1, 2, 3, 4])
    return [list(v) for v in vals]


TEMPLATES = [
    Template(
        id="max2",
        name="max2",
        summary="max2(a, b) >= a, max2(a, b) >= b, and max2(a, b) = a or max2(a, b) = b",
        aliases=(
            "max2", "max of two", "maximum of two", "maximum of a and b",
            "larger of two", "largest of two", "max of a and b", "bigger of two",
        ),
        args=("a", "b"),
        python_impl='''def max2(a: int, b: int) -> int:
    """Return the larger of two integers."""
    return a if a >= b else b
''',
        lean_code='''def max2 (a b : Int) : Int := if a >= b then a else b

theorem max2_ge_left (a b : Int) : a <= max2 a b := by
  unfold max2
  by_cases h : a >= b <;> simp [h] <;> omega

theorem max2_ge_right (a b : Int) : b <= max2 a b := by
  unfold max2
  by_cases h : a >= b <;> simp [h] <;> omega

theorem max2_spec (a b : Int) :
    a <= max2 a b ∧ b <= max2 a b ∧ (max2 a b = a ∨ max2 a b = b) := by
  unfold max2
  by_cases h : a >= b
  · rw [if_pos h]
    exact ⟨by omega, h, Or.inl rfl⟩
  · rw [if_neg h]
    exact ⟨by omega, by omega, Or.inr rfl⟩

#print axioms max2_spec
''',
        spec_predicate=lambda r, a, b: r >= a and r >= b and (r == a or r == b),
        domains=(SMALL, SMALL),
        examples=(((3, 7), 7), ((-2, -9), -2), ((5, 5), 5)),
    ),
    Template(
        id="min2",
        name="min2",
        summary="min2(a, b) <= a, min2(a, b) <= b, and min2(a, b) = a or min2(a, b) = b",
        aliases=(
            "min2", "min of two", "minimum of two", "minimum of a and b",
            "smaller of two", "smallest of two", "min of a and b",
        ),
        args=("a", "b"),
        python_impl='''def min2(a: int, b: int) -> int:
    """Return the smaller of two integers."""
    return a if a <= b else b
''',
        lean_code='''def min2 (a b : Int) : Int := if a <= b then a else b

theorem min2_le_left (a b : Int) : min2 a b <= a := by
  unfold min2
  by_cases h : a <= b <;> simp [h] <;> omega

theorem min2_le_right (a b : Int) : min2 a b <= b := by
  unfold min2
  by_cases h : a <= b <;> simp [h] <;> omega

theorem min2_spec (a b : Int) :
    min2 a b <= a ∧ min2 a b <= b ∧ (min2 a b = a ∨ min2 a b = b) := by
  unfold min2
  by_cases h : a <= b
  · rw [if_pos h]
    exact ⟨by omega, h, Or.inl rfl⟩
  · rw [if_neg h]
    exact ⟨by omega, by omega, Or.inr rfl⟩

#print axioms min2_spec
''',
        spec_predicate=lambda r, a, b: r <= a and r <= b and (r == a or r == b),
        domains=(SMALL, SMALL),
        examples=(((3, 7), 3), ((-2, -9), -9), ((5, 5), 5)),
    ),
    Template(
        id="clamp",
        name="clamp",
        summary=(
            "For lo <= hi: lo <= clamp(x, lo, hi) <= hi; clamp = lo when x < lo, "
            "clamp = hi when x > hi, and clamp = x when lo <= x <= hi"
        ),
        aliases=(
            "clamp", "clamp_int", "clamp x between", "limit x between",
            "restrict x between", "clip x between", "clamp between",
            "bounded between", "within bounds", "constrain between",
        ),
        args=("x", "lo", "hi"),
        python_impl='''def clamp(x: int, lo: int, hi: int) -> int:
    """Clamp ``x`` into the interval [lo, hi] (requires lo <= hi)."""
    if lo > hi:
        raise ValueError("clamp requires lo <= hi")
    if x < lo:
        return lo
    if x > hi:
        return hi
    return x
''',
        lean_code='''def clampInt (x lo hi : Int) : Int :=
  if x < lo then lo else if x > hi then hi else x

theorem clamp_ge_lo {x lo hi : Int} (h : lo <= hi) : lo <= clampInt x lo hi := by
  unfold clampInt
  by_cases c1 : x < lo <;> by_cases c2 : x > hi <;> simp [c1, c2] <;> omega

theorem clamp_le_hi {x lo hi : Int} (h : lo <= hi) : clampInt x lo hi <= hi := by
  unfold clampInt
  by_cases c1 : x < lo <;> by_cases c2 : x > hi <;> simp [c1, c2] <;> omega

theorem clamp_of_lt {x lo hi : Int} (h : x < lo) : clampInt x lo hi = lo := by
  unfold clampInt
  by_cases c2 : x > hi <;> simp [h, c2]

theorem clamp_of_gt {x lo hi : Int} (hle : lo <= hi) (h : x > hi) :
    clampInt x lo hi = hi := by
  unfold clampInt
  by_cases c1 : x < lo <;> simp [c1, h] <;> omega

theorem clamp_of_mem {x lo hi : Int} (h1 : lo <= x) (h2 : x <= hi) :
    clampInt x lo hi = x := by
  unfold clampInt
  by_cases c1 : x < lo <;> by_cases c2 : x > hi <;> simp [c1, c2] <;> omega

theorem clamp_spec {x lo hi : Int} (h : lo <= hi) :
    lo <= clampInt x lo hi ∧ clampInt x lo hi <= hi := by
  exact ⟨clamp_ge_lo h, clamp_le_hi h⟩

#print axioms clamp_spec
''',
        spec_predicate=lambda r, x, lo, hi: (
            lo <= r <= hi
            and (r == lo if x < lo else r == hi if x > hi else r == x)
        ),
        domains=(SMALL, (-2, 0, 1), (0, 2, 5)),
        examples=(((300, 0, 255), 255), ((-5, 0, 255), 0), ((42, 0, 255), 42)),
        domain_note="bounded domains keep lo <= hi; out-of-order triples are rejected by the impl",
    ),
    Template(
        id="abs_val",
        name="abs_val",
        summary="abs_val(x) >= 0, and abs_val(x) = x or abs_val(x) = -x (abs_val(x) = |x|)",
        aliases=(
            "abs_val", "absolute value", "abs value", "magnitude of",
            "absolute of", "abs of", "absolute value of", "modulus of",
        ),
        args=("x",),
        python_impl='''def abs_val(x: int) -> int:
    """Return |x|."""
    return x if x >= 0 else -x
''',
        lean_code='''def absInt (x : Int) : Int := if x >= 0 then x else -x

theorem absInt_nonneg (x : Int) : 0 <= absInt x := by
  unfold absInt
  by_cases h : x >= 0 <;> simp [h] <;> omega

theorem absInt_spec (x : Int) :
    0 <= absInt x ∧ (absInt x = x ∨ absInt x = -x) := by
  unfold absInt
  by_cases h : x >= 0
  · rw [if_pos h]
    exact ⟨by omega, Or.inl rfl⟩
  · rw [if_neg h]
    exact ⟨by omega, Or.inr rfl⟩

theorem absInt_of_nonneg {x : Int} (h : 0 <= x) : absInt x = x := by
  unfold absInt
  by_cases c : x >= 0 <;> simp [c] <;> omega

#print axioms absInt_spec
''',
        spec_predicate=lambda r, x: r >= 0 and (r == x or r == -x),
        domains=(SMALL,),
        examples=(((7,), 7), ((-7,), 7), ((0,), 0)),
    ),
    Template(
        id="sign",
        name="sign",
        summary="sign(x) = -1 if x < 0, 0 if x = 0, 1 if x > 0; and -1 <= sign(x) <= 1",
        aliases=(
            "sign", "signum", "sign of", "signum of", "sign function",
            "negative zero or positive", "sgn",
        ),
        args=("x",),
        python_impl='''def sign(x: int) -> int:
    """Return -1, 0 or 1 according to the sign of ``x``."""
    if x < 0:
        return -1
    if x > 0:
        return 1
    return 0
''',
        lean_code='''def signInt (x : Int) : Int :=
  if x < 0 then -1 else if x > 0 then 1 else 0

theorem signInt_neg {x : Int} (h : x < 0) : signInt x = -1 := by
  unfold signInt
  by_cases c1 : x < 0 <;> by_cases c2 : x > 0 <;> simp [c1, c2] <;> omega

theorem signInt_zero {x : Int} (h : x = 0) : signInt x = 0 := by
  unfold signInt
  by_cases c1 : x < 0 <;> by_cases c2 : x > 0 <;> simp [c1, c2] <;> omega

theorem signInt_pos {x : Int} (h : x > 0) : signInt x = 1 := by
  unfold signInt
  by_cases c1 : x < 0 <;> by_cases c2 : x > 0 <;> simp [c1, c2] <;> omega

theorem signInt_bounds (x : Int) : -1 <= signInt x ∧ signInt x <= 1 := by
  unfold signInt
  by_cases c1 : x < 0 <;> by_cases c2 : x > 0 <;> simp [c1, c2] <;> omega

#print axioms signInt_bounds
''',
        spec_predicate=lambda r, x: (
            -1 <= r <= 1
            and (r == -1 if x < 0 else r == 1 if x > 0 else r == 0)
        ),
        domains=(SMALL,),
        examples=(
            ((-12,), -1),
            ((0,), 0),
            ((9,), 1),
        ),
    ),
    Template(
        id="is_even",
        name="is_even",
        summary="is_even(n) is true iff there exists an integer k with n = 2k (equivalently n % 2 = 0)",
        aliases=(
            "is_even", "even", "is even", "check even", "parity even",
            "divisible by 2", "divisible by two",
        ),
        args=("n",),
        python_impl='''def is_even(n: int) -> bool:
    """Return True iff ``n`` is even."""
    return n % 2 == 0
''',
        lean_code='''def isEvenInt (n : Int) : Bool := decide (n % 2 = 0)

theorem isEvenInt_spec (n : Int) : isEvenInt n = true ↔ ∃ k : Int, n = 2 * k := by
  constructor
  · intro h
    have h2 : n % 2 = 0 := by simpa [isEvenInt] using h
    exact ⟨n / 2, by omega⟩
  · rintro ⟨k, rfl⟩
    have h2 : (2 * k) % 2 = 0 := by omega
    simpa [isEvenInt] using h2

#print axioms isEvenInt_spec
''',
        spec_predicate=lambda r, n: bool(r) == (n % 2 == 0),
        domains=((-6, -3, -1, 0, 1, 2, 4, 7),),
        examples=(((4,), True), ((7,), False), ((0,), True)),
    ),
    Template(
        id="median3",
        name="median3",
        summary=(
            "median3(a, b, c) is the middle value: it equals a, b or c, and for every "
            "ordering of a, b, c it picks the middle one (e.g. a <= b <= c -> median = b)"
        ),
        aliases=(
            "median3", "median of three", "median of a b c", "middle of three",
            "median of three numbers", "middle value of three", "median",
        ),
        args=("a", "b", "c"),
        python_impl='''def median3(a: int, b: int, c: int) -> int:
    """Return the median (middle value) of three integers."""
    if a <= b:
        if b <= c:
            return b
        return c if a <= c else a
    if a <= c:
        return a
    return c if b <= c else b
''',
        lean_code='''def median3 (a b c : Int) : Int :=
  if a <= b then
    if b <= c then b
    else if a <= c then c else a
  else if a <= c then a
  else if b <= c then c else b

theorem median3_abc {a b c : Int} (h1 : a <= b) (h2 : b <= c) : median3 a b c = b := by
  unfold median3
  by_cases c1 : a <= b <;> by_cases c2 : b <= c <;> by_cases c3 : a <= c <;> simp [c1, c2, c3] <;> omega

theorem median3_acb {a b c : Int} (h1 : a <= c) (h2 : c <= b) : median3 a b c = c := by
  unfold median3
  by_cases c1 : a <= b <;> by_cases c2 : b <= c <;> by_cases c3 : a <= c <;> simp [c1, c2, c3] <;> omega

theorem median3_cab {a b c : Int} (h1 : c <= a) (h2 : a <= b) : median3 a b c = a := by
  unfold median3
  by_cases c1 : a <= b <;> by_cases c2 : b <= c <;> by_cases c3 : a <= c <;> simp [c1, c2, c3] <;> omega

theorem median3_bac {a b c : Int} (h1 : b <= a) (h2 : a <= c) : median3 a b c = a := by
  unfold median3
  by_cases c1 : a <= b <;> by_cases c2 : b <= c <;> by_cases c3 : a <= c <;> simp [c1, c2, c3] <;> omega

theorem median3_bca {a b c : Int} (h1 : b <= c) (h2 : c <= a) : median3 a b c = c := by
  unfold median3
  by_cases c1 : a <= b <;> by_cases c2 : b <= c <;> by_cases c3 : a <= c <;> simp [c1, c2, c3] <;> omega

theorem median3_cba {a b c : Int} (h1 : c <= b) (h2 : b <= a) : median3 a b c = b := by
  unfold median3
  by_cases c1 : a <= b <;> by_cases c2 : b <= c <;> by_cases c3 : a <= c <;> simp [c1, c2, c3] <;> omega

theorem median3_mem (a b c : Int) :
    median3 a b c = a ∨ median3 a b c = b ∨ median3 a b c = c := by
  unfold median3
  by_cases c1 : a <= b <;> by_cases c2 : b <= c <;> by_cases c3 : a <= c <;> simp [c1, c2, c3]

#print axioms median3_mem
''',
        spec_predicate=lambda r, a, b, c: r == sorted([a, b, c])[1],
        domains=((-1, 0, 2), (-1, 0, 2), (-1, 0, 2)),
        examples=(((1, 2, 3), 2), ((3, 1, 2), 2), ((9, 9, 1), 9), ((-5, 0, 5), 0)),
    ),
    Template(
        id="sum_list",
        name="sum_list",
        summary=(
            "sum_list(xs) = xs[0] + ... + xs[n-1] for a list of integers "
            "(0 for the empty list); a list of non-negative integers has a non-negative sum"
        ),
        aliases=(
            "sum_list", "sum of list", "sum of all elements", "sum of elements",
            "sum all elements in list", "list sum", "total of list",
            "sum of integers in a list", "sum of a list",
        ),
        args=("xs",),
        python_impl='''def sum_list(xs: list) -> int:
    """Return the sum of a list of integers (0 for the empty list)."""
    total = 0
    for x in xs:
        total += x
    return total
''',
        lean_code='''def sumList : List Int -> Int
  | [] => 0
  | x :: xs => x + sumList xs

theorem sumList_nil : sumList [] = 0 := rfl

theorem sumList_cons (x : Int) (xs : List Int) :
    sumList (x :: xs) = x + sumList xs := rfl

theorem sumList_nonneg (xs : List Int) (h : ∀ x, x ∈ xs -> 0 <= x) :
    0 <= sumList xs := by
  induction xs with
  | nil => simp [sumList]
  | cons y ys ih =>
    have hy : 0 <= y := h y (by simp)
    have hys : ∀ x, x ∈ ys -> 0 <= x :=
      fun x hx => h x (List.mem_cons_of_mem y hx)
    have ih' := ih hys
    simp only [sumList]
    omega

#print axioms sumList_nonneg
''',
        spec_predicate=lambda r, xs: r == sum(xs),
        domains=(tuple(_list_domain()),),
        examples=(
            (([],), 0),
            (([1, 2, 3],), 6),
        ),
        domain_note="lists here are Python lists of ints; Lean uses List Int",
    ),
    Template(
        id="factorial",
        name="factorial",
        summary=(
            "factorial(n) = n! for n >= 0 (0! = 1, factorial(n+1) = (n+1) * factorial(n)); "
            "factorial(n) is always positive"
        ),
        aliases=(
            "factorial", "fact", "factorial of", "n factorial", "factorial function",
        ),
        args=("n",),
        python_impl='''def factorial(n: int) -> int:
    """Return n! for n >= 0."""
    if n < 0:
        raise ValueError("factorial is defined for n >= 0")
    result = 1
    for k in range(2, n + 1):
        result *= k
    return result
''',
        lean_code='''def fact : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_zero : fact 0 = 1 := rfl

theorem fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => simp [fact]
  | succ k ih =>
    simp only [fact]
    exact Nat.mul_pos (Nat.succ_pos k) ih

#print axioms fact_pos
''',
        spec_predicate=lambda r, n: r == math.factorial(n),
        domains=((0, 1, 2, 3, 5, 8),),
        examples=(((0,), 1), ((5,), 120), ((3,), 6)),
        domain_note="defined for n >= 0; negative inputs raise ValueError in Python",
    ),
]

BY_ID = {t.id: t for t in TEMPLATES}


def get(template_id: str) -> Template:
    return BY_ID[template_id]
