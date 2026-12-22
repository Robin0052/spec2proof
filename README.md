# Spec2Proof

**Plain-English specifications → Python code + Lean 4 proof + Z3 verification.**

Spec2Proof takes a sentence like *"clamp x between 0 and 255"* and produces:

1. a typed Python implementation,
2. a Lean 4 development (definition + theorems, **core Lean only — no Mathlib**)
   proving the implementation meets a mathematical specification, and
3. a verification report from two independent backends:
   - **Z3** (symbolic, over *all* integers for the scalar templates — UNSAT is a proof),
   - a bounded exhaustive check of the generated Python (refutation-only, clearly labelled),
   - **Lean 4** compilation when a `lean` toolchain is on PATH (otherwise the report
     says `unavailable` — it never claims a Lean proof it did not check).
     All 9 catalog templates' Lean files were verified to compile with
     **Lean 4.37.1**; `#print axioms` shows only the standard
     `propext` / `Classical.choice` / `Quot.sound` — no `sorryAx`.

It also *refutes* buggy implementations with concrete counterexamples, verifies
custom arithmetic expressions against user-stated properties, and has an
optional LLM front-end with a Z3-guided repair loop for specs outside the catalog.

## Quick start

```bash
pip install -e .            # installs spec2proof + z3-solver
python -m spec2proof prove "maximum of two integers" -o out/
python -m spec2proof prove "clamp x between 0 and 255"
python -m spec2proof demo --no-lean
```

Output:

```
Spec:        clamp x between 0 and 255
Template:    clamp (clamp, confidence 0.95)
Parameters:  {'lo': 0, 'hi': 255}
[z3] proven: clamp: no counterexample exists (Z3 UNSAT over all integers)
[exhaustive] passed: no violation in 56 bounded cases (refutation only, not a proof) cases=56
Verdict:     PROVEN (Z3)
```

`-o out/` writes `clamp.py` and `clamp.lean` (overwritten by later runs of the
same template — use one directory per spec if you want to keep several).

## CLI

| Command | What it does |
|---|---|
| `spec2proof prove "<spec>" [-o DIR] [--json] [--no-lean]` | English spec → verified Python + Lean + report |
| `spec2proof list` | list the catalog templates and their mathematical specs |
| `spec2proof expr --name f --args x --expr "x*x+1" --property "f(x) >= 1"` | verify a custom arithmetic function against properties (Z3; best-effort Lean via `omega`) |
| `spec2proof check-python --spec max2 --file buggy.py [--function max2]` | bounded-check your own Python function against a catalog spec; prints a counterexample on failure |
| `spec2proof demo [--no-lean]` | run 8 example specs + a buggy-`max2` refutation demo |
| `spec2proof llm "<spec>"` | optional LLM translation + Z3 repair loop (needs an API key; see below) |

Exit codes: `0` proven/passed, `1` not proven / counterexample, `2` usage or
unmatched spec.

## Known specification templates

`max2`, `min2`, `clamp`, `abs_val`, `sign`, `is_even`, `median3`, `sum_list`,
`factorial` — see `spec2proof list` for the exact mathematical statement of
each. The English parser is deterministic and offline: exact id → alias
phrase → keyword overlap, with a confidence score, runner-up alternatives,
and a hard error (no silent guessing) when nothing matches well.

## How verification works

- **Scalar templates** (`max2`, `clamp`, `abs_val`, …): implementation and spec
  are encoded independently over symbolic Z3 integers; Z3 is asked for a model
  of "implementation violates spec". UNSAT ⇒ proven for all integers;
  SAT ⇒ concrete counterexample.
- **`sum_list` / `factorial`**: Z3 checks symbolic unrollings
  (list lengths 0–4, `n` = 0–8); the *general* proof for all lengths/values is
  the inductive Lean theorem (`sumList_nonneg`, `fact_pos`).
- **Lean 4**: generated files use only core tactics (`omega`, `by_cases`+`simp`,
  `simp`, structural induction) and end with `#print axioms …` so you can see
  exactly which axioms (if any) a theorem depends on. No `sorry` anywhere in
  the catalog templates.
- **Custom expressions** (`expr`, and the LLM path): expressions and
  properties are parsed with a whitelisted AST (no `eval` of arbitrary code),
  translated to Z3, and checked the same way. A counterexample can be fed
  back to an LLM to repair the expression (see `src/spec2proof/llm.py`).

Every check in the report states precisely what was established. In
particular "exhaustive passed" is a bounded refutation sweep, **not** a proof,
and `proven_by_z3` is reported independently of whether Lean was available.

## Lean 4 setup (optional but recommended)

Install [elan](https://lean-lang.org) (the Lean toolchain manager). On Windows
PowerShell:

```powershell
./install_lean.ps1        # non-interactive elan install (stable toolchain)
lean --version
```

Then `spec2proof prove …` (without `--no-lean`) will compile each generated
`.lean` file and report `[lean4] compiled` or the compiler's errors.
(Developed/verified against Lean 4.37.1. Note: the proofs deliberately avoid
Mathlib/Batteries tactics such as `split_ifs` — only core Lean is used, so a
bare `lean file.lean` works with no Lake project.)

## Optional LLM front-end

The core tool needs no API key and no network. For specs outside the catalog,
set `SPEC2PROOF_LLM_API_KEY` (or `OPENAI_API_KEY`), optionally
`SPEC2PROOF_LLM_MODEL` / `SPEC2PROOF_LLM_BASE_URL` (any OpenAI-compatible
endpoint), and run `spec2proof llm "<spec>"`. The model proposes an arithmetic
expression + properties; Z3 verifies them; on refutation the counterexample is
returned to the model and it retries (default ≤ 3 attempts). Nothing the LLM
produces is trusted without the Z3 check.

## Examples

- `examples/demo_specs.txt` — example English specifications
- `examples/buggy_max2.py` — a deliberately wrong `max2` (returns the minimum)
  for trying `check-python`
- `examples/generated/` — sample artifacts produced by `demo`

```bash
python -m spec2proof check-python --spec max2 --file examples/buggy_max2.py
# [exhaustive] counterexample: max2(-5, -2) = -5 violates the spec: ...
```

## Development

```bash
pip install -e .
python -m unittest discover -s tests -v    # 41 tests, no network/LLM needed
```

Layout:

```
src/spec2proof/
  catalog.py     templates: English aliases, Python impl, Lean proof, spec predicate
  parser.py      deterministic English -> template matching (+ clamp bounds extraction)
  generators.py  Python / Lean source generation
  z3_verify.py   Z3 encodings, bounded exhaustive checker, expression verifier
  generic.py     custom-expression specs (expr command)
  llm.py         optional LLM translator + Z3 repair loop
  pipeline.py    orchestration + Lean compilation attempt
  cli.py         command-line interface
tests/           parser, verification (incl. mutant refutation), LLM repair loop (mocked), security guardrails
```

## Security guardrails

Threat model: spec text, expressions/properties, and LLM output are treated
as **untrusted input**; generated code is executed (loaded for exhaustive
checking) and compiled (Lean), so injection there is the main risk.
`tests/test_security.py` encodes the attack suite; findings that were
reproduced pre-fix and are now fixed:

- **Code injection via spec text** — spec text was interpolated raw into the
  generated Python docstring and into Lean `--` comments. A newline in the
  spec injected an uncommented Lean theorem (confirmed exploitable). Now
  spec text is emitted *only* as per-line prefixed comment lines in both
  generators; the Python path was additionally (accidentally) protected by
  `from __future__` placement — no longer relied upon.
- **Expression whitelist** (`--expr` and LLM output): AST-whitelist only —
  integer/bool constants, declared names, `+ - * // %`, unary signs, and
  `abs/min/max` calls (no keyword arguments). Attributes, subscripts,
  comprehensions, lambdas, floats, strings, dunder names, `**`, etc. all
  raise `ValueError` in both the Python and Z3 translators (they were made
  consistent; previously the Python evaluator accepted floats/strings).
- **Identifier validation**: function/argument names must be plain
  identifiers (not keywords/duplicates/builtins) before any generation —
  they are interpolated into generated source.
- **Resource limits**: ASTs are capped at 200 nodes (a 3000-term chain
  previously crashed with `RecursionError`; parse errors now surface as
  `ValueError`, not tracebacks), and every Z3 query runs under a 10s solver
  timeout (timeout ⇒ reported `unknown`, never `proven`).
- **LLM endpoint**: API keys are never sent over plaintext HTTP except to
  loopback hosts (`localhost`/`127.0.0.1`/`::1`); HTTPS otherwise required.
- **`check-python` executes the target file** (importing Python runs its
  top-level code — same trust as running it directly). It prints a warning
  to stderr first. Only check files you trust.
- Lean compilation runs as a subprocess argument list (no shell) with a
  timeout.

## Limitations (honest list)

- The English front-end covers the catalog templates (plus custom arithmetic
  expressions via `expr`/LLM). Arbitrary prose specs will be rejected with an
  error rather than guessed.
- Lean proofs for catalog templates are complete, but `--expr` Lean generation
  is best-effort (`omega` only) — nonlinear properties may fail Lean while
  still being proven by Z3. The report distinguishes these.
- Z3 `unknown` results are reported as `unknown`, never upgraded to `proven`.

## License

MIT — see `LICENSE`.
