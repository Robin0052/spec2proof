# Contributing to Spec2Proof

Thanks for your interest! Contributions of new templates, parser
improvements, verifier backends, documentation, and tests are welcome.

## Setup

```bash
pip install -e .[dev]
python -m unittest discover -s tests -v   # all tests, offline
python -m spec2proof demo --no-lean
```

Optional: install Lean 4 via elan to compile generated proofs
(`./install_lean.ps1` on Windows, or
`curl https://elan.lean-lang.org -sSf | sh` on Linux/macOS) and run
`python -m spec2proof demo` to check the Lean backend too.

## Adding a new catalog template

A template in `src/spec2proof/catalog.py` bundles five things that must
agree with each other:

1. English `aliases` for the deterministic parser,
2. a reference Python implementation,
3. a **complete** Lean 4 development (definition + theorems — no `sorry`,
   core Lean only: no Mathlib/Batteries tactics such as `split_ifs`),
4. an independent mathematical `spec_predicate`, and
5. a Z3 encoding in `src/spec2proof/z3_verify.py` (`_ENCODERS`).

Add tests covering parsing, Z3 proof, generated-Python correctness, and
Lean generation (see `tests/test_verification.py`). Regenerate the sample
artifacts with `python -m spec2proof demo -o examples/generated` and commit
the results; CI compiles every `examples/generated/*.lean` and fails if any
depends on `sorryAx`.

## Security conventions

Spec text, expressions/properties, and LLM output are untrusted input.
New code paths that generate or load code must:

- never interpolate untrusted text raw into generated source (comments or
  validated identifiers only — see `generators.py`, `validate_identifiers`),
- route expressions through the AST whitelist in `z3_verify.py` (extend the
  whitelist deliberately, with tests in `tests/test_security.py`),
- keep solver/subprocess calls time-bounded, and
- add attack cases to `tests/test_security.py`.

## Pull requests

- Keep changes focused; include tests for new behavior.
- `python -m unittest discover -s tests` must pass, and
  `python -m spec2proof demo --no-lean` must stay green.
- Update `CHANGELOG.md` under `[Unreleased]` and the README if CLI surface
  or guarantees change.

## Reporting security issues

Please do not open a public issue for security vulnerabilities; contact the
maintainer privately instead. (No dedicated security address exists yet —
use GitHub's private vulnerability reporting on this repository if enabled,
or open a minimal public issue asking for a contact channel.)
