# Changelog

All notable changes to Spec2Proof are documented here.
Format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/);
versioning follows [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

## [0.2.0] - 2026-12-22

No library/code changes since 0.1.0 — this release packages the CI and
repository improvements below (verified by installing the built wheel).

### Added

- CI `lean` job: compiles every `examples/generated/*.lean` with Lean
  4.37.1 and fails the build if any proof depends on `sorryAx`.
- `CHANGELOG.md`, `CONTRIBUTING.md`, and Dependabot configuration
  (weekly pip + GitHub Actions updates).
- sdist/wheel distribution artifacts attached to the GitHub release.

### Changed

- GitHub Actions: `actions/checkout` 4→7, `actions/setup-python` 5→7
  (via Dependabot PRs #1/#2).
- README: corrected stale `split_ifs` mention.

## [0.1.0] - 2026-12-22

### Added

- Plain-English specification parser (deterministic, offline) matching specs
  to a catalog of 9 provable templates: `max2`, `min2`, `clamp`, `abs_val`,
  `sign`, `is_even`, `median3`, `sum_list`, `factorial`.
- Python code generation from templates, verified two ways:
  - Z3 symbolic verification over all integers (UNSAT = proof, SAT =
    concrete counterexample), plus bounded exhaustive checking.
  - Lean 4 proofs (core Lean only, no Mathlib/Batteries) verified against
    Lean 4.37.1; `#print axioms` shows standard axioms only, no `sorryAx`.
- Custom arithmetic expressions (`--expr`) verified against user-stated
  properties with Z3; best-effort Lean generation.
- Optional LLM front-end (`llm` command) with a Z3-guided repair loop;
  disabled by default, no API key needed for core functionality.
- Counterexample-based refutation of buggy implementations
  (`check-python`, demo mutant).
- CLI: `prove`, `list`, `expr`, `check-python`, `demo`, `llm`.

### Security

- Spec text is emitted only as per-line comments in generated Python/Lean
  (fixes a confirmed Lean comment-injection issue).
- AST-whitelisted expression language with identifier validation, a
  200-node size cap, and 10s Z3 solver timeouts (timeout ⇒ `unknown`).
- LLM API keys are never sent over plaintext HTTP to non-loopback hosts.
- `check-python` warns on stderr before executing the candidate file.

[Unreleased]: https://github.com/Robin0052/spec2proof/compare/v0.2.0...HEAD
[0.2.0]: https://github.com/Robin0052/spec2proof/compare/v0.1.0...v0.2.0
[0.1.0]: https://github.com/Robin0052/spec2proof/releases/tag/v0.1.0
