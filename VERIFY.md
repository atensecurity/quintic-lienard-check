# Reviewer's guide

This repository has no result of its own. It checks OpenAI's quintic Liénard theorem, derives one consequence in Lean
(unconditionally for small `ε`, conditionally otherwise), and records a reading of their uniform-bound manuscript. This page says how to rerun every machine
check and what no tool checks for you.

## Reading order

1. [`README.md`](README.md): what is theirs, what is ours, what is and is not checked.
2. [`docs/quintic-check.md`](docs/quintic-check.md): the check of their Lean proof.
3. [`lean/Challenge.lean`](lean/Challenge.lean) and [`lean/Lie5/Reduction.lean`](lean/Lie5/Reduction.lean): our
   definitions, statements and the change of variables to the classical form. Read them as critically as a proof.
4. [`lean-bridge/Challenge.lean`](lean-bridge/Challenge.lean): the three statements we claim, on Mathlib alone; then
   [`lean-bridge/README.md`](lean-bridge/README.md) for what is unconditional and what is not.
5. [`docs/analysis/why-two.md`](docs/analysis/why-two.md) and
   [`docs/analysis/uniform-bounds-audit/README.md`](docs/analysis/uniform-bounds-audit/README.md).

## Machine checks

| Check | How to run | Passing means | It does not mean |
|---|---|---|---|
| OpenAI's quintic proof | workflow `verify_oai_quintic.yml` | builds at their pins; statement pinned; standard axioms; kernel replay of 146 modules | the definitions are the right ones; anything about the uniform bound |
| Bridge package | workflow `lean_bridge.yml`, or `./fetch-oai.sh` then `lake build Bridge` in `lean-bridge/` | the fetched files match the recorded checksums; our theorems have no `sorry` and standard axioms; `Challenge.lean`'s definitions are identical to `Bridge/Defs.lean`; the Bridge modules replay with `leanchecker`; Comparator accepts the three statements, and again with the independent kernel nanoda | that the statements say what you want (read `Challenge.lean`); the hypothesis `MatchingNotIdenticallyZero` for larger `ε` |
| Our Lean project, lenient | `make lean-cache`, then `make verify` | everything except the two headline statements is proved; lists and pins agree | the headline statements are proved (they end in `sorry`) |
| Our Lean project, strict | `make lean`, `make lean-paranoid` | **expected to fail** while `Lie5/Statement.lean` contains `sorry` | |
| Statement pinning | `make lean-comparator-proved` (Linux with bubblewrap) | the proved theorems are exactly those in `lean/Challenge.lean` | |

## Pins

- `lean/`: toolchain in `lean/lean-toolchain`, Mathlib locked in `lean/lake-manifest.json`.
- `lean-bridge/`: OpenAI's toolchain and Mathlib commit, in its own `lean-toolchain` and `lake-manifest.json`.
- Python (only for the numerical scripts under `docs/`): `requirements.txt`. Scripts run with `python3 -I`.

## What the tools cannot tell you

1. **Statement fidelity.** A correct proof of a mis-stated theorem is worthless. Compare `lean/Challenge.lean` and
   OpenAI's `QuinticLienard` statement with the mathematics yourself.
2. **The readings.** Every audit note in `docs/` was written by an AI system. They say what was re-derived, what was
   tested numerically and what was only read. None of them verifies a proof.
3. **Numerics.** The scripts in `docs/analysis/` are sanity checks at a few parameter values.

## Reporting problems

A counterexample, a gap or a mis-stated theorem is the most useful thing you can send. Please open an issue.
