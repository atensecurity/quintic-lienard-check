# `lean/`: the `Lie5` Lake project

Lean 4 + Mathlib formalization of a local two-cycle statement for a degree-five Liénard family (see [`../README.md`](../README.md)).
Start with [`../VERIFY.md`](../VERIFY.md) for how to check it and what the checks do not cover.

- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: pin the toolchain and Mathlib (tag `v4.36.0`, locked to an exact commit). Keep them in agreement; `make lean-sync` (run from the repo root) checks.
- `Lie5.lean`: imports every module. A file under `Lie5/` that is not imported here is rejected by `make lean-sync`.
- `Lie5/Statement.lean`: the formal statement of the local two-cycle bound. It currently ends in `sorry`.
- `scripts/AxiomAudit.lean`: axiom whitelist and the list of target theorems (must equal `TARGETS` in the root `Makefile`).
- `scripts/scan_source.sh`: rejects banned constructs (`sorry`, `axiom`, `native_decide`, ...) in `Lie5/`.
- `scripts/check_sync.sh`: consistency checks of the setup above.

Build from the repo root with `make lean-cache` once, then `make verify`. Lean 4 reserves `λ`; the parameter is written `lam`.
