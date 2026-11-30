# lean-bridge

A separate Lean package that builds on **OpenAI's formal proof** that a classical Liénard system of degree at most
five has at most two limit cycles (`github.com/openai/math`, family 143, theorem `OAI.QuinticLienard.main`, commit
`3344da59`, Apache-2.0). That theorem is theirs. Nothing here re-proves it.

It is separate from `lean/` because it must use their pins: Lean `v4.34.1`, Mathlib `d13f23b7`.

## What is whose

| Files | Origin |
|---|---|
| `OAI/Analysis/LienardCycles/*.lean` (146 files) | OpenAI, Apache-2.0. **Not stored in this repository.** `./fetch-oai.sh` downloads them unmodified at the pinned commit, with their licence, and verifies each file against `OAI.sha256`. |
| `Bridge/Defs.lean` | Our definitions (copies of those in `lean/Lie5/Defs.lean`), importing Mathlib only. Its definition block is identical to that of `Challenge.lean`. |
| `Bridge/System.lean` | The change of variables to classical form. |
| `Bridge/AllOrbits.lean`, `Bridge/InnerEnd.lean`, theorems in the other `Bridge/` files | Ours, using their lemmas. |
| `Challenge.lean` | The statements we claim, with `sorry`, importing Mathlib only. Read this first. |

## What is proved

For our system `ẋ = F(x) − y`, `ẏ = ε(x − λ)` with `F′(x) = −x(x − a)(x − b)(x − 1)`:

- **`Lie5.periodicOrbits_encard_le_two_small_eps`.** If `f(λ) < 0`, `F‴(λ) > 0` and `√ε ≤ −f(λ)/8`, the system has at most
  two periodic orbits in the plane, isolated or not. No further hypothesis.
- **`Lie5.local_two_cycle_bound_small_eps`** and **`Lie5.local_two_cycle_bound`.** The local two-cycle statement of the main
  package (`lean/Lie5/Statement.lean`), for all sufficiently small `ε` on a compact neighbourhood of the reference
  coefficients. The main package cannot import this package, so its own copy of the statement stays `sorry` there.
- **For every `ε > 0`, conditionally:** `Lie5.periodicOrbits_encard_le_two` and `Lie5.local_two_cycle_bound_of_matching`
  give the same bound under the hypothesis `MatchingNotIdenticallyZero` (OpenAI's matching function is not
  identically zero). That hypothesis is proved here only in the small-`ε` range above.

How it goes: OpenAI's library sends every periodic orbit, isolated or not, to a zero of an analytic matching function
and bounds its isolated zeros by two. So it is enough that the function is not identically zero. When the equilibrium
is a strongly attracting node (small `ε`), small arches fall into it, and comparing the two half-plane arches near
that degeneration gives a width where the function is non-zero. An account in words:
[`../docs/analysis/small-eps-reading.md`](../docs/analysis/small-eps-reading.md).

## Caveats

- Everything rests on OpenAI's theorem.
- The threshold is not sharp: at the reference coefficients `−f(λ) ≈ 0.005`, so the unconditional range is about
  `ε < 4·10⁻⁷`.
- The proofs of the local statements bound all periodic orbits in the plane and never use the window or the balance
  integral. As formalized, the local statement is a corollary of the global one.
- This package is on Lean `v4.34.1`, where `lake comparator` does not exist yet, so CI builds the standalone
  Comparator at this toolchain. It accepts `comparator.json`, and so does a second run with the independent kernel
  nanoda. We have not run the wider set of kernels behind `lake comparator --paranoid`.
- No specialist has reviewed the statements.

## Build and check

    ./fetch-oai.sh        # OpenAI's 146 files at the pinned commit, checksums verified
    lake exe cache get
    lake build Bridge

The workflow `.github/workflows/lean_bridge.yml` does this on a clean runner and then: reports the axioms of each
theorem; checks that `Challenge.lean`'s definitions are identical to `Bridge/Defs.lean` and that the Bridge proves its
three statements; replays the Bridge modules with `leanchecker`; and runs Comparator, then Comparator with nanoda.

To run Comparator yourself, follow the steps in that workflow: it needs Linux, `landrun`, and Comparator built from its
`v4.34.0` tag with this package's `lean-toolchain`.
