# lean-bridge

A separate Lean package that builds on **OpenAI's formal proof** that a classical Liénard system of degree at most
five has at most two limit cycles (`github.com/openai/math`, family 143, theorem `OAI.QuinticLienard.main`, commit
`3344da59`, Apache-2.0). That theorem is theirs. Nothing here re-proves it.

It is separate from `lean/` because it must use their pins: Lean `v4.34.1`, Mathlib `d13f23b7`.

## What is whose

| Files | Origin |
|---|---|
| `OAI/Analysis/LienardCycles/*.lean` (146 files) | OpenAI, Apache-2.0. **Not stored in this repository.** `./fetch-oai.sh` downloads them unmodified at the pinned commit, with their licence, and verifies each file against `OAI.sha256`. |
| `Bridge/System.lean`, definitions in `Bridge/Window.lean` | Copies of our definitions from `lean/Lie5/Defs.lean`, plus the change of variables to classical form. |
| `Bridge/AllOrbits.lean`, theorems in `Bridge/Window.lean` | Ours, using their lemmas. |

## What is proved

- `Lie5Bridge.periodicOrbits_encard_le_two_case2`: in their case 2 (`0 ≤ a₁`, `a₃ < 0`, `0 ≤ a₅`), if their matching
  function is not identically zero on its domain, the system has at most two periodic orbits, isolated or not. The
  idea: the matching function is analytic on an interval, so if it is not identically zero each zero is isolated,
  and their count of isolated zeros then counts all periodic orbits.
- `Lie5.periodicOrbits_encard_le_two`: the same for our system `ẋ = F(x) − y`, `ẏ = ε(x − λ)`.
- `Lie5.local_two_cycle_bound_of_matching`: the statement of `local_two_cycle_bound` from the main package, under the
  same hypothesis.

## What is not proved

All three carry the hypothesis `MatchingNotIdenticallyZero`: the matching function of the system is not identically
zero. It says there is no band of periodic orbits filling the whole matching domain. It is supported numerically
(`docs/analysis/p23-not-identically-zero.md`) and **not proved here**. `local_two_cycle_bound` in `lean/` stays `sorry`.

## Caveats on the window statement

- The proof of `local_two_cycle_bound_of_matching` takes `d = Δ = ε₀ = 1`: the bound it gives is global, and the window
  plays no role. So the local statement, as formalized, is a corollary of the global theorem plus the hypothesis.
- It holds for any `λ₊ ∈ (1/2, b_p)` and does not use the balance condition.
- No Comparator challenge file pins it yet, and no kernel replay has been run on the bridge modules.

## Build

    ./fetch-oai.sh        # OpenAI's 146 files at the pinned commit, checksums verified
    lake exe cache get
    lake build Bridge
