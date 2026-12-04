# Checking an AI-generated proof: the quintic Liénard bound

This repository contains **no theorem of our own about limit cycles**. It is an independent check of a result that
OpenAI published in its mathematics release (family 143 of [`github.com/openai/math`](https://github.com/openai/math)),
a Lean derivation of one consequence of it, and a reading record of the unformalized manuscript that accompanies it.

We came to this from security research: how far can one trust a long technical artefact produced by an AI system, and
what does it take for someone else to check it? A machine-checked proof of a fifty-year-old conjecture, published
together with a 160-page manuscript that has no machine check at all, is a good test case for both questions.

## What OpenAI claims (theirs, not ours)

1. **Quintic Liénard systems, with a Lean proof.** For `x′ = y − F(x), y′ = −x` with `F` a real polynomial of degree at
   most five there are at most two limit cycles, and two occur. This is the degree-five case of the conjecture of Lins
   Neto, de Melo and Pugh (1977).
2. **A uniform bound for every degree, with no Lean proof.** For each `d` the number of limit cycles of a planar
   polynomial vector field of degree at most `d` is bounded by a constant depending only on `d` (the uniform
   boundedness assertion in the second part of Hilbert's sixteenth problem). The manuscript is 160 pages.

The technical report is in [`report/report.pdf`](report/report.pdf) (source: `report/report.tex`).

## What this repository does

| Part | Where | What it establishes | What it does not |
|---|---|---|---|
| Re-check of the quintic Lean proof | [`docs/quintic-check.md`](docs/quintic-check.md), `.github/workflows/verify_oai_quintic.yml` | Their 146 Lean files build from a clean machine at their pinned versions; the theorem proved is the one stated; it uses only Lean's three standard axioms; every module replays in the kernel | That the Lean definitions mean what a specialist expects (we read them and see no trick; no specialist has confirmed it). No independent kernel and no run of their Comparator configuration |
| A consequence for one family | [`lean-bridge/`](lean-bridge/) | In Lean, on top of their library (fetched at build time): at most two periodic orbits in the plane, isolated or not, for a slow-fast degree-five family. **Proved for small `ε`** (`√ε ≤ −F′(λ)/8`); for every `ε` under a named hypothesis (`MatchingNotIdenticallyZero`). The claimed statements are in `lean-bridge/Challenge.lean` | The hypothesis for larger `ε` (numerical evidence only: [`docs/analysis/p23-not-identically-zero.md`](docs/analysis/p23-not-identically-zero.md)). The threshold is far from sharp. Comparator and the independent kernel nanoda accept the three statements; no specialist has read them |
| Our earlier Lean project | [`lean/`](lean/) | Definitions, a reduction to the classical form, and supporting ODE lemmas, all kernel-checked | Its two headline statements end in `sorry`. They are now consequences of OpenAI's theorem; we have no proof of our own |
| An account of why the bound is two | [`docs/analysis/why-two.md`](docs/analysis/why-two.md) | An explanation of their method and how it relates to the slow-fast literature | It is a reading, not a derivation; no specialist has reviewed it |
| Reading record of the uniform-bound manuscript | [`docs/analysis/uniform-bounds-audit/`](docs/analysis/uniform-bounds-audit/README.md) | Five passes, section by section: which steps were re-derived, which were tested numerically, which could not be checked. No error found | **It is not a verification.** Whole sections rest on estimates nobody here re-derived |

OpenAI's files are not stored here. `lean-bridge/fetch-oai.sh` downloads their Lean proof at the pinned commit and
verifies every file against recorded SHA-256 checksums; their two manuscripts are referenced, with checksums, in
`docs/analysis/sources/README.md`.

## How this work was done, and what that means for you

Almost all of it was produced with AI systems (Anthropic's Claude) directed by one person: the Lean in `lean/` and
`lean-bridge/Bridge/`, the scripts, the notes and the readings of the manuscripts. Treat it accordingly.

- What a machine checked is listed in [`VERIFY.md`](VERIFY.md), and you can rerun all of it.
- What only an AI system read is labelled as a reading or an audit. An audit by an AI system is not evidence that a
  proof is correct.
- No specialist in limit cycles has reviewed anything here. Corrections are welcome: a located gap or a mis-stated
  theorem is the most useful thing a reader can send.

## Credit

- OpenAI, family 143 of `github.com/openai/math`: *Two limit cycles for quintic Liénard systems* and *Uniform bounds for
  planar polynomial limit cycles* (24 September 2026), and the Lean proof of the first. Apache-2.0.
- H. Chen, L. Chen, Y. Xiao, *Slow–fast quintic Liénard systems admit at most 2 limit cycles*, arXiv:2610.13080.
- C. Li and K. Lu, slow divergence integrals and canard cycle shapes in degree-five Liénard systems (2014).
- P. De Maesschalck, F. Dumortier, R. Roussarie: the 2014 note on canard cycle transition and *Canard Cycles* (2021).
- A. Lins Neto, W. de Melo, C. C. Pugh (1977) for the conjecture. Full references: `docs/analysis/why-two.md`.
- Lean 4 and Mathlib.

## Licence

Our own files are licensed under the Apache License 2.0 ([`LICENSE`](LICENSE)). OpenAI's Lean proof and manuscripts are
theirs, under the Apache License 2.0, and are not redistributed here (`lean-bridge/NOTICE`).
