# What was checked of OpenAI's quintic Lean proof

The proof is theirs: family 143 of `github.com/openai/math`, at commit
`3344da59991ed94f9ba711217b29c1d760badfa6`, Lean `v4.34.1`, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`.
Its 146 files (16,659 lines, importing only Mathlib) are not stored here; `lean-bridge/fetch-oai.sh` downloads them at
that commit and verifies them against recorded checksums.

## The statement

`OAI.QuinticLienard.main`:

    (∀ F, F.degree ≤ 5 → {C | IsLimitCycle F C}.encard ≤ 2) ∧ (∃ F, F.degree ≤ 5 ∧ {C | IsLimitCycle F C}.encard = 2)

with `vectorField F z = (z.2 − F.eval z.1, −z.1)`; a periodic orbit is the range of a nonconstant periodic solution; a
limit cycle is a periodic orbit with an open neighbourhood containing no other periodic orbit. We read these
definitions and see no trick in them. That is our reading, not a specialist's.

## What the workflow does (`.github/workflows/verify_oai_quintic.yml`)

On a clean Linux runner, starting from their repository at the pinned commit:

| Step | What it shows |
|---|---|
| Source scan of the 146 files | No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `opaque` |
| Build at their toolchain and Mathlib commit | Every file compiles |
| Statement pin | The theorem proved is definitionally the statement above (checked by `rfl` against a copy written out in the workflow) |
| Axiom report | `main` depends only on `propext`, `Classical.choice`, `Quot.sound` |
| Kernel replay (`leanchecker`) | All 146 modules replay, one module at a time |

All steps passed. A second build on a different machine agreed.

## What was not done

- No independent kernel (for example nanoda) was run on their proof, and their own Comparator configuration was not run.
- The definitions were not reviewed by a specialist in dynamical systems.
- The 40-page paper was read by an AI system (`readings/audits/oai-quintic-paper-audit.md`), which found no gap and
  confirmed numerically that the method's key inequality fails in degree six, as it should. That is a reading.
- None of this says anything about the uniform-bound manuscript, which has no Lean proof.

## Rerun it

Fork the repository and run the workflow, or follow its steps by hand; they use nothing but `elan`, `lake` and the
pinned sources.
