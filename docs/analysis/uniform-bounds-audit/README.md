# Audit of OpenAI's uniform-bound manuscript

**Status, 2026-11-30: no definite error found; not verified. Five AI passes, no human expert, no formalization.**

Manuscript: OpenAI, *Uniform bounds for planar polynomial limit cycles*, 24 September 2026, 160 pages, family 143 of
`github.com/openai/math` (BibTeX key `OAI:uniform-bounds-for-planar-polynomial-limit-cycles-September-24-2026`). Where to get it: [`../sources/`](../sources/README.md). It claims
that for each degree `d` there is a finite `B(d)` bounding the limit cycles of every real planar polynomial vector field
of degree at most `d`: the uniform boundedness assertion in the second part of Hilbert's 16th problem. The bound is
ineffective. There is no Lean proof. This audit is ours; the mathematics is theirs.

## What has been read

| Pass | Scope | Notes |
|---|---|---|
| 1 | about half the text: Sections 1, 9, 11, parts of 5 and 10, statements elsewhere | [`../../readings/audits/oai-uniform-bounds-audit.md`](../../readings/audits/oai-uniform-bounds-audit.md) |
| 2 | all of Sections 6, 7, 8 (pp. 67-118) and 4.4-4.7, from extracted text | [`sections-6-8.md`](sections-6-8.md) |
| 3 | Sections 2-3 (pp. 7-37), 4.1-4.3, Section 10 (pp. 128-145), with about 50 displayed formulas checked against page images | [`sections-2-3-and-10.md`](sections-2-3-and-10.md) |
| 4 | Section 9 in full (pp. 118-128), followed line by line, with nine worked examples; the cited preparation theorem read in its source | [`section-9.md`](section-9.md) |
| 5 | The three highest-risk places: Lemmas 3.5 and 3.7 (derivations written out), the source cost of Section 6, and Section 11's connector model | [`lemmas-3-5-3-7-source-cost-connectors.md`](lemmas-3-5-3-7-source-cost-connectors.md) |

Not yet verified by any pass: Sections 4.5-4.6; Section 11's connector model (11.3); the dependence of Section 10's
constants on Section 9's choices.

## Result of pass 2 (Sections 6-8: do the actual transfer maps satisfy the abstract hypotheses?)

52 items were classified: **10 complete as written, 8 asserted without argument, 34 argued but not checkable end to end
by the auditor, 0 wrong.** So nothing was refuted, and two thirds of the load-bearing steps remain unverified.

The three most serious items, in the audit's order:

1. **Retestability** (their Definition 5.6; §6.7 p. 89, §7.5 pp. 98-99, §8.8 p. 116). Each proof is one or two paragraphs
   asserting that every coefficient recipe is canonical.
2. **The comparable-slope regime beyond the leading transition** (§8.3 pp. 104-105): asserted, with the details deferred
   to §8.7-8.8, which give it single sentences.
3. **Growth, source and "safe column" claims** (their (6.63), (8.7)/(8.9), Lemma 8.6, (8.34)) rest on Section 2's
   angular estimates and Lemmas 2.9 and 4.7, which this pass did not audit.

Numerical tests (four scripts in this folder, `mpmath` at 50 digits; each can fail and one was shown to fail outside
the claimed domain): the manuscript's own example (6.11), a nonlinear additive model, a one-rate model, and a resonant
small-damping instance all **agree with the stated formulas** (to between `10⁻⁷` and `10⁻⁴⁶` depending on the test). They
are the simplest instances and exercise leading-order claims only.

On the step the manuscript links to a known gap in Ilyashenko's proof: the reference exists (M. Yeung, *Dulac's Theorem
Revisited*, Qual. Theory Dyn. Syst. 24:57 (2025), arXiv:2402.12506; read through a summary, not line by line). Yeung's
gap concerns closure of a coefficient class under products and derivatives; the manuscript describes it accurately and
is built so that Yeung's example is admitted. Its Theorem 4.4(4) addresses a different difficulty of its own, which the
auditor followed in outline but could not verify (§4.5, (4.13)).

No hidden dependence on the field or on a chosen sequence was found, and no circularity. Sections 6-8 presuppose
normal-form hypotheses that Section 10 must deliver; that link was not checked.

## Result of pass 3 (the foundations: Sections 2-3, Lemmas 2.9 and 4.7, Section 10)

42 items: **19 complete as written (each conditional on what it cites), 4 asserted, 19 not checkable end to end, 0
wrong.** No error found; the manuscript's own quasi-analyticity theorem (their Theorem 3.2, "Separation") is **not
verified in general**.

- **Main unclosed step: their Lemma 3.5** (cutoff sources in general flags, pp. 27-29): several displays were
  re-derived, but not that its four cases are exhaustive, nor two of its estimates. Lemma 3.7's rectangle step ends in
  a bare assertion. Lemma 2.4 carries all the angular estimates and was read, with two formulas checked numerically.
- **The three questions put to it about Theorem 3.2:** the opening of the domains is sufficient (uniqueness is
  concluded only at the first level, where there are no d-bar sources); the Stokes phenomenon is handled (their Lemma
  3.9); no inversion of quantifiers was found.
- **Counterexample search: none survived.** Six families of candidate "flat" functions were tried
  (`exp(−Z (log Z)^c)`, `exp(−e^{Z^α})`, `exp(−√Z₁)` on a two-level flag, `exp(−Z₁/log Z₁)`, one-sided gluings, and Yeung's
  lattice sum); each is excluded by a named hypothesis or lies in the class with non-zero data.
- **A sharpness observation (the audit's own):** one hypothesis, the cutoff cost in their (3.7), has no polynomial
  slack: with a slightly weaker cost, `exp(−Z₁/log Z₁)` would satisfy everything with zero formal data and be non-zero.
  So the estimates in Sections 6-8 that deliver that cost (pass 2's source-cost items) carry more weight than they
  appear to, and are among the ones pass 2 could not check.
- **Lemmas 2.9 and 4.7** are complete as written and are used correctly in Sections 6-8; but Lemma 4.7 is bookkeeping
  only and does not resolve pass 2's open items.
- **Section 10** does establish the normal-form hypotheses that Sections 6-8 presuppose, by explicit identities for
  each cell type. What it takes on trust is that every cell is of one of those types, which is Sections 9.3-9.4.

## Result of pass 4 (Section 9: the cell decomposition)

34 items: **26 complete as written, 3 asserted, 5 not checkable end to end, 0 wrong.** This is the first section that
an audit followed line by line and mostly closed.

- **The decomposition holds up, and it is cheap.** The cells are algebraic "one term dominates / comparable scale"
  regions of `dz/dx = Q/P`. A nilpotent cusp is one annulus per quadrant, a linear saddle one annulus, a centre four. So
  "every orbit segment lies in a listed cell" looks true, but it carries little of the difficulty: canard explosion,
  Dulac asymptotics and accumulation are left entirely to Sections 10, 6-8 and 11. The subdivision cannot tell a centre
  from a focus.
- **Nine examples, no uncovered region.** Saddle, saddle-node, cusp, homogeneous quadratic fields (including a resonant
  one and one needing recursion depth 2), a line and a curve of singular points, centres, the slow-fast fold and a
  canard point, behaviour at infinity, and a field built to force the "retention" case. About 780,000 sample points,
  none unclassified; every example is consistent with the claimed decreasing quantity. At the fold the scheme
  reproduces the scaling `τ ~ (ελ)^{1/3}`, and at `λ = 0` its simple root is the exact invariant parabola `y = x² − ε/2`.
  The emulation replaced the preparation step by exact radii, so **uniform cell counts were not tested numerically.**
- **Uniformity** comes from the cited preparation theorem applied with all coefficients as parameters, plus o-minimal
  uniform finiteness (cited) and their Lemma 9.6 (proved): not from compactness, and not merely asserted. The cited
  theorem (Lion-Rolin 1997, Théorème 1) was read in its source and matches the use made of it.
- **What stays open here:** the order in which constants are chosen (three places where Section 9 says later sections'
  needs "can be anticipated", pp. 121, 123, 126); their Theorem 9.7(1) and the sentence "The choices and bounds include
  all coefficient degeneracies"; and, outside Section 9, the connectors that are "as small as needed for the particular
  orbit" (p. 128), whose behaviour along a sequence of orbits approaching a singular point is Section 11's business.

## Result of pass 5 (the three highest-risk places)

25 items: **19 complete (by the auditor's own derivations), 0 asserted, 6 not checkable end to end, 0 wrong.** Four
steps that pass 3 could not verify are now closed; everything remains conditional on Section 2's estimates
((2.9)-(2.11), (2.19), (2.21)), which this pass did not re-audit.

- **Their Lemma 3.5 and Lemma 3.7 (foundation of the separation theorem).** Closed, with derivations: the four cases of
  Lemma 3.5 are exhaustive; the bound "(3.25) on the inner contours"; display (3.29); (3.37) for cutoffs; and "the
  selected component cannot meet those walls". **One sentence is not closed:** the last line of Lemma 3.7, "Nominal
  pointwise cutoff variants differ there by errors with the same lower cost", which follows only if a sentence in their
  Definition 3.1(4) is read as a pointwise hypothesis. Numerical checks on three-level flags agree, but those flags do
  not exercise two of the cases.
- **The no-slack observation is confirmed and sharpened.** An explicit function meets every hypothesis of the
  separation theorem except the cutoff cost (3.7); with a slightly weaker cost the gap to what the proof needs is only
  a factor `(log log X)²`. But the proofs of Lemmas 3.5-3.7 need no more than (3.7) as stated.
- **Does Section 6 deliver that cost? Yes, for the additive model:** met at the stated strength, with a margin over
  what Lemmas 3.5-3.7 consume, and no logarithmic shortfall. Tested on the manuscript's example (6.11) and on a
  nonlinear instance: the measured decay rate is `1.003-1.014` at `|w| = 160` against the predicted `1`, and a
  `|w|/log|w|` rate is excluded by the data. **Not covered:** their model (B), the uniformity of the Gevrey bound
  (6.20) over parameter boxes, and the corresponding estimates of Section 8 ((8.7)/(8.9), Lemma 8.6, (8.34)).
- **Section 11's connector model (11.3): complete as written.** Pass 4's concern does not arise: only one
  representation per orbit is needed, and uniformity comes from their Theorem 11.2; the degenerate limit is treated
  explicitly (p. 155) and was verified.

## Where the risk now sits (after five passes)

1. **Section 2's estimates**, on which the now-closed Lemmas 3.5-3.7 depend, and the one unclosed sentence at the end of
   Lemma 3.7 with its reading of Definition 3.1(4).
2. **Section 8's source-cost and retestability claims** (saddle-node and resonant-saddle unfoldings), and the uniformity
   of the Section 6 bound over parameter boxes. Section 6's additive model itself now checks out.
3. **The hand-off between Sections 9 and 10** (order of constants) and their Lemma 10.6 for neighbouring cells along a
   sequence. Section 11's connector model checks out.

None of these is known to be wrong. After five passes: no error found anywhere; the argument has not been verified;
and the places still open are fewer and more specific than at the start.

