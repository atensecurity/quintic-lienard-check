> Sub-agent notes (AI-written, 2026-11-29), kept as written apart from local paths. **Not verified by anyone.**
> Summary and status: [`../../analysis/uniform-bounds-audit/README.md`](../../analysis/uniform-bounds-audit/README.md).

# Audit notes: "Uniform bounds for planar polynomial limit cycles" (OpenAI, 24 Sep 2026; family 143 of github.com/openai/math)

Audit date: 2026-11-29. Files in this folder: `paper.pdf` (1.29 MB, 160 pages), `paper.txt` (pypdf text, 7374 lines; formulas garbled in places), `folder_README.md`, `history.md`, `repo_README.md`. Literature download (survey arXiv:2610.17090) is in the sibling folder `../oai_uniform_lit/`.

## 0. Bottom line

- I found **no definite error**, and I **did not verify the proof**. Both statements matter.
- The architecture is coherent and each of the classical hard points is addressed by a definite mechanism (not skipped, not defined away). This is not the usual "compactness assumed" failure.
- The claim rests on roughly 110 pages of bespoke multi-scale asymptotic analysis (Sections 2-8, 10) that I only sampled. There is no Lean formalization, no version note, no expert review that I could find. A result of this size with that much unchecked analysis should be treated as **unverified**; the prior that 110 pages of new, unrefereed, machine-written quasi-analytic estimates contain no fatal gap is low.
- How much I read: about half the text by line count. Carefully: Section 1, Section 9, Section 11 (all), Sections 5.3-5.4, 10.2-10.3, 10.5-10.6, Lemma 2.2-2.6, statements of Def 3.1, Thm 3.2, Assumption 4.2, Thm 4.4, Thm 6.1, Thm 7.1, Thm 8.1, Lemma 3.8-3.10 and proof of Thm 3.2, Section 8.4. Not read: Sections 3.2-3.4, 4.2-4.7, 5.1-5.2, 6.2-6.7, 7.1-7.5, most of 8, 10.4.

## 1. Outline

### Main theorem (verbatim, p.3)

> **Theorem 1.1 (Uniform boundedness).** For each integer d >= 1, there is a finite nonnegative integer B(d) such that every real planar polynomial vector field of degree at most d has at most B(d) limit cycles in the whole plane.

Definitions (p.3): a periodic orbit is the image of a nonconstant periodic solution; "It is a limit cycle if some open neighborhood of that image contains no other periodic orbit. We count geometric images once, without multiplicity." "There is no restriction on the coefficients, the locations of the cycles, or their stability." "It does not furnish an effective formula for B(d)." Also: "It does not use individual finiteness as a premise."

These definitions are the standard ones. Nothing is excluded by definition: whole plane, all coefficients, degree <= d. Centres contribute no limit cycles in the standard sense, so they are not being defined away.

### Intermediate results and flow

1. **Sections 2-5: abstract "absolute isolated-zero" criterion.**
   - Def 2.1 / Lemma 2.2-2.9: "saturated logarithmic flags" Z_1 >> ... >> Z_m of large scales chosen along a *sequence*, complex paths through each sequence point, nested near-half-plane domains ("bands", "good contours", "sides").
   - Def 3.1 (packet data), **Thm 3.2 (Separation)**: quasi-analyticity. "If all paired terminal coefficients vanish, the actual function is identically zero on the real flag locus sufficiently far in the regime"; otherwise the first nonzero term dominates.
   - Assumption 4.2, **Thm 4.4 (Packet calculus)**: closure under sums, products, derivatives, analytic composition, regular implicit functions.
   - **Prop 5.5 (Elimination with a deferred floor)**: a Newton-Puiseux / Tschirnhaus-type induction on number of bounded variables and order of zero, done along a sequence.
   - **Thm 5.7 (Absolute isolated-zero finiteness)**: a finite real system, all coordinates (including parameters) treated as unknowns, has finitely many *isolated* solutions provided every sequence of solutions is either (1) convergent to a point where the equations are analytic, or (2) a flag regime for a "retestable" packet library with one free large input.
2. **Sections 6-8: three families of ODE transfer maps satisfy the packet hypotheses.** Thm 6.1 (additive models A, B: `v' = sigma(1+Z)v + w^{-1}g(X,v)`), Thm 7.1 (one-rate: `z_s = V + qW(s,E,H,z)` and `v_s = -qv + g(s,v)`), Thm 8.1 (mixed, two clocks L, W with c = W/L).
3. **Sections 9-10: geometry.** Thm 9.1 (Lion-Rolin preparation, cited), Lemma 9.4, Sections 9.2-9.4 (subdivision of the (x,z)-plane into "nozero boxes", "simple-root boxes", "monomial annuli" `Du = A tau^lambda u^m F(X)`), Lemma 9.6 (a periodic orbit crosses a transverse arc at most once), **Thm 9.7 (Finite passage templates)**, **Thm 10.1 (Terminal reduction)**: every cell's transfer is ordinary-analytic, additive, one-rate, or mixed. Lemma 10.6: behaviour at domain boundaries.
4. **Section 11: counting.** Def 11.1, **Thm 11.2 (Projection count)**: absolute zero property for the whole finite differential-algebraic closure implies a uniform bound on connected components of fibres. **Thm 11.4 (Matching systems)**: finitely many analytic systems F_w(p,x)=0 such that (1) they have the absolute zero property, (2) all but T(d) periodic orbits in a fixed square are represented, (3) distinct hyperbolic cycles lie in distinct fibre components. **Lemma 11.8**: rotation `V + mu(-Q,P)` turns any finite set of limit cycles into at least as many hyperbolic ones. Proof of Thm 1.1: `B*(d) = T(d) + sum_w sum_I N_{w,I}` bounds hyperbolic cycles in the square; rescaling `z = a + Ru` puts any finite collection in the square.

Logical flow: Thm 1.1 <= (Lemma 11.8 + rescaling) + bound on hyperbolic cycles in a square <= Thm 11.2 + Thm 11.4 <= Thm 9.7 + Thm 10.1 (finite alphabet, analytic models) + Thm 5.7 applied with Thms 6.1/7.1/8.1 <= Thm 3.2 + Thm 4.4 + Prop 5.5.

## 2. Where each hard point is handled

### (a) Passage from "finite for each field" to "uniformly bounded"
Handled by **Thm 11.2** plus the absolute-zero property, not by compactness of parameter space. Quote (Sec 1.2): "each fixed finite auxiliary system has only finitely many isolated solutions when all its variables, including those later used as parameters, are allowed to vary." Remark 11.3 gives the example `sin x = 0 on 0<x<p` showing why the property is needed for the whole closure.
- Proof of Thm 11.2: induction on the number of parameters; proper function `rho = 1 + |p|^2 + |x|^2 + sum g_j^{-2}`, a generic linear tilt chosen by Sard + Fubini, Lagrange critical-point system with one fewer parameter. **I checked this proof by my own reasoning and believe it is correct** as a conditional statement. It is a Khovanskii/Gabrielov-style argument.
- Consequence: the whole difficulty is moved into hypothesis (1) of Thm 11.4, i.e. finiteness of isolated solutions of *every* system built from the transfer maps, their derivatives, Lagrange multipliers and inverse margins, over a non-compact extended parameter space. That is an o-minimality-type statement about parametric transition maps. It is the real theorem.
- Assessment: the reduction is complete-looking; the hypothesis is where the risk is.

### (b) Uniformity in parameters near degenerate fields; desingularization
Handled by **Sections 9.1-9.4 and Thm 9.7**, without blow-up. The slope equation `dz/dx = Q/P` is treated as rational in z with coefficients globally subanalytic in (coefficients, x); Lion-Rolin preparation in x with *all polynomial coefficients as parameters* gives finitely many cells. Thm 9.7 ends: "The choices and bounds include all coefficient degeneracies."
- The "preparation parameters" (c(p), b(p), a(p), scales B, A_0) are then treated as **independent coordinates** of the matching systems (Sec 11.2: "They can vary independently on the extended analytic parameter domain; no global analytic relation between different parameter-only preparation formulas is required"). This is how the paper avoids needing any control of how preparation data depend on the field.
- The recursion (Sec 9.3) is a jet-order induction with radii `s = C tau^gamma` and rescaling `z_1 = u/s`: in effect quasi-homogeneous blow-ups along curves, with termination by `2m + e` decreasing. Case 3 ("retain order i") is argued to occur at most once.
- My own check: I worked the scheme by hand on `x' = y - F(x), y' = -eps x`. Near a generic fold it produces the cells `u ~ eps/tau`, the scale `tau^3/eps`, and a bounded "contact" region at `tau ~ eps^{1/3}`, which is the classical fold scaling; at a canard point (F = x^2) the comparable cell has root `z_1 = -1/2`, i.e. the exact invariant curve `y = x^2 - eps/2`. So the subdivision reproduces the known blow-up geometry in these two cases. This is a consistency check, not a verification of Thm 9.7.
- Assessment: plausible and detailed, but **Sec 9.3-9.4 and Thm 10.1 are a weak point**: the claim that four transfer models exhaust every cell for every degenerate singularity (nilpotent, zero linear part, non-isolated zeros when P, Q acquire a common factor) is proved by a case analysis I could not check end to end. Section 10.4 (two nonzero power exponents, "bounded-w_0 annular kernel", guard (10.25)) was not read.

### (c) Polycycles with degenerate vertices / limit periodic sets
Never named. There is no classification of limit periodic sets. Instead, any sequence of solutions of a matching system either stays bounded (then "analytic at the limit") or has diverging clocks L = log(t_+/t_-), actions Q, etc. (then flags and packets). Proof of Thm 11.4, "Bounded enlarged tuples" and "Divergent enlarged tuples", with **Lemma 10.6**: "either there is a divergent enlarged coordinate to which the packet alternative applies, or the normalized kernel factors extend analytically near all their limiting arguments and retain state room."
- Assessment: this dichotomy is the substitute for Roussarie's programme. The bounded branch is credible for the kernels I looked at (normalized fields like `v_s = -Wv + L g~(Y,v)` are analytic at finite (L,W) including 0). The divergent branch depends entirely on Thms 6.1, 7.1, 8.1 and on Lemma 10.6's list being exhaustive ("This list exhausts the imposed terminal margins" is asserted, not independently checkable here).

### (d) Quasi-analyticity and non-accumulation
Handled by **Thm 3.2**, which the paper says it proves "directly for those data" by "weighted Cauchy corrections and maximum principles" (Lemmas 3.3-3.9). It is not imported from Ilyashenko or Ecalle.
- One thing I checked myself: Phragmen-Lindelof uniqueness fails on domains like `|arg Z| <= pi/2 - eps/log|Z|` (a function `exp(-Z (log Z)^c)` is bounded there and super-exponentially small on the real axis). The paper's outer "side" (2.17) with K >= 2 sits at angular deficit ~ `(log|Z|)^{-(K+1)}`, which is integrable in log|Z|, so the domain is conformally a half-plane to leading order and uniqueness is possible. The domain design is therefore right in the place where a naive construction would fail. The cost is that every primitive must be continued, with growth bounds, almost to the imaginary direction in every scale; that is what Sections 6-8 must deliver.
- Higher bands use "C^1 interpolations of local holomorphic determinations" with d-bar sources of size `e^{-cU}`. The two lateral (+/-) trees can differ beyond the first nonzero term (Stokes phenomenon; example (6.11)). This is the same territory in which the manuscript itself cites a gap in Ilyashenko's monograph (Yeung 2025). **Sections 3.2-3.4 and the "dispersal/retirement" steps (Prop 6.6, Sec 7.3, Sec 8.4-8.7) are the single most likely location of an error**, and I did not check them.
- The non-accumulation step itself (Thm 5.7 proof) is short: sum of squares, Prop 5.5 exact mode gives a chart with all-zero formal data, perturb a free large input, "retest", conclude the perturbed points are also zeros, contradicting isolation. The logic is sound *given* Prop 5.5 and Def 5.6 ("retestable"). Def 5.6 is a strong property ("the same terminal ordinary formal coefficient germs" under perturbation) that each of Thms 6.1/7.1/8.1 asserts in one closing sentence; Remark 5.8 admits that "Merely discarding an unknown flat difference would not verify the equality of terminal germs". Retestability is a second high-risk point.

### (e) Small denominators / resonances in parameter-dependent saddles
Sec 9.4 (Lemma 9.5, "one weighted redo"), Sec 10.5 (slopes away from zero and resonance; small slope; nonzero resonances), Sec 8.3-8.6, Lemma 8.6 ("Meromorphic losses"), Lemma 2.9 ("safe columns"). Coefficients have poles on lattices in the ratio C = L/W; for each *finite request* only finitely many matter, and ordinary neighbourhoods are allowed to shrink with the request. Nearby parameter values are reached by test paths that drift back to the limiting germ at infinity (Def 3.1 "Independent tests").
- Assessment: this is a real mechanism, not hand-waving, but it is exactly the kind of quantifier ordering ("uniform for one finite request, not over all truncation orders") where a subtle error would hide. Thm 3.2 needs *all* orders to conclude vanishing; the proof of Thm 3.2 says "No uniformity over N has been used", relying on Lemma 3.6 to remove the constants. Lemma 3.6 was not read.

### (f) Centres and the Bautin ideal
Not treated through the Bautin ideal. Two devices:
- Only **hyperbolic** cycles are counted in the matching systems (Thm 11.4(3): full row rank from `prod h_j != 1`; the component-injection argument uses the analytic identity theorem on the fibre component). I checked this argument; it is correct as written.
- **Lemma 11.8**: for any finite set of limit cycles of V, `V + mu(-Q,P)` for small mu of one sign has at least as many hyperbolic cycles, same degree. Proof via `w' = (div V) w + |V|^2`, so `D_mu(0,0) != 0`, zero set `mu = psi(r) = a r^m + ...`. Counting: `max(O + 2E_+, O + 2E_-) >= O + E_+ + E_-`. **I checked this; it is correct** (classical rotated-vector-field argument). Fields with centres are covered because the hyperbolic-cycle bound is claimed for every field, and period annuli contain no hyperbolic orbit.
- Small-amplitude cycles near a focus/centre fall in the "bounded tuple" branch (clock lengths across wedge cells are bounded), so their uniform bound comes from Thm 11.2 playing the role of Gabrielov's theorem. Consistent with the known Francoise-Pugh/Roussarie picture.
- Assessment: complete-looking.

### (g) Behaviour at infinity
Proof of Thm 1.1: "A spatial affine scaling z = a + Ru, R > 0, puts all of them strictly inside the fixed square. The transformed field is u' = R^{-1}V(a + Ru), again polynomial of degree at most d". Sec 9: "There is no compactness assumption on the coefficient vector."
- This is valid as a reduction (checked). It means the bound in the square must hold uniformly over an unbounded coefficient space, including fields that are nearly `f * W` with a curve of zeros. Again the burden lands on Thm 11.4(1).

### (h) The "finite-dimensional counting argument"
What is counted: connected components of the fibre `M_p = {x : F_w(p,x) = 0}` of a matching system, for a fixed word w (bounded length, finite alphabet) and fixed maximal-minor chart I. Unknowns x are the 2k endpoint coordinates of k cuts plus auxiliary graph variables; equations are k scalar transfer equations plus graph ties; fibre dimension k near a hyperbolic cycle (the cuts slide). Why finite: Thm 11.2, given the absolute zero property. Why finitely many words: Thm 9.7(3) via Lemma 9.6 (checked: correct Jordan-curve argument).

## 3. Classic failure modes

- **Key lemma restating itself**: not found in the parts read. Thm 5.7 does have hypotheses that carry most of the content (alternatives 1 and 2 are assumed for *every* sequence); they are discharged in the proof of Thm 11.4 by appeal to Lemma 10.6 and Thm 10.1(3). Thm 10.1(3) is very strongly worded ("For an arbitrary sequence of arguments ... the transfers and those derivatives reduce to the preceding packet primitives") and its proof is two paragraphs of pointers. This is the nearest thing to "assertion carried by citation of itself".
- **Compactness assuming what it proves**: no. Compactness is explicitly avoided ("They are not used as a finite covering of coefficient space").
- **Constants silently depending on the field**: the paper is unusually explicit about this. N_{w,I} depends on the system (w, I) only. Sequence-dependent choices (flags, K subdivisions) are said never to enter the alphabet. I could not find a leak, but "a fixed finite internal subdivision chosen for that sequence" (K in (11.7), (10.32)) deserves an expert look: Lemma 11.5 claims isolation is preserved pointwise, which I agree with.
- **Extraordinarily strong closing sentences**: Thms 6.1, 7.1, 8.1 each end with "This primitive library is retestable for elimination in the sense of Definition 5.6". Each needs a real proof (Secs 6.7, 7.5, 8.8), which I did not read.
- **Definitions weakening the theorem**: none found (Section 1).
- **Statement drift / silent revision**: the survey arXiv:2610.17090 (October 2026) cites this manuscript's results as "Thms 5.4, 11.2" and "Thms 9.5, 11.3", whereas the PDF downloaded today has Thm 5.7, 9.7, 11.4. Either the survey mis-numbered or the PDF changed after October without a version note. The folder README contains only a title and BibTeX (no version notes, no withdrawal). `history.md` does not mention this manuscript in any entry (7 Oct fixes, 26-29 Oct, 23-24 Nov). Unresolved; I did not inspect git history.

### Citation spot-checks
- [22] Yeung, "Dulac's theorem revisited", QTDS 24:57 (2025), arXiv:2402.12506: **exists**, and does argue a gap in Ilyashenko 1991. The manuscript's description ("coefficient-closure obstruction in a leading-term argument"; "not a counterexample to individual finiteness") is consistent with search results.
- [14] Kaiser-Rolin-Speissegger, Crelle 636 (2009): **exists**; o-minimality of transition maps at non-resonant hyperbolic singularities confirmed. The manuscript's sentence about "small analytic unfoldings that preserve the singular points and their linear parts" I could not confirm from snippets.
- [2] Bierstone-Milman 1988: **exists**. Thm 3.14 (uniform bound on fibre components) and Cor 2.7 (local finiteness of components) are plausible numberings but **not confirmed**.
- [19] Opris, "On preparation theorems for R_an,exp-definable functions": **exists** (arXiv:2112.08161); journal details and "Fact 2.15" not confirmed. [18] Lion-Rolin 1997 exists.
- [17] Khovanskii 1984, Sib. Math. J. 25(3) 502-506: **exists**; Rolle theorem for separating solutions. "Lemma 1" numbering not confirmed. The paper re-proves what it uses (Lemma 9.6), so nothing depends on it.
- Thm 9.1 is the only external theorem the proof leans on heavily. The stated form (centre a(p), monomial `|x-a|^q`, unit in bounded arguments `b_j(p)|x-a|^{r_j}`) matches Lion-Rolin preparation as I know it. Used correctly as far as I can see.

## 4. External commentary

- **On this manuscript specifically**: only one item found. Ying Xie, "What the Machine Invented: Mining New Mathematical Instruments from OpenAI's October 2026 Release of AI-Generated Mathematics", arXiv:2610.17090, Section 9.2.1 "143 - Hilbert's sixteenth problem, uniform bounds" (https://arxiv.org/abs/2610.17090). It is a descriptive survey, not a refereeing; its abstract says the comparisons "do not independently establish priority or certify the underlying proofs". Classification: "not formalized (companion only) | combination". It notes: "This bypasses desingularization, polycycle classification and parameter compactness" and "the organizing idea of parametric preparation as a substitute for blow-up was not found elsewhere." Caveats, verbatim: "The paper cites Yeung 2025 for a gap in Ilyashenko 1991 at a differential-closure step and claims to repair it through differentiated implicit calculus. That assertion and Sections 6-8, which devote 80 pages to checking packet hypotheses for four transfer models, merit detailed examination. Degenerate singularities and polycycles are not named outside the introduction. The literature comparison was limited." It also records that family 143's formalized *companion* is the quintic Lienard claim (`x' = y - F(x), y' = -x`, deg F <= 5, at most two isolated periodic orbits); the 160-page manuscript itself is not formalized.
- A passing mention: Qin and Sun, arXiv:2610.12218 (lower bounds for H(d)), abstract: "A very recent manuscript from OpenAI asserts the finiteness of H(d); see the remark at the end of this paper." I could not read the remark; the abstract takes no position on correctness.
- arXiv:2608.14673 is Sienicki and Sienicki, "A Human Audit of OpenAI's AI-Generated Mathematical Proofs". It concerns ten results announced 1 August 2026 and does **not** mention Hilbert's 16th problem or limit cycles.
- **On the release in general** (not this manuscript): press coverage (Nature-derived, Scientific American, NPR, MIT Technology Review) reports 722 manuscripts released 6 October 2026, three withdrawn the next day for a sign error, and criticism of volume and readability. `history.md` confirms the 7 October withdrawals (Weil classes / Kuga-Satake / K3 products) and 14 other repaired manuscripts. The repo README says "Some of the unformalized results could have issues."
- I found **no** commentary from specialists in the field (Ilyashenko, Yakovenko, Roussarie, Novikov, Binyamini, Speissegger, Kaiser, Rolin, Dumortier, De Maesschalck, Mardesic) and no MathOverflow or blog discussion of this manuscript. Absence of a search hit is not evidence of absence.

## 5. What is useful for Lienard / canard work

Nothing quantitative: B(d) is ineffective, Lienard systems are never mentioned, and no bound for any specific family follows. The following are reusable ideas, each checkable on its own:
1. **Lemma 11.8 (rotation to hyperbolic cycles)**, short and correct. Caveat: `V + mu(-Q,P)` leaves the classical Lienard class, so it bounds counts in the ambient degree-d class only.
2. **Thm 11.2 (projection count)**: a clean statement of how "finitely many isolated zeros of every augmented system, parameters included" gives a parameter-uniform bound. Self-contained (2 pages).
3. **Matching systems with sliding cuts (Sec 11.2)**: hyperbolicity is equivalent to full row rank of the cyclic system `dr_{j+1} - h_j dr_j`; fibre components separate hyperbolic cycles. A tidy alternative to fixing a section.
4. **Sec 10.3.2, equations (10.12)-(10.17)**: an exact (not asymptotic) reduction of a passage near a simple root with nonzero time exponent to `v_w = sigma(1 + gamma/w) v + w^{-1} g^(Y,v)`, where w is the action. For a slow-fast Lienard system this is the passage along a normally hyperbolic branch of the critical curve, with `Q - q` the slow divergence integral and `P = e^{-(Q-q)}` the contraction (this identification is mine; the paper does not use those words).
5. **Example around (6.11)**: why inner endpoint values of exponentially small terms must be kept together with the outer ones (lateral solutions differ by `K e^{-w}`). Relevant to entry-exit/canard balance computations.
6. **Sec 9.2-9.3** as a parametric, blow-up-free way to locate scaling regions (my hand check reproduced fold and canard-point scalings; see 2(b)).
7. **Lemma 9.6** (at most one crossing of a transverse arc by a periodic orbit) for bounding word length.

None of this bears on the degree-5 two-cycle question directly; the companion Lienard manuscript in the same family is the relevant object for that.

## 6. Verified by my own reasoning vs only read

Verified (I followed the argument and agree): Lemma 11.8; rescaling step in proof of Thm 1.1; proof of Thm 11.2; component-injection argument in Sec 11.2; Lemma 9.6; Lemmas 11.5-11.7 (elementary implicit-function bookkeeping); the bounded-limit branch of Thm 5.7 (isolated points of an analytic set do not accumulate); the Tschirnhaus/multiplicity-drop step in Prop 5.5 ((5.17) and the remark that P cannot be a perfect m-th power); that the side (2.17) with K >= 2 is close enough to vertical for Phragmen-Lindelof uniqueness to be possible; fold and canard-point hand checks of the Sec 9 subdivision.

Only read (plausible, unverified): Lemmas 2.2-2.6; proof of Thm 3.2 from Lemmas 3.6-3.9; Prop 5.5 beyond the multiplicity step (the "deferred floor" accuracy bookkeeping is very intricate); Sec 9.3 termination; Sec 10.2, 10.3, 10.5, Lemma 10.6; Sec 8.4.

Not read: Secs 3.2-3.4, 4.2-4.7, 5.1-5.2, 6.2-6.7, 7.1-7.5, 8.1-8.3, 8.5-8.9, 10.4.

## 7. Ranked weakest points (for an expert reader)

1. Secs 6-8 (pp. 67-118): that the actual ODE transfers satisfy Def 3.1 + Assumption 4.2 on the near-half-plane bands, with d-bar sources, safe columns, and above all "retestability" (Def 5.6). Especially Sec 8.4-8.7 (c -> 0 and c -> infinity: unfolding of saddle-node / resonant saddle) and Prop 6.6.
2. Sec 3.2-3.4 (Lemmas 3.3-3.7): the weighted maximum principle that upgrades "decay to every order" to `O(e^{-cV_p})` across nested bands.
3. Thm 4.4(4) (Secs 4.4-4.6): implicit-function closure for packets with "rapidly rotating dependent scales"; this is where the manuscript itself says the classical proof failed.
4. Thm 10.1(3) and Lemma 10.6: exhaustiveness of regimes for arbitrary sequences, including sequences off the physical graph (independent kernel arguments).
5. Sec 9.3 case 3 and Lemma 9.5 (termination, order of choosing thresholds).
6. Prop 5.5 part 3 (order of quantifiers between tolerance M, realization r, record accuracy A).
