> Sub-agent notes (AI-written, 2026-11-29/30), kept as written apart from local paths; passages on possible follow-up work are omitted from this copy. **One read, not a certification.**
> Summary and status: [`../../quintic-check.md`](../../quintic-check.md).

# Audit notes: "Two limit cycles for quintic Liénard systems" (OpenAI, 24 Sep 2026, 40 pp.)

Auditor's status line: **no gap found**. This is not a certification. What I re-derived myself, what I
only checked numerically, and what I only read are separated in section 0 and repeated per step.
No Lean was built or run; "it is in Lean" is treated as unverified throughout.

Source read: a text extraction of the paper (all 1793 lines, pp. 1-40). Scripts and raw outputs:
the auditor's working folder, not included (`sym.py`, `model.py`, `scan.py`, `scan.out`, `e2e.py`, `e2e_[A-F].out`).

---------------------------------------------------------------------------------------------------

## 0. Verdict and evidence classes

| Class | Items |
|---|---|
| **Re-derived by hand** (I reproduced the computation or the logical step) | (2.4), (2.5), (2.6); Lemma 2.2 formula; Prop 2.5 logic; Lemma 3.2 eqs (3.11), (3.12); Lemma 3.3 and 3.4 logic; (3.23), (3.24)-(3.25), R>0, S>0; Thm 3.6 assembly; Lemma 3.7; (4.3), (4.5)-(4.8), (4.10), (4.11), (4.16), (4.20), the endpoint forms of X, Z in (4.15), the second equality in (4.19); Lemma 4.3 formulas for V, l, w and the bound (4.31); Lemma 4.4 Cases 1, 2, 3 (all inequalities); Thm 4.1 closing argument; Prop 5.2 (both halves, incl. (5.8)-(5.9)); Prop 5.3 incl. (5.11); Lemma 5.4; Lemma 6.1; Section 6 derivative formulas (6.5), (6.7), (6.9), coefficient map, all four cases; Section 7 integrals and derivatives. |
| **Checked with sympy** (exact) | First equality of (4.19); (4.21) (with S eliminated through D*=0); both numerator reductions behind (4.28) implicitly via (4.21); (4.41) J and its endpoint factorizations; (4.43); (4.44); A endpoint values; (z-1)^3(z+1) factorization; table (2.9); J^{-1}b = (-1/35, 2/7). All returned 0 / matched. |
| **Checked numerically** (not proofs) | Schwarzian formula (4.29) against 7-point finite differences of the endpoint map (rel. error 1e-9..1e-13 at 131 points); D* > 0 (equivalently W > 0, i.e. Thm 4.1 for kappa>0) at 131 reliable parameter points; (4.31) at the 4 points where its hypothesis held; fitted-curvature monotonicity (Prop 5.2 at height 0) on three case-2 quintics; kappa+ > kappa- on a case-3 quintic; lambda+ < d0 < lambda- on a case-4 quintic. |
| **Only read** (plausible, standard, not re-derived) | Lemma 2.3 (smooth scaling at zero width), Lemma 2.4 (C^infinity convergence of r-derivatives as h -> 0 when phi ~ sqrt(u)), the uniform small-width expansions (3.8), (4.9), Lemma 5.1 remainder structure (constants checked), surjectivity part of Lemma 3.1, the "component" paragraph of Lemma 4.4 Case 2 (I followed it and found no hole, but it is the most delicate topological step), Intro claims about Odani / Hernandez Rosales / Chen-Li-Zhang-Zhang (refs [1], [7] post-date my knowledge; not looked up). |

Bottom line: every *identity* and every *sign argument* in Sections 2-6 that I attempted to re-derive
came out as stated. The residual risk sits in (i) regularity/limit lemmas I only read (2.3, 2.4, 5.1),
(ii) the thin numerical coverage of the hard region of Theorem 4.1 (strongly negative slope d, "Case 3";
see 2.3 below), and (iii) the fact that a 40-page proof audited once by one reader, in garbled pypdf
text, can hide an error I did not see. The Lean development (146 files, 16.7k lines) states a faithful
theorem (section 7 below) but we have not compiled it.

---------------------------------------------------------------------------------------------------

## 1. Section-by-section outline

Notation: system x' = y - F(x), y' = -x. On each half-plane put u = x^2/2 and use y as the
independent variable: du/dy = phi(u) - y with phi_±(u) = F(±sqrt(2u)). An orbit excursion in a
half-plane is an "arch" u(y) over an interval [y<, y>]. At base height h: half-width r = (y> - y<)/2,
relative midpoint M = (y> + y<)/2 - phi(h), v = dM/dr at fixed h. Angles theta = artanh(M/r),
L = artanh(v). k = phi'.

### Section 1 (Introduction)
- **Thm 1.1**: deg F <= 5 => at most two limit cycles (isolated nonconstant periodic orbits, counted
  once regardless of multiplicity); two is attained. Depends on everything below.
- Side claim: a proposed 4-cycle quintic example of Hernandez Rosales has exactly two cycles by
  Odani's theorem. **Not checked** (irrelevant to the proof).

### Section 2 (arch coordinates, matching)
- **Lemma 2.1** (global arc coordinates): for 0<h<t the arch with peak height t meets u=h exactly
  twice, transversally; width r(h,t) is an increasing bijection in t; |M|<r, |v|<1; r^2 >= 2(t-h).
  Depends on: u_yy = phi'(u)u_y - 1 (every critical point is a nondegenerate max). *Re-derived (2.4).*
- Transport along a fixed-peak arch ("characteristic"), D = d_h - alpha d_r, alpha = r/(r^2-M^2):
  **(2.5)** DM = M/q - k(h), Dv = -2Mr(1-v^2)/q^2, and in width parametrisation **(2.6)**
  h' = -r sech^2 theta, theta' = k(h) - sinh(2 theta)/r, L' = sinh(2 theta)/r. *Re-derived.*
  Key structural fact: the L-equation does not contain the profile at all; the profile enters only
  through k(h(s)) in the theta-equation.
- **Lemma 2.2** (profile variation at fixed h, r): first variation of the midpoint is a positive-kernel
  integral of the profile variation; hence a pointwise larger translated profile gives a strictly larger
  M. Table (2.9) of moments at the zero profile. *Formula re-derived; table checked by sympy.*
- **Lemma 2.3** (zero-width scaling): M = k r^2/3 + O(r^3), v = 2k r/3 + O(r^2), smooth remainders.
  *Read only.*
- **Lemma 2.4** (extension to height 0 where phi ~ e sqrt(u) is not smooth): limiting endpoints a(t)<=0<=b(t);
  the transverse set {a<0<b} is an open ray in t; M(0,r) smooth on an open width ray I_phi; all
  r-derivatives of M(h,r) converge locally uniformly as h->0. Depends on rewriting dy/du = 1/(phi(u)-y),
  continuous in u and smooth in y. *Read only; the mechanism is right.*
- **Prop 2.5** (matching): images of nonconstant periodic solutions <-> zeros of
  Delta(r) = M_+(0,r) - M_-(0,r) on I = I_+ ∩ I_-; isolated orbits <-> isolated zeros. *Re-derived, see section 3.*

### Section 3 (quadratic fit)
Model profile q(u) = lambda u + kappa u^2/2; H(lambda,kappa,r) = its midpoint at base 0, width r.
P = H_lambda, Q = H_kappa, R = P_r, S = Q_r, G = PS - QR.
- **(3.3)** P>0, Q>0 from Lemma 2.2.
- **Lemma 3.1**: reference characteristics (j, Theta, L)_kappa(s, z) labelled by peak slope z;
  d_z j > 0, d_z Theta > 0, d_z L > 0; z -> Theta_kappa(s,z) is a bijection onto R.
- **Lemma 3.2** (curvature comparison): for an arbitrary profile, E = k(h(s)) - J_kappa(s, theta(s))
  satisfies E' + aE = -s(phi''(h(s)) - kappa) sech^2 theta with a>0, and the label z(s) of the reference
  arc through (s, theta(s)) obeys z' = E / d_z Theta. So phi'' >= kappa along the arch forces
  L(r) >= L_kappa at the same final angle. *Both ODEs re-derived.* This lemma is the workhorse; it is used
  in 3.3, 3.4, 5.2, 5.4.
- **Lemma 3.3**: at fixed (r, M), the model's v-hat is strictly increasing in kappa with positive
  derivative G/P. So G>0. (Quantitative lower bound to get a strict derivative, not just monotonicity.)
- **Lemma 3.4**: L-hat(r,M,kappa) -> ±infinity as kappa -> ±infinity. (Monotone-convergence argument:
  bounded L-hat would bound integrals of j_n over two intervals, contradicting
  j_n(b) - j_n(c) = kappa_n * integral -> infinity.) *Followed in full; I think it is correct.*
- **Lemma 3.5**: R>0, S>0; width identity (3.23) kappa P + lambda = (r H_r + H)/(r^2 - H^2). *Re-derived.*
- **Thm 3.6** (global quadratic fit): for every r>0, (lambda,kappa) -> (H, H_r) is a diffeomorphism of
  R^2 onto (-r,r) x (-1,1). Depends on 3.1-3.5.
- **Lemma 3.7** (transport of the fit): for any profile, with (lambda,kappa)(h,r) the fitted parameters,
  P lambda_r + Q kappa_r = 0, D kappa = -(R/G)(lambda - k(h)), D lambda - kappa = (S/G)(lambda - k(h)).
  *Re-derived.* Meaning: the fitted parameters only move when the fitted slope lambda disagrees with
  the true slope k(h) at the base.

### Section 4 (model inequality)
- **Thm 4.1**: (R/G)_r <= 0 for all (lambda,kappa,r), partial derivative at fixed model parameters.
  Equivalent to W := R S_r - S R_r >= 0 by (4.3). *Equivalence re-derived.*
- (4.5)-(4.8): transport D W = (2 gamma + 3 alpha_r) W + gamma_r G_r - gamma_rr G. *Re-derived.*
- (4.9)-(4.10): W = 16 r^3/45 + O(r^4) > 0 at small width. *Leading term re-derived.*
- **Lemma 4.2**: endpoint coordinates (m, n) = (r-H, r+H), l = dn/dm, w = l_m/l, S = Schwarzian of n(m).
  Determinant identity X_m Z_mm - Z_m X_mm = [positive] * D* = (3 kappa^2 / m_r^3) W, where
  D* = (m-n)S + [1 - 2n/m + l(2m/n - 1)] w + (m+n) w^2/2. And at a zero of W,
  gamma_rr - sigma_0 gamma_r has the sign of (w* - w)/(m - n), w* explicit. *Sympy-verified + chain rule re-derived.*
- **Lemma 4.3**: closed form for the Schwarzian (4.29) via a Riccati linearisation (V = exp(-∫(bu+d/2)),
  U = uV satisfy a linear system; U solves a second-order linear ODE so the endpoint correspondence is
  "projective" and its Schwarzian is the difference of the potential at the two endpoints); integral
  formula (4.30) for w; bound (4.31). *(4.30), (4.31) re-derived; (4.29) confirmed numerically.*
- **Lemma 4.4**: kappa>0 and W=0 => gamma_rr - sigma_0 gamma_r > 0. Three cases by (m<=n), (m>n, l>=1),
  (m>n, l<1). In fact Cases 1(m=n) and 2 show D*>0 (no zeros), Case 1 (m<n) and Case 3 give the sign.
  *All inequalities re-derived.*
- Closing: W>0 near the peak of every model characteristic; at a first zero the outward derivative
  would be positive; contradiction. kappa<0 by reflection; kappa=0 by continuity (only W>=0).

### Section 5 (shape conditions)
- **Lemma 5.1**: kappa = phi'' + (2/7) phi''' r^2 + ..., lambda = k - (1/35) phi''' r^4 + ... *Constants checked.*
- **Prop 5.2**: phi''' > 0 on (0,inf) => lambda < k(h) and kappa_r > 0 for all h, r>0 (reversed for phi'''<0).
  Depends on 3.2, 3.6, 3.7, **4.1**, 5.1.
- **Prop 5.3**: ((phi' - d)/u)' > 0 => lambda - h kappa < d. Depends on 2.2, 3.7, 5.1 (not on 4.1).
- **Lemma 5.4**: fitted kappa lies between min and max of phi'' on [h,t]. Depends on 3.2 (not on 4.1).

### Section 6 (quintic bound)
phi_±(u) = d0 u + b0 u^2 ± p(u), p = e u^{1/2} + c u^{3/2} + a u^{5/2}, a >= 0 WLOG (x -> -x, t -> -t).
- **Lemma 6.1**: f' = b q with b>0, q nondecreasing => at most 2 isolated zeros; f'>0 at every zero => at most 1.
- **Case 1** (e,c >= 0): p>0, no periodic orbit (classical: one-signed odd part). Uses nothing from 3-5.
- **Case 2** (e>=0, c<0): p'''>0 => kappa_+ increasing, kappa_- decreasing in r (Prop 5.2) =>
  Delta' = A Delta + B (kappa_+ - kappa_-), B>0 => at most 2 (Lemma 6.1). **Only case needing Thm 4.1.**
- **Case 3** (e<0, c>=0): p''>= delta>0 on bounded u => kappa_+ > kappa_- (Lemma 5.4) => Delta'>0 at zeros => at most 1.
- **Case 4** (e<0, c<0): u p'' - p' > 0 => lambda_+ < d0 < lambda_- (Prop 5.3) => at a zero kappa_+ > kappa_- => at most 1.

### Section 7 (sharpness)
F_eps = eps(4x - 20x^3/3 + 8x^5/5); first-order energy balance Q(s,0) = -pi s^2 (s^2-1)(s^2-4), simple
zeros at s=1,2, IFT.

---------------------------------------------------------------------------------------------------

## 2. The load-bearing steps

### 2.1 Theorem 3.6 (global quadratic fit) — complete as written, as far as I can tell
Idea: fix r and M. For each curvature kappa there is exactly one slope fitting M (P>0). Then the
remaining datum v is strictly increasing in kappa (Lemma 3.3, from the curvature comparison 3.2)
and sweeps (-1,1) (Lemma 3.4). Jacobian = G > 0 gives smoothness.
- I followed 3.2 -> 3.3 -> 3.4 -> 3.5 line by line and re-derived the ODEs. Small-r sanity:
  H ~ lambda r^2/3 + kappa r^4/15 gives Jacobian 2r^5/45 > 0, consistent.
- Could not fully verify: the statement that d_z Theta ~ s/3 > 0 uniformly near s=0 (needs Lemma 2.3's
  smooth remainders), and surjectivity z -> Theta (short ODE argument, looked fine).
- My fit solver (e2e.py) found a fit at every (M, v, r) it was given that it could reach numerically,
  with no sign of non-uniqueness (weak evidence only).
- Counterexample shape: two different quadratics lambda u + kappa u^2/2 whose base-0 arches have the same
  endpoints (a,b) *and* the same derivative da/db; or data (a,b,a') with a<0<b, a'<0 matched by no quadratic.

### 2.2 Lemma 3.7 (transport) — complete; re-derived
Pure chain rule plus the observation that Dv in (2.5) depends only on (M,v,r) and therefore is the same
for the actual arch and its fitted quadratic. No hidden hypothesis. A failure here would have to be an
algebra slip; I found none.

### 2.3 Theorem 4.1 ((R/G)_r <= 0) — complete as written; the heaviest step
Structure: W>0 at small width; transport identity for W; at a hypothetical first zero the sign of
DW is reduced (Lemma 4.2) to comparing w = (log n')' with an explicit w*; Lemma 4.3 supplies the
Schwarzian in closed form and an upper bound for w; Lemma 4.4 does the case analysis.
- I re-derived (4.5)-(4.8), (4.11), (4.20), the two chain-rule/scaling facts behind the second equality of
  (4.19), the integral formula for w and the bound (4.31) (including int_0^inf f_nu^{-2} = 1/(nu - d/2)),
  and every inequality in Cases 1-3 of Lemma 4.4 (T>=0 and T<0 subcases included). Sympy confirmed the
  long identities (4.19 first equality, 4.21, 4.43, 4.44, J, A).
- Independent numerical test that bypasses the transport argument: since W = [positive] * D* / kappa^2
  by (4.19) (which I verified), W>0 <=> D*>0. `scan.py` integrates the model arch with a 34-digit Taylor
  integrator and gets l, w, S by 7-point differences. Result: 167 grid points (n=1 normalisation,
  d in [-12,12], b = kappa/2 in [1e-3, 300]); 3 timed out; 36 discarded because the integrator/differences
  were visibly unreliable (l<0 or Schwarzian mismatch > 1e-6; all at strongly negative d where the arch is
  canard-like and exponentially sensitive); **131 reliable points: D*>0 at 130, and one apparent D*<0**
  (d=8, b=0.001, value -0.058 against terms of size 5e7). I recomputed that point at 50 digits with step
  sizes 2e-3, 5e-4, 1.5e-4: D* = -0.0577, +0.00926, +0.0095165, converging to the closed-form-S value
  +0.0095186. So it was finite-difference truncation, not a counterexample (D* scales like b^2 and the
  cancellation is 1e-9 relative there).
- **Coverage caveat (important):** only 11 reliable points lie in Case 3 (m>n, l<1) and they have
  d in [-1.2, -0.2]; only 22 in Case 2. The region where the paper's hardest estimate is needed
  (d << 0, large m/n) is exactly where my numerics broke down. So Thm 4.1 in that region rests on my
  reading of Lemma 4.4 Case 3, not on numerics.
- It is notable that numerically W never vanishes for kappa != 0, i.e. Lemma 4.4 looks vacuous in
  practice; the paper only needs the sign at a hypothetical zero.
- Counterexample shape: a quadratic profile d u + b u^2 (b>0, almost certainly d<0 with m>n, l<1) and a
  width where D* <= 0. Equivalently, for the even quartic Liénard system F = d x^2/2 + b x^4/4, a half-return
  map n(m) whose Schwarzian/log-derivative violate D*>0.

### 2.4 Propositions 5.2 / 5.3 and Lemma 5.4 — complete; re-derived
- 5.2 first half (lambda < k): three sign patterns of the forcing f = -s sech^2 theta (phi''(h(s)) - kappa),
  two excluded because they make the label z(s) monotone, contradicting equality of the two L-integrals
  (5.6) (the fit matches v). I checked that the excluded cases are exhaustive and that "E crosses zero
  before r" really gives E(r)>0.
- 5.2 second half (kappa_r > 0): differentiate D kappa = -C (lambda - k) in r; I recomputed (5.8)-(5.9);
  source term -(C_r)(lambda-k)... with C_r <= 0 (Thm 4.1) and lambda - k < 0 has the right sign; start from
  kappa_r ~ (4/7) phi''' s > 0. Linear ODE with nonnegative source keeps positivity. Correct.
  Note that the hypothesis is used only along the arch (u in [h,t]), so the statement localises to
  bounded u: this matters for the degree-6 discussion.
- 5.3: I = lambda - h kappa - d starts negative at the peak; DI = (S + hR)(lambda - k)/G; at a zero of I,
  Lemma 2.2 forces lambda > k(h). Correct; does not use Thm 4.1.
- 5.4: direct from 3.2. Correct.
- Numerical end-to-end test at base height 0 (`e2e.py`; arches integrated in the physical plane with
  variational equations, fit solved by Newton with homotopy), r from 0.5 up to ~2-2.5:
  - A: F = 1.2x + 0.7x^2 - 2x^3 - 0.3x^4 + 0.48x^5 (case 2): kappa_+ strictly increasing, kappa_- strictly
    decreasing on all 63 fitted widths; q = kappa_+ - kappa_- increasing from -243 to +4.8.
  - B: 0.4x + 1.5x^2 - (2/3)x^3 + 0.5x^4 + 0.16x^5 (case 2, strong even part): same, 74 widths.
  - C: 0.05x - x^2 - 0.9x^3 + 0.8x^4 + 0.25x^5 (case 2, small e): same, 81 widths.
  - D: -x + 0.5x^2 + x^3 - 0.4x^4 + 0.2x^5 (case 3): kappa_+ - kappa_- in [18, 166] > 0 on 41 widths (as claimed;
    monotonicity is not claimed and does not hold).
  - E: -x + 0.5x^2 - x^3 + 0.4x^4 + 0.2x^5 (case 4, d0 = 1): lambda_+ in [-8.3, -3.2] < 1 < lambda_- in [12.3, 14.6].
  These are moderate-amplitude, non-stiff examples. They do **not** probe the slow-fast (canard) regime
  that this repository studies, where my fit solver fails.
- Counterexample shape for case 2: a quintic with e>=0, c<0, a>=0 where kappa_+(0,r) is somewhere
  decreasing. For cases 3/4: a zero of Delta with kappa_+ <= kappa_-.

### 2.5 Section 6 sign partition — complete; re-derived
- Coefficients: p''' = (3e - 3cu + 15au^2)/(8u^{5/2}); p'' = (-e + 3cu + 15au^2)/(4u^{3/2});
  u p'' - p' = (-3e - 3cu + 5au^2)/(4 sqrt u). All correct. Sign vectors in (e,c,a):
  p:(+,+,+), p''':(+,-,+), p'':(-,+,+), up''-p':(-,-,+). With a>=0 these four patterns are exactly the four
  sign choices of (e,c), with strictness coming from the strict inequality on e or c. Exhaustive,
  including a=0 and e=0 or c=0.
- Case 2: Delta' = A Delta + B q is a correct two-step mean-value decomposition (B>0 from v-hat_kappa = G/P).
- Height-zero limits: case 2 only needs monotone limits (fine). Case 4 needs strictness at h=0 and the
  paper handles it (k_+(h) -> -infinity makes dI/dh > 0 near 0). Case 3 uses a uniform delta. Fine.

---------------------------------------------------------------------------------------------------

## 3. The reduction (periodic orbits <-> zeros of Delta)

- One equilibrium only (x = 0, y = F(0)); every periodic orbit crosses x = 0 transversally (x' = y - F(0) != 0
  off the equilibrium) and has both signs of x. Each half-plane excursion is an arch with a unique peak
  (Lemma 2.1). The half-return maps are strictly decreasing, so the full return map on the positive y-axis
  is strictly increasing; an increasing map has no periodic points of period > 1, so **every** periodic
  orbit meets the positive y-axis exactly once and consists of one right arch and one left arch.
  There is no "orbit surrounding several equilibria" issue: there is one equilibrium and all periodic
  orbits are nested around it. I agree the reduction covers all periodic orbits.
- Matching: both arches have the same endpoints <=> same width r and same midpoint <=> Delta(r)=0 with r in
  I_+ ∩ I_-. Arches with an endpoint at the equilibrium are excluded correctly (they are not periodic orbits).
  Distinct zeros give distinct orbits because r + M_+(0,r) is strictly increasing (|M_r|<1).
- Non-hyperbolic cycles: nothing in the count uses hyperbolicity. Lemma 6.1 counts isolated zeros of a
  C^1 function whose derivative is (positive) x (nondecreasing); a double zero is counted once, and at most
  two isolated zeros exist in total. Semi-stable cycles are therefore included.
- Non-isolated orbits (centres, period annuli): Prop 2.5 proves isolated orbit <=> isolated zero in both
  directions, using a local return map and compactness; boundary orbits of a zero interval are non-isolated
  and not counted, consistent with the definition. For polynomial F, Delta is real-analytic on J anyway.
  Example: p = 0 (F even) gives Delta = 0 identically, a centre, zero limit cycles: handled in Case 1.
- The definition in the Lean statement (`IsLimitCycle`: periodic orbit C with an open U ⊇ C such that
  every periodic orbit *contained in* U equals C) is at least as permissive as the paper's, so the
  Lean upper bound, if it compiles, is not weaker than the paper's claim.
- I see no gap in the reduction. The one thing I only read is the smoothness of M_±(0,r) (Lemma 2.4).

---------------------------------------------------------------------------------------------------

## 4. Sanity checks against known results

- **Rychkov (odd quintic, <= 2):** odd F means d0 = b0 = 0; the bound <= 2 arises only in Case 2 (signs +,-,+),
  the classical two-cycle sign pattern. Consistent.
- **Li-Llibre (degree 4, <= 1):** set a = 0. Then the sign of the odd part can be flipped freely
  (the reflection x -> -x, t -> -t). (e,c)=(+,+) or (-,-): one-signed p, no cycle. (e,c)=(-,+): Case 3, <= 1.
  (e,c)=(+,-): flip to (-,+), Case 3 again, <= 1; e=0 or c=0 fall into Case 1. So the paper's machinery,
  restricted to degree 4, yields **<= 1**, reproducing Li-Llibre, and it does so using only Thm 3.6 and
  Lemma 5.4 (no Thm 4.1). I derived this myself; the paper does not remark on it. With b0 = 0 Case 3 is
  the classical Zhang Zhifen condition (f(x)/x monotone); the content is that a quartic even term does not
  break it. Plausible and consistent, but a strong corollary worth an independent look.
- **Perturbative regime F = eps f:** for a general odd part the first-order averaged function is
  A(U) = ∫ sin t · p(U sin^2 t) dt, a positive mixture of dilations of p. I checked that each hypothesis
  (p>0; p'''>0; p''>0; (p'/u)'>0) passes to A and gives at most 0, 2, 1, 1 positive zeros of A respectively.
  So the general-profile statements of Section 5 are consistent with averaging theory.
- **Degree 7 odd part** (p gets g u^{7/2}): p''' ∝ 3e - 3cu + 15au^2 + 105 g u^3 etc. The method then covers
  only a>=0, g>=0 (or all signs flipped) and says <= 2. The Lins-de Melo-Pugh three-cycle pattern
  (+,-,+,-) is *not* covered, as it must not be. Consistent. (Untested: whether any known degree-7
  example with four cycles has even part of degree <= 4 and odd signs (e>=0, c<=0, a>=0, g>=0); if one
  existed it would refute the general-profile Case 2 argument. I do not know of one.)
- **Degree 6 (De Maesschalck-Dumortier, 4 cycles) — the method does break, at three identifiable places:**
  degree 6 adds g0 u^3 to the *even* part, phi_± = d0 u + b0 u^2 + g0 u^3 ± p(u). Then
  - Case 2 needs phi_+''' = 6 g0 + p''' > 0 and phi_-''' = 6 g0 - p''' < 0, i.e. p''' > 6|g0|; but
    p''' = O(u^{-1/2}) -> 0 as u -> infinity, so this fails for every g0 != 0 at large u.
  - Case 3 needs sup phi_-'' < inf phi_+'' over the arches; phi_±'' = 2 b0 + 6 g0 u ± p'' are no longer
    separated once 6|g0| t exceeds 2 inf p''.
  - Case 4 needs ((phi_±' - d0)/u)' = 3 g0 ± (p'/u)' of opposite signs; (p'/u)' = O(u^{-1/2}) -> 0, fails.
  Only Case 1 (one-signed odd part, no cycles) survives in every degree, and that is classical.
  The quintic structure is used in exactly two ways: (i) the even part of F, of degree <= 4 in x, is a
  quadratic in u, i.e. it is *a member of the comparison family*, so it contributes nothing to phi''',
  a constant to phi'', and a constant to (phi' - d0)/u; (ii) the odd part has three coefficients, and with
  a >= 0 the four sign patterns of (e,c) match four one-signed differential expressions. In degree 6
  (i) fails; in degree 7 (ii) fails.
  **So the argument does not "prove" <= 2 in degree 6. No refutation from this test.**
- Parity check: a>0 makes infinity repelling in backward time (dissipative); e<0 makes the origin a source,
  so the cycle count with multiplicity is odd, and the paper's "<= 1" in Cases 3/4 means exactly one
  (hyperbolic or of odd multiplicity). e>0: even count, <= 2 distinct. Consistent.

---------------------------------------------------------------------------------------------------

## 5. Sharpness (Section 7)

F_eps = eps (4x - (20/3)x^3 + (8/5)x^5). Energy E = (x^2+y^2)/2, E' = -eps x f(x) (checked). One-turn
displacement (P^2 - s^2)/2 = eps Q(s,eps), with Q smooth because the return time is smooth near the
compact unperturbed circle. Q(s,0) = -pi s^2 (4 - 5 s^2 + s^4) (I recomputed the three sine integrals);
simple zeros at s=1,2 with Q_s = 6 pi, -48 pi (checked). IFT gives two roots for small eps; P+s>0 turns
Q=0 into P=s; s(P_s - 1) = eps Q_s != 0 gives simple fixed points; uniqueness of the positive intercept
(Prop 2.5) gives distinctness. With the upper bound this gives exactly two.
**Rigorous as written.** It is the standard first-order Melnikov/averaging argument; nothing is novel
and nothing is missing (the "common eps range" and continuity of Q_s at the moved roots are stated).
Note it is a small-amplitude-of-F example (case 2 pattern +,-,+), not a canard example.

---------------------------------------------------------------------------------------------------

## 6. Comparison with slow-fast (canard) methods, and reusable ideas

How it differs:
- No small parameter, no blow-up, no slow divergence integral, no cyclicity-of-limit-periodic-sets.
  Slow-fast results (Li-Lu, Dumortier-Roussarie et al.) bound the number of cycles bifurcating from a
  given canard cycle as eps -> 0; they are local in parameter space and say nothing uniform at finite eps.
  This paper works at fixed F and all amplitudes simultaneously.
- The object compared is not a return map near a limit set but the two *half*-return maps, each encoded
  by (M, v) as a function of width and then by a fitted quadratic (lambda, kappa). The count comes from
  monotonicity of a scalar (kappa_+ - kappa_-) in the width, not from a divergence integral.
- Degenerate cycles are counted directly (no genericity/perturbation step).
- Relation to this repo's two-cycle work on case-II transitory canards: the paper's Case 2 (e>=0, c<0, a>=0)
  contains the two-cycle sign pattern; its bound "<= 2 for all eps" would subsume a slow-fast cyclicity
  bound <= 2 for those shapes if correct. It gives no information on *where* the cycles are or on
  the existence of two canard cycles.


## 7. Lean (text only, not compiled)

- `Model.lean`: `vectorField F z = (z.2 - F.eval z.1, -z.1)`; `IsPeriodicOrbit` = range of a nonconstant
  periodic global solution; `IsLimitCycle` as in section 3 above. `Main.lean`:
  `(∀ F, F.degree ≤ 5 → {C | IsLimitCycle F C}.encard ≤ 2) ∧ (∃ F, F.degree ≤ 5 ∧ ... encard = 2)`.
  This matches Thm 1.1 (degree in `WithBot ℕ`, so F = 0 is included; fine). No statement drift visible.
- `upper_bound` is in `UpperAssembly.lean:67`; cases in `CoefficientCases.lean` (`third_pos_case2`,
  `curvature_lower_case3`, `intercept_pos_case4`), `Cr_nonpos` (Thm 4.1) in `CurvatureTransport.lean:32`,
  fit in `GlobalFit.lean`, Schwarzian in `Schwarzian*.lean`, `Riccati*.lean`.
- A text grep for `sorry`, `axiom`, `native_decide`, `implemented_by`, `unsafe` over the 146 files returned
  nothing. That is a grep, not a build or an axiom audit.

---------------------------------------------------------------------------------------------------

## 9. Housekeeping
- `pip install sympy` was run into the scratch venv (a PyPI download; sympy was not present). No other
  network access; no literature look-ups were made; nothing in the git repository was modified.
- Refs [1] (arXiv:2608.19542) and [7] (Hernandez Rosales preprint) post-date my knowledge and were not verified.
