> Sub-agent notes (AI-written, 2026-11-30), kept as written apart from local paths. **An audit, not a verification.**
> Manuscript: OpenAI, *Uniform bounds for planar polynomial limit cycles* (family 143 of `github.com/openai/math`;
> copy in `../sources/`). Summary: [`README.md`](README.md).

# Fifth-pass audit: Lemma 3.5 / Lemma 3.7 (cutoff sources, rectangle step), source cost of Section 6, connector model (11.3)

Manuscript: "Uniform bounds for planar polynomial limit cycles" (OpenAI, 24 Sep 2026). Audit date 2026-11-30.
Sources: `../oai_uniform/paper.txt`, page images in `../oai_uniform_s23/pg/` (pp. 28, 29, 32) and `pages/` here (pp. 32, 86, 148).
Scripts: `scripts/a1_noslack.py`, `scripts/a2_lemma35.py` (output `scripts/a2_lemma35.out`), `scripts/b1_source_cost.py`.

## 0. Bottom line

- **No error found (0 items (d)).** The steps of Lemma 3.5 and Lemma 3.7 that pass 3 left open are now closed by my own
  derivations, *conditionally on Section 2* ((2.9)-(2.11), (2.19), (2.21)) and on (3.11)-(3.12). Section 2's general induction
  (Lemma 2.4) is still only spot-checked; that condition has not gone away.
- One sentence stays open: the closing sentence of Lemma 3.7 uses a term ("nominal pointwise cutoff variants") that is used
  nowhere else in the manuscript. Under the only reading I can give it, it follows from (3.37) and the last sentence of Def 3.1(4).
- The no-slack observation is confirmed and sharpened: with cutoff precision `e^X/(X log X (loglog X)^2)` in flag A, a nonzero
  function with zero formal data exists; the proof needs `e^X/(X log X)`. The window is `(loglog X)^2`.
- The proofs of Lemmas 3.5-3.7 need **no more** than (3.7). For cutoff costs they need *less* (slack `g'` or `Lambda_i`,
  or `e^{f_r - f_k}` for mixed costs). The item with zero slack is the join cost `V_i`, not the cutoff cost.
- Section 6: the claimed cost `e^{-c|Q0|}` is of exactly the form (3.7), with linear exponent and no logarithmic shortfall,
  on both test instances. What I tested is the formal-series side and the leading band; Lemma 6.2's general Gevrey bound stays (c).
- Section 11 connector model: complete as written for what it claims.

## 1. Target A

Notation as in the manuscript: level `n`, `i = n-1`, `t = f_n(u)`, `lambda = Lambda_n(u)`, `g = f_i - f_n`, `r0 = g'(u_a)/Lambda_n(u_a)`,
`x = Re L^_n`, cutoff label `r < j <= n` dependent, `sigma = sigma(r) >= j`, `F = f_r(u)`, cost `U = e^{Re f_{r,j}}` (simple) or
`U cos(Im f_{k,j})`, `k >= j` (mixed).

### A1. Exhaustiveness of the four cases (closed)
`f_r = a Z_sigma (1+o(1))` on the real path (leading child, `a > 0`), so `F ≍ Z_sigma`.
- `sigma < n`: source lies on an inner band `j <= sigma`; (3.12).
- `sigma = n`: then `F ≍ e^t`, so automatically `F > t^3`; this is (3.25).
- `sigma > n`: `F <= t^{3/2}` | `t^{3/2} < F <= t^3` | `F > t^3`; (3.21)-(3.22) | (3.23) | (3.24).
The split is a dichotomy in `sigma` and a trichotomy in `F`; nothing is left out. Mixed costs: `k >= n` (then `0 <= Im f_k <= Im f_n < pi/2`,
so `cos(Im f_k) >= cos(Im f_n)` and `x <= e^{Re f_n} cos(Im f_n)`), or `k < n` (then `j <= k` is an inner band and
`cos(Im f_k) >= eps/Lambda_j + (Lambda_j - Lambda_k)/Lambda_j >= c/Lambda_k`, from (2.21) with `p = j` and (3.11)).
Each case re-derived:
- small F: Taylor error `v^2 F polylog F <= F polylog F / lambda^2 -> 0`; `F >= f_i` since `r <= i`; so `U/x >= c e^{g(u)}`,
  and with (3.20) (backward) and monotonicity of `e^g/g'` (forward), `>= c e^{g0}`. Mixed `k<n`: `U/x >= c e^{g+Delta}/(1+g'+Delta') >= c e^g/g'`.
- middle F: `f_sigma = O(log t)`, `Lambda_sigma/lambda -> 0`, phase of `Z_sigma` tends to 0, later affine terms are `o(Re Z_sigma)` by the
  *real-part* comparison (2.19) (moduli alone would not suffice: `e^{-(f_sigma - f_k)}` can be much larger than `1/lambda`).
- large F, `sigma > n`: `cos(Im f_sigma) ≍ eta + d >= c J'/lambda >= c/lambda`; `F/lambda >= t^2/polylog t` dominates `t + g0 + log F`.

### A2. "(3.25) ... also holds on the relevant inner contours" (closed)
For `sigma = n`: `Re f_r = a Re Z_n + sum_{k>n} a_k Re Z_k + Re b`. By definition `Re Z_n = x + A sum_{k>n} Re Z_k + Re(Z_n/f_n^K)`,
and `Re Z_k > 0` for `k > n` on the whole level-n domain. Hence `Re f_r >= a x + (aA - max|a_k|) sum Re Z_k + a Re(Z_n/f_n^K) - C`.
(2.22) gives `Re(Z_n/f_n^K) >= c e^t/t^{K+1}` for **all** `|theta| <= pi/2` (`cos theta + (K theta/a) sin theta >= c/a` on the whole interval),
not only near vertical. This is pure algebra in the rates evaluated at the point's own background `b_j`, and `x` is defined from the
proxies of those same piecewise rates with `o(1)` error, absorbed by the buffer. So it holds on inner bands for the same reason.

### A3. (3.29) (closed)
`df_sigma/dt = Lambda_sigma/lambda = 1 - d`. Integrating from `t-L` to `t`: `f_sigma(u') = f_sigma(u) - L + int d`, i.e.
`Z_sigma(u') = q Z_sigma(u) exp(int_{t-L}^t d)`. By (3.28) `d` varies by `1+o(1)` over a `t`-interval of length `L = O(log t)`, so
`0 <= int d <= (1+o(1)) d L <= (1+o(1)) d log(1/d) <= 1/e + o(1)` (using `q >= d`). Hence `q Z_sigma(u) <= Z_sigma(u') <= 1.5 q Z_sigma(u)`.
Then `x <= C e^t eta <= C e^t q` and `x >= rho x_a ≍ e^{t0}` give `t - L >= t0 - O(1)`; (3.26) gives `g(u') >= c g0`;
`g(u') <= f_i(u') <= f_r(u') ≍ Z_sigma(u')`; so `F(eta+d) >= F q ≍ Z_sigma(u') >= c g0`. (3.17) follows.
Numerics (flags E, three levels, `f_1 = Z_3`, `f_2 = f_3 + capped gap`, `d` = 1e-3, 5e-5, 0.5): `Z_3(u')/(q Z_3(u))` in [1, 1.42];
`Re f_1/(F(eta+d))` >= 0.67; min `log(U/x)/g0` over all scanned sources with `x >= rho x_a` = 0.107, 0.106, 0.36 at `rho = 0.1`
(i.e. `c ≈ rho`, as the derivation predicts).

### A4. (3.37) for cutoffs (closed)
Rectangle points lie in the tube `|v| < 2W/Lambda_i`, where every phase of index `>= n` is `<= 2W Lambda_n/Lambda_i <= 2W/M0`.
- `sigma < n`: (3.12), `U >= exp(c e^X/polylog)`.
- `sigma >= n`, `F <= T^{3/2}`: `Re f_r = F + O(W^2 F polylog F/T^2) = F + o(1)`, `F >= f_i = X`, so simple `U >= c e^X` (slack `Lambda_i`).
  Mixed, `k <= i`: source on an inner band `j <= k`, `cos >= c/Lambda_k`, and `r < k` gives `F >= f_k`, so
  `U Lambda_i/e^X >= c e^{Delta} Lambda_i/Lambda_k = c e^Delta/(1 + Delta'/Lambda_i) >= c`. Mixed, `k >= n`: cosine `>= 1/2`.
- `F > T^{3/2}`: leading phase small, `Re f_r >= cF >= c T^{3/2}`.
Numerics: on the tube wall in flags E and D, `log(U Lambda_1/e^X)` between 8.7 and 1.2e6 (always positive).

### A5. "The selected component, where |Y| < W, cannot meet those walls" (closed)
Take the tube over a `u`-interval on whose end columns `f_i(u) < X0 - 2` resp. `> B1 X0 + 1` (or the stopped column). (2.11) with `p = i`,
`C = 2W` gives on the walls `Y = ±2W(1+o(1))` and on every column `X = f_i(u) + o(1)`. `Omega = {X0-1 < X < B1 X0, |Y| < W}` is open, and
its closure has `|Y| <= W`, so it is disjoint from the walls and from the end columns. Therefore the boundary of the component `Omega_0`
through the real ray lies in `{X = X0-1} ∪ {X = B1 X0} ∪ {|Y| = W}` (plus the stopped column). `w∘f^_i` is harmonic and positive on `Omega_0`
and vanishes on the first and third sets; no injectivity of `f^_i` is needed. The target is in `Omega_0`: on the vertical segment from `u_a`
to `s_a`, `X = X0 + o(1)` and `|Y|` grows to about `pi/2 < W`. Numerics: `Y/(2W)` on the walls = 0.99998-1.00000, `X - f_i(u)` between -0.09 and 0.
Caveat seen numerically: flag D at `u0 = 2` has `Lambda_1/Lambda_2 = 15 < 2W`; the regime `Lambda_i/Lambda_n >= M0 >> W` has not started
there. Not a contradiction ("sufficiently far").
Remaining edges, checked: right edge needs `c3 B1 > 1 + kappa(B1-1)`, which is (3.40); stopped column is a central bounded-slope target
with `H x_a ≍ e^{f_i}/g' ≍ V_i`, and `w <= C c4 V_i` there.

### A6. Closing sentence of Lemma 3.7 (not closed; class (c))
"Nominal pointwise cutoff variants differ there by errors with the same lower cost, so satisfy the same bound." The word "nominal" occurs
once in the manuscript. Reading: the local holomorphic determinations from which the C^1 data are interpolated. Def 3.1(4) ends "Local
versions differ only by the stated errors", i.e. by `e^{-cU}`; (3.37) gives `U >= c V_i` at every point of the rectangle, hence the
sentence. Note that the d-bar bound in Def 3.1(4) alone controls the difference of two determinations only where the partition has
nonzero gradient; the sentence needs the quoted last sentence of (4) as a pointwise hypothesis. Not needed for the bound on the
interpolated `G` itself.

### A7. The no-slack observation (independently re-derived, sharpened)
Flag A (`f_1 = Z_2 = X+iY`, `f_2 = e^s`, `Lambda_1 = X log X`). `G_L = exp(-e^{Z_2}/L(Z_2))`:
`log|G_L| = -e^X (L cos Y + Y L' sin Y)/L^2 (1+o(1))`, which is `<= 0` for `Y <= pi/2 + (pi/2)L'/L`. Cut `G_L` off in
`pi/2 < Y < pi/2 + (pi/4)L'/L`. Then: holomorphic across the real ray; bounded on band 1 and on the support in band 2; level-1 transition
exact with child exponent 0; level-2 transition trivially zero; d-bar source of precision `≍ e^X L'/L^2`. All hypotheses hold except (3.7).
- `L = id`: precision `(pi/4) e^X/X^2` (numerics: `precision * X^2 / e^X` = 0.800, 0.789, 0.786, 0.7855 at X = 50, 200, 1e3, 1e4). Pass 3's C4, confirmed.
- `L = loglog`: precision `≍ e^X/(X log X (loglog X)^2)`; `precision * Lambda_1/e^X` = 0.42, 0.28, 0.21, 0.16, tending to 0 like `(loglog X)^{-2}`.
The proof needs `U >= c e^X/Lambda_1` (3.37). So the requirement is sharp up to `(loglog X)^2`, and the same computation shows the
mismatch of `G_L` at a 1-good contour is `e^{-eps V_1/loglog X}`, missing the join requirement `e^{-cV_1}` by `loglog X`.

### A8. Do Lemmas 3.5-3.7 need more than (3.7)? (No.)
Uses of the cost, with the strength actually consumed:
- bounded slopes, simple cost, `r = i`: have `U/x >= c e^{g}`, need `c e^{g0}/g0'`: slack `g0'` (`>= c g0 -> infinity`).
- bounded slopes, mixed cost `k < n`: have `c e^{g + (f_r - f_i)}/(1+g'+Delta')`; since `r < k` strictly, slack `>= e^{f_r - f_k} -> infinity`.
  (The manuscript's display uses only `F >= f_k` and so looks tight; it is not.)
- large slopes: have `log(U/x) >= c g0`, need exactly that with some `c > 0`.
- rectangle: have `e^X`, need `e^X/Lambda_i`: slack `Lambda_i`.
- joins: have `V_i`, need `V_i`: **zero slack**.
- "log-losses are o(U)": used in Lemma 3.6 only to absorb fixed factors; very comfortable.
I found no step that uses a cutoff cost stronger than (3.7), a constant `c` bounded below independently of the request, or uniformity in `H`.

## 2. Target B: source cost of the additive model

Claim (p.86): neighbouring finite-anchor kernels differ by `e^{-c|Q0|}`, neighbouring optimal polynomials by `e^{-c|Q0|}` or `e^{-c|q0|}`;
`|Q0| = A0 |Z_i| = A0 e^{Re f_i}`, so `U_i = e^{Re f_i}`, `U_l = e^{Re f_l}` (6.62).
Derivation. Given the Gevrey bound `|c_j| <= C^{j+1} j!` (6.20), two truncations at orders `rho|w|` and `rho b|w|` (`rho b C < 1`) differ by
`sum C^{j+1} j! |w|^{-j} <= poly(|w|) exp(-|w| rho(1 - log(rho C)))`: linear exponent, polynomial prefactor, for any phase of `w` (the
difference of two polynomials does not see the lateral sector). Kernels anchored at `-B` and `-bB`, `B` a large multiple of `|Q|`, differ
at interior points by `O(e^{-(B + Re w)}) = O(e^{-c|Q|})`. So the cost has exactly the form (3.7); the prefactors are log-losses `O(log|Q0|) = o(U)`.
(6.63) re-derived: its four cases are the four cases of A1 with `n -> j`.
Numerics (`b1_source_cost.py`, mpmath 120 digits; lateral solution from the closed form for (6.11), from a 60th-order Taylor integrator for the nonlinear instance):

| instance | `c_n/(n-1)!` | `-log|nbr diff|/|w|`, rho=1 | rho=0.5 (predicted 0.847) | `-log|actual - optimal|/|w|` |
|---|---|---|---|---|
| (6.11) `V'+V = 1/w^2` | 1 exactly | 0.95-1.07 at |w|=20; 0.977-0.986 at 160 | 0.838-0.874; 0.851-0.857 | 0.983-1.061 at 20; 1.003-1.014 at 160 |
| `v' = -v + 0.9(1+v^2)/w^2` | 0.915859, 0.915864, 0.915864 (n = 50, 200, 600) | 0.95-1.08 at 20; 0.977-0.987 at 160 | 0.842-0.879; 0.851-0.857 | 0.988-1.065 at 20; 1.003-1.025 at 80 |

(arg w = 0.3, pi/2, 2.4.) The same quantity multiplied by `log|w|` grows from 2.9 to 5.1, so a rate `|w|/log|w|` is excluded on this range.
Verdict: **met exactly at the stated strength** (exponent `(1+o(1))|w|` at the optimal order, `rho(1-log rho)|w|` at proportion `rho`),
**with margin** `Lambda_i` (or `g'`) relative to what Lemmas 3.5-3.7 consume. No logarithmic shortfall.
Not covered: model (B); `delta != 0` and lifted powers; uniformity of the Gevrey constant over the parameter boxes (Lemma 6.2, class (c) in pass 2);
(8.7)/(8.9), Lemma 8.6, (8.34) were not examined in this pass.

## 3. Target C: connector model (11.3)

Claimed (p.148): near each boundary event of a retained orbit the flow is a graph over a clock `X` with `V_X != 0`; with `r^2 = Delta = X_+ - X_-`,
`X = X_- + Delta s`, `Y = Y_- + r z`, the equation is `z_s = N^/D^`, `D^ = V_X(X,Y)/V_X(X_-,Y_-)`, `N^ = (Delta/r) V_Y(X,Y)/V_X(X_-,Y_-)`;
as the connector shrinks the coefficient vector tends to (1,0); the transfer is analytic on one fixed coefficient box; coefficients are
unknowns tied polynomially to field and endpoints.
Checked: `D^ - 1` has every term divisible by `Delta` or `r`; `N^` by `Delta/r = r`; `z_+ = (Y_+ - Y_-)/r = O(r)`. The matching equation is the true
flow mismatch for all nearby endpoints, so (11.6) applies.
The concern of pass 4 (a sequence of orbits whose crossing tends to a singular point) does not arise as a limit of representations:
Thm 11.4(2) only needs one representation per orbit, and the size of the connector may depend on the orbit; the uniform count comes from
Thm 11.2 for the one fixed system. Sequences appear only in the absolute-zero proof, and there the degenerate limit is treated explicitly
(p.155): "Connector coefficients have polynomial graph equations after multiplication by V_X(X−,Y−) and r, and r² = ∆ is polynomial. Their
bounded normalized coefficient arguments remain in the larger analytic connector box when either divisor tends to zero." I verified this:
the cleared ties are analytic at `r = 0`, `V_X = 0` (they degenerate to `0 = 0`, giving a non-isolated germ), each sequence point is an
isolated zero of the cleared system because the divisors are nonzero there, and isolated points of an analytic set cannot accumulate at a
point of analyticity. If field coefficients diverge, the connector kernel keeps bounded arguments and only polynomial ties see the large
coordinates. What does *not* reduce to the connector: the neighbouring cells' clocks reaching their boundaries along a sequence is Lemma 10.6
(class (c) in pass 3).

## 4. Table

| # | item | location | class | note |
|---|------|----------|-------|------|
| 1 | Four cases of Lemma 3.5 exhaustive | p.27-28 | a | A1. Conditional on Sec 2. |
| 2 | (3.21)-(3.24) in each case, incl. mixed costs | p.28 | a | A1. Later affine terms need (2.19), not a modulus bound. |
| 3 | "(3.25) ... also holds on the relevant inner contours" | p.28 | a | A2. Algebraic identity plus (2.22) on the full wedge. |
| 4 | Bounded slopes: (3.23)-(3.25) dominate `t + g0 + log(2+F)`; (3.16) | p.28 | a | |
| 5 | (3.26) | p.28 | a | |
| 6 | (3.28) | p.29 | a | |
| 7 | (3.29) "Integrating df_σ/dt = 1 − d" | p.29 | a | A3. Factor in [1, e^{1/e}+o(1)]; numerics 1-1.42. |
| 8 | `F(eta+d) >= c g0`, (3.17) | p.29 | a | A3. Numerics `c ≈ rho`. |
| 9 | (3.17) for `sigma = n` and `sigma < n` | p.28-29 | a | |
| 10 | Envelope (3.30) | p.29 | a | Follows from the cases; not load-bearing in strength. |
| 11 | (3.37) for joins and cutoffs | p.32 | a | A4. |
| 12 | "The selected component, where \|Y\| < W, cannot meet those walls" | p.32 | a | A5. Continuity argument; needs end columns outside the X-range. |
| 13 | Right edge, stopped column, zero-weight edges | p.32 | a | A5. |
| 14 | "Nominal pointwise cutoff variants differ there by errors with the same lower cost" | p.32 | c | A6. Undefined term; follows under one reading from Def 3.1(4) last sentence + (3.37). |
| 15 | No-slack observation | Def 3.1(4) | a (my own) | A7. Sharp to `(loglog X)^2`. |
| 16 | Proofs use no more than (3.7) | Lemmas 3.5-3.7 | a | A8. Joins have zero slack; cutoffs have slack. |
| 17 | Dependence of items 1-13 on Lemma 2.4 / 2.6 | Sec 2 | c | Not re-audited; numerically consistent on flags A, E, D. |
| 18 | (6.62): difference of neighbouring optimal polynomials is `e^{-c\|Q0\|}` | p.86 | a given (6.20) | Derived; two instances, rate 0.98-1.07. |
| 19 | (6.62): neighbouring finite-anchor kernels differ by `e^{-c\|Q0\|}` | p.86 | c | Derived for the linear example only; general case is Lemma 6.2 steps 5-6. |
| 20 | (6.63) four cases | p.86 | a | Same derivations as item 2. |
| 21 | Gevrey bound (6.20) uniformly on parameter boxes | p.72-76 | c | Unchanged from pass 2; holds with C = 1 on both instances. |
| 22 | (8.7)/(8.9), Lemma 8.6, (8.34) | Sec 8 | not examined | Not counted. |
| 23 | Connector model (11.3): limits (1,0), analytic transfer on a fixed box | p.148 | a | |
| 24 | Connector at vanishing divisors in the absolute-zero proof | p.155 | a | Verified as in Section 3 above. |
| 25 | Connector ties with divergent field coefficients | p.156 | c | Reduces to the general packet treatment of polynomial ties (Thm 4.4/5.7), not checked here. |
| 26 | Neighbouring cells' endpoints along a sequence | Lemma 10.6 | c | Not part of (11.3); unchanged from pass 3. |

Counts over 25 classified rows (row 22 not counted): **(a) 19, (b) 0, (c) 6, (d) 0.**
Relative to pass 3: its rows 18, 19, 20, 24 move from (c) to (a) (conditional on Section 2); row 25 moves from (b) to (c).

## 5. Verified myself versus only read

Derived by me: every item marked (a) in rows 1-16, 18, 20, 23, 24. Numerically tested (mpmath): rows 7, 8, 11, 12 on three-level flags;
row 15; rows 18, 21 on two instances. Only read: Lemma 6.2's proof, Section 11.3 beyond the paragraphs quoted, Lemma 10.6.
Limits of the numerics: the flags have `r = i = 1` and one dependent node; they do not exercise `sigma < n`, mixed costs with `k < n`
(needs four levels), or a non-trivial background. Flag D at `u0 = 2` is pre-asymptotic.

## 6. Page images

23 displayed formulas compared with the text on 6 half-page images (pp. 28 (two), 29, 32, 86, 148): Taylor display, (3.21), (3.22), ratio
display, (3.23)-(3.26), the `J, d, eta, q` display, (3.27)-(3.29), `g(u') <= ...`, (3.37)-(3.40), weight-ratio display, (6.63) and its two
displays, the substitution display and (11.3). No discrepancy. Not checked against an image: (6.11), (6.62), (3.12), (3.15)-(3.20), (3.30),
(3.34)-(3.36), and the p.155 paragraph.
