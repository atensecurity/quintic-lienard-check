# Sec 8.2-8.4 (small slope c=W/L->0, C=L/W->infinity), model (8.2) with one fast left layer and one slow right layer:
#   z' = X f(Y),  X = e^{-theta},  Y = d e^{-c(L-theta)},  f(y)=y/(1-y)=sum_{m>=1} y^m   (rates: alpha=1,beta=0 and alpha=0,beta=1)
# Residue formula (8.11)/(8.17)-(8.18):  F = z_out - z_in = S0 + e^{-L} S1,
#   S0 = sum_m d^m e^{-mW}/(1-m/C)  (main charge A=0, B=m),   S1 = -sum_m d^m/(1-m/C)  (A=1, B=0; poles on the lattice C=m).
from mpmath import mp, mpf, mpc, exp, quad, nsum, inf, log, factorial, linspace, fabs, pi
mp.dps = 40
d = mpf('0.5')
def Fexact(L, W, M=400):
    C = L/W; tot = mpc(0)
    for m in range(1, M):
        den = 1 - m/C
        tot += d**m*(L*exp(-L) if den == 0 else (exp(-m*W)-exp(-L))/den)
    return tot
def Fquad(L, W):
    c = W/L
    g = lambda t: L*exp(-t*L)*(d*exp(-c*L*(1-t)))/(1-d*exp(-c*L*(1-t)))
    return quad(g, linspace(0, 1, 9))
print("(a) residue formula vs direct integral, complex (L,W):")
for L, W in [(mpc(3, 20), mpc(1, 2)), (mpf(30), mpf(4)), (mpc(2, 40), mpc('0.7', 3))]:
    print("   ", L, W, abs(Fexact(L, W)-Fquad(L, W)))
def S1(C, M=600): return -sum(d**m/(1-m/C) for m in range(1, M))
sq = lambda qq: nsum(lambda m: m**qq*d**m, [1, inf])
print("(b) Gevrey-1 coefficients of S1 in h=1/C: (s_q/q!)^(1/q), q=5,20,40:", [float((sq(k)/factorial(k))**(mpf(1)/k)) for k in (5, 20, 40)], " 1/|log d| =", float(1/abs(log(d))))
coef = [sq(k) for k in range(0, 140)]
def opt(C):
    h = 1/C; terms = [-coef[k]*h**k for k in range(140)]
    J = min(range(1, 139), key=lambda k: abs(terms[k])); return J, abs(S1(C)-sum(terms[:J]))
print("    optimal truncation error of S1; manuscript (Lemma 8.7): O(e^{-a|C|}) at the transverse k fringe")
for R in (20, 40, 80):
    for name, C in [("C=i|C|", mpc(0, R)), ("arg C=0.3", R*exp(mpc(0, '0.3'))), ("arg C=0.02", R*exp(mpc(0, '0.02'))),
                    ("real, half-integer (safe column)", mpf(R)+mpf('0.5')), ("real, 1e-6 from pole", mpf(R)+mpf('1e-6'))]:
        J, er = opt(C); print(f"    |C|={R:3d} {name:34s} J_opt={J:3d} err={float(er):.2e}  -log(err)/|C|={float(-log(er)/R):.3f}   d^|C|={float(d**R):.1e}")
print("(c) Lemma 8.6 lower bound |1-m/C| >= |Im C|/|C| : min over m of ratio at C=40e^{0.05i}:",
      float(min(abs(1-m/(40*exp(mpc(0, '0.05'))))/(abs((40*exp(mpc(0, '0.05'))).imag)/40) for m in range(1, 200))))
print("(d) real-axis consistency through a resonance: G = F(L,W;d) - F(L+C w0, W+w0; d e^{w0}) = -e^{-L} sum d^m (1-e^{(m-C)w0})/(1-m/C)")
print("    Theorem 3.2 (3.8) predicts e^{L} G -> -d/(1-d) =", float(-d/(1-d)), "on the real locus, including at lattice values of C")
w0 = mpf('0.3')
for C in (mpf(10), mpf('10.5'), mpf(20), mpf('20.000001'), mpf(40)):
    tot = mpf(0)
    for m in range(1, 600):
        den = 1-m/C
        tot += d**m*(C*w0 if den == 0 else (1-exp((m-C)*w0))/den)
    print("    C =", float(C), " e^L G =", float(-tot))
