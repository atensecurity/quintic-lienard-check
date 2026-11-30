# Candidate counterexamples to Theorem 3.2: which hypothesis excludes each.
from mpmath import mp, mpf, mpc, exp, log, cos, sin, pi, re, im, fabs, floor
mp.dps = 30
K = 2
print("C1: G=exp(-Z (log Z)^c), flag {Z} (m=1). On the level-1 side cos(arg Z) ~ K(pi/2)/(log R)^{K+1}.")
for c in ['0.1','1']:
    for lR in [20, 100, 1000]:
        lR = mpf(lR); th = pi/2 - K*(pi/2)/lR**(K+1)
        lz = mpc(lR, th)                      # log Z
        logG_over_R = -re(exp(mpc(0,th))*lz**mpf(c))   # log|G| / R
        ReZ_over_R = cos(th)
        print(f"  c={c} logR={lR}: log|G|/R = {mp.nstr(logG_over_R,5)}, ReZ/R = {mp.nstr(ReZ_over_R,5)}, ratio log|G|/ReZ = {mp.nstr(logG_over_R/ReZ_over_R,5)}  (needs <= C)")
print("   => violates growth (3.6) at the side: ratio grows like (log R)^{K+c}.")
print("   same G on the wider-deficit domain cos(arg Z) = e/log R, e=0.5 (NOT the manuscript's domain):")
for c in ['0.1']:
    for lR in [20, 100, 1000]:
        lR = mpf(lR); th = pi/2 - mpf('0.5')/lR
        lz = mpc(lR, th)
        print(f"  c={c} logR={lR}: log|G|/R = {mp.nstr(-re(exp(mpc(0,th))*lz**mpf(c)),5)} (negative => bounded: uniqueness fails there)")
print("C2: G=exp(-exp(Z^a)), a=1/2, flag {Z}. log|G| = -exp(Re Z^a) cos(Im Z^a).")
a = mpf('0.5')
for R in [1e2, 1e4, 1e6]:
    R = mpf(R)
    # smallest angle where Im Z^a = pi
    th = pi/(a*R**a) if pi/(R**a) < 1 else None
    Za = R**a*exp(mpc(0,a*th))
    print(f"  R={mp.nstr(R,3)}: at arg Z={mp.nstr(th,4)} (inside band 1), log|G| = {mp.nstr(-exp(re(Za))*cos(im(Za)),5)} vs Re Z = {mp.nstr(R*cos(th),5)}")
print("   => violates (3.6) in band 1 arbitrarily close to the real ray.")
print("C3: flag A (Z1=e^{Z2}); G=exp(-sqrt(Z1))=exp(-e^{Z2/2}); only child a=0, S^2_0 = G continued.")
for X in [10, 20, 40]:
    X = mpf(X)
    for Y in [pi/2, pi*mpf('0.9'), pi*mpf('1.5')]:
        lg = -exp(X/2)*cos(Y/2)
        print(f"  Z2={mp.nstr(X,3)}+{mp.nstr(Y,4)}i: log|G|={mp.nstr(lg,5)};  level-1 flatness needs <= -M e^X/(X log X)={mp.nstr(-exp(X)/(X*log(X)),5)}*M*eps; band-2 growth allows <= C*{mp.nstr(X,3)}; cutoff needs <= -c e^X = {mp.nstr(-exp(X),5)}*c")
print("   => not flat at level 1 (so must be carried by S^2_0); S^2_0 violates (3.6) for Im Z2 > pi; cutting it off violates (3.7).")
print("C4: flag A; G=exp(-Z1/log Z1)=exp(-e^{Z2}/Z2). Marginal case.")
for X in [20, 40, 80]:
    X = mpf(X)
    for dY in [mpf(0), mpf('0.5')/X, mpf(1)/X]:
        Y = pi/2 + dY
        lg = -re(exp(mpc(X,Y))/mpc(X,Y))
        print(f"  X={mp.nstr(X,3)}, Y=pi/2+{mp.nstr(dY,3)}: log|G|/e^X = {mp.nstr(lg/exp(X),5)};  -1/X^2 = {mp.nstr(-1/X**2,5)}; proof needs cost >= c/(X log X) = {mp.nstr(1/(X*log(X)),5)}c ; (3.7) needs cost ~ 1")
print("   => cut-off between Y=pi/2 and pi/2+1/X costs only e^X/X^2: excluded by (3.7) (needs ~e^X) and by the proof's (3.37) (needs e^X/Lambda_1), by a factor X/log X.")
print()
print("Lemma 2.9 check: sweep x(u)=exp(e^u), lattice Z, bad set dist<2*delta; proportion of u in [u0,u0+len].")
from mpmath import quad
def badprop(u0, ln, delta):
    x0 = exp(exp(mpf(u0))); x1 = exp(exp(mpf(u0)+ln))
    tot = mpf(0)
    n = int(floor(x0))
    while n <= x1 + 1:
        lo = max(x0, n-2*delta); hi = min(x1, n+2*delta)
        if hi > lo: tot += log(log(hi)) - log(log(lo))
        n += 1
    return tot/ln
for u0 in [1.0, 1.5, 2.0]:
    for d in ['0.05','0.01']:
        print(f"  u0={u0}, len=0.1, delta={d}: bad proportion = {mp.nstr(badprop(u0,mpf('0.1'),mpf(d)),6)} (predicted ~4*delta = {4*float(d)})")
