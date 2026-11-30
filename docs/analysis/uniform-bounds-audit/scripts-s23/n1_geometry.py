# Numerical checks of Section 2 geometry on two explicit flags.
# Flag A: Z1 = exp(Z2) dependent (f1 = Z2), Z2 free, f2 = e^s.
# Flag B: Z1, Z2 free, f2 = e^s, f1 = kappa e^s (uncapped gap (2.5)).
from mpmath import mp, mpf, mpc, exp, log, cos, sin, pi, findroot, re, im, fabs
mp.dps = 40
def flagA(s):
    f2 = exp(s); f1 = exp(f2); return f1, f2
def flagB(kappa):
    return lambda s: (kappa*exp(s), exp(s))
def Lam(flag, u, h=mpf(10)**-12):
    a = flag(mpf(u)+h); b = flag(mpf(u)-h)
    return [(re(a[i])-re(b[i]))/(2*h) for i in range(2)]
def report(name, flag, u, eps=mpf('0.05'), K=2, A=10):
    u = mpf(u); f = flag(u); L1, L2 = Lam(flag, u)
    print(f"== {name}, u={u}: f1={mp.nstr(f[0],6)} f2={mp.nstr(f[1],6)} Lam1={mp.nstr(L1,6)} Lam2={mp.nstr(L2,6)}")
    # (2.11): Im f_j(u+iv) ~ v Lam_j at v = pi/(2 Lam1)
    v0 = pi/(2*L1)
    F = flag(mpc(u, v0))
    print("  (2.11) Im f1/(v Lam1) =", mp.nstr(im(F[0])/(v0*L1),8), " Im f2/(v Lam2) =", mp.nstr(im(F[1])/(v0*L2),8),
          " Re f1 - f1(u) =", mp.nstr(re(F[0])-f[0],5))
    print("  (2.11) third line Im(f1-f2)/(v(Lam1-Lam2)) =", mp.nstr(im(F[0]-F[1])/(v0*(L1-L2)),8))
    # 1-good contour: cos(Im f1) = eps/Lam1
    def bis(fun, lo, hi):
        flo = fun(lo)
        for _ in range(200):
            mid = (lo+hi)/2; fm = fun(mid)
            if (fm > 0) == (flo > 0): lo, flo = mid, fm
            else: hi = mid
        return (lo+hi)/2
    from mpmath import asin
    vvert = bis(lambda v: im(flag(mpc(u,v))[0]) - pi/2, v0*mpf('0.5'), v0*mpf('1.5'))
    vg = bis(lambda v: im(flag(mpc(u,v))[0]) - (pi/2 - asin(eps/L1)), v0*mpf('0.5'), vvert)
    Fg = flag(mpc(u, vg))
    ReZ1 = exp(re(Fg[0]))*cos(im(Fg[0])); ReZ2 = exp(re(Fg[1]))*cos(im(Fg[1]))
    V1 = exp(f[0])/L1; Gp = L1-L2
    print("  good contour v*Lam1/(pi/2) =", mp.nstr(vg*L1/(pi/2),10))
    print("  (2.16) log ReZ1 - log(eps V1) =", mp.nstr(log(ReZ1)-log(eps)-f[0]+log(L1),6),
          "; ReZ2 / [e^f2 (eps+G')/Lam1] =", mp.nstr(ReZ2/(exp(f[1])*(eps+Gp)/L1),6))
    # level-1 side: Re L1 = 0, L1 = Z1 - A Z2 - Z1/f1^K ; work with e^{-Re f1} scaling
    def ReL_scaled(v):
        F = flag(mpc(u,v)); a = re(F[0]); th = im(F[0])
        t1 = cos(th) - re(exp(mpc(0,th))/F[0]**K)
        t2 = A*exp(re(F[1])-a)*cos(im(F[1]))
        return t1 - t2
    vs = bis(ReL_scaled, vg, vvert)
    Fs = flag(mpc(u,vs)); eta = cos(im(Fs[0]))
    pred = K*(pi/2)/f[0]**(K+1) + A*exp(f[1]-f[0])*cos(im(Fs[1]))
    print("  side: cos(Im f1) =", mp.nstr(eta,6), " predicted K(pi/2)/f1^{K+1}+A e^{f2-f1}cos2 =", mp.nstr(pred,6),
          " ratio", mp.nstr(eta/pred,6), "; Lam1*eta =", mp.nstr(L1*eta,4))
    print("  side lies between good contour and vertical:", bool(vg < vs < vvert), ' ReL at good contour>0:', bool(ReL_scaled(vg)>0), ' at vertical<0:', bool(ReL_scaled(vvert)<0), " cos(Im f2) at side =", mp.nstr(cos(im(Fs[1])),6),
          " (2.21) pred (Lam1-Lam2)/Lam1*pi/2-ish =", mp.nstr(sin(pi/2*(L1-L2)/L1),6))
for u in ['1.2','1.6','2.0']:
    report("Flag A (Z1=e^{Z2})", flagA, u)
for kappa in ['1.3','3']:
    for u in ['2.0','3.0']:
        report(f"Flag B kappa={kappa}", flagB(mpf(kappa)), u)
