# Lemma 3.5 (cutoff sources) and Lemma 3.7 (rectangle step) on explicit three-level flags.
# Flags (all: f3 = e^s free; f1 = Z3 = exp(f3) dependent, sigma(1) = 3; f2 = f3 + g free, capped gap (2.6)):
#   g = x y/(x+y), x = x0 e^{s-u0}, y = eta Z3.
# Level n = 2 (i = 1 = r): cutoff source in band 2 with label r = 1: U = exp(Re f1) (simple) or U*cos(Im f_k), k = 2, 3.
# x = Re L2,  L2 = Z2 - A Z3 - Z2/f2^K.
from mpmath import mp, mpf, mpc, exp, log, cos, sin, pi, re, im, asin, sqrt, fabs
mp.dps = 40
K, A = 2, 10
def make(u0, x0, eta):
    def f(s):
        f3 = exp(s); Z3 = exp(f3)
        x = x0*exp(s-u0); y = eta*Z3
        g = x*y/(x+y)
        return Z3, f3+g, f3          # f1, f2, f3
    return f
def lam(f, u, h=mpf(10)**-15):
    a = f(mpf(u)+h); b = f(mpf(u)-h)
    return [re(a[i]-b[i])/(2*h) for i in range(3)]
def logx(f, s):
    """log of x = Re L2 at s (None if x<=0), computed relative to e^{Re f2}."""
    f1, f2, f3 = f(s)
    a, th = re(f2), im(f2)
    rel = cos(th) - re(exp(mpc(0, th))/f2**K) - A*exp(re(f3)-a)*cos(im(f3))
    return (a + log(rel)) if rel > 0 else None, cos(th)
def v_of_theta(f, u, theta):
    """v>0 with Im f2(u+iv) = theta (bisection; Im f2 increasing in v)."""
    L2 = lam(f, u)[1]; lo, hi = mpf(0), 2*theta/L2 + mpf(10)**-30
    for _ in range(70):
        mid = (lo+hi)/2
        if im(f(mpc(u, mid))[1]) < theta: lo = mid
        else: hi = mid
    return (lo+hi)/2
def run(name, u0, x0, eta, ua, rho=mpf('0.1'), dts=None):
    f = make(mpf(u0), mpf(x0), mpf(eta)); ua = mpf(ua)
    F1, F2, F3 = [re(z) for z in f(ua)]
    L1, L2, L3 = lam(f, ua)
    g0 = F1 - F2; r0 = (L1-L2)/L2; d = 1 - L3/L2
    print(f"\n== {name}: u0={u0} x0={mp.nstr(mpf(x0),4)} eta={mp.nstr(mpf(eta),4)} target u_a={ua}")
    print(f"   F=f1={mp.nstr(F1,6)}  t=f2={mp.nstr(F2,6)}  f3={mp.nstr(F3,6)}  F/t^1.5={mp.nstr(F1/F2**1.5,4)}  F/t^3={mp.nstr(F1/F2**3,4)}")
    print(f"   Lam1={mp.nstr(L1,5)} Lam2={mp.nstr(L2,5)} Lam3={mp.nstr(L3,5)}  r0=g'/Lam2={mp.nstr(r0,4)}  d=1-Lam3/Lam2={mp.nstr(d,4)}  J'=Lam2-Lam3={mp.nstr(L2-L3,4)}")
    lxa, _ = logx(f, ua)                       # central target
    print(f"   central target: log x_a - f2(u_a) = {mp.nstr(lxa-F2,4)}   [(3.15): x_a ~ e^t0]")
    # scan sources: real positions by t-t0 in a window, angle theta = Im f2 in (0, pi/2)
    worst = None; w327 = None; w329 = None; nsrc = 0
    if dts is None: dts = [mpf(k)/2 for k in range(-6, 12)] + [mpf(k) for k in range(6, 44, 2)]
    thetas = [pi/2*(1-mpf(10)**(-mpf(j)/2)) for j in range(1, 36)] + [pi/2*mpf(k)/8 for k in range(0, 8)]
    for dt in dts:
        u = ua + dt/L2                        # t changes by ~dt
        Fu = [re(z) for z in f(u)]; Lu = lam(f, u); du_ = 1 - Lu[2]/Lu[1]
        for th in thetas:
            v = v_of_theta(f, u, th); s = mpc(u, v)
            lx, eta_n = logx(f, s)
            if lx is None or lx < lxa + log(rho): continue
            nsrc += 1
            f1, f2, f3 = f(s)
            ref1 = re(f1)                      # log U (simple cost)
            c3 = cos(im(f3)); c2 = cos(im(f2))
            logU_mixed = ref1 + log(min(c2, c3))
            R = (logU_mixed - lx)/g0           # (3.17): log(U/x) >= c g0  (worst of simple/mixed)
            if worst is None or R < worst[0]: worst = (R, dt, th, eta_n)
            # (3.27): Re f1 >= c F (eta + d)
            r327 = ref1/(Fu[0]*(eta_n + du_))
            if w327 is None or r327 < w327[0]: w327 = (r327, dt, th)
            # (3.29): Z3(u') / (q Z3(u)),  u' : t decreased by L = log(1/q)
            q = min(mpf(1), eta_n + du_); Lq = log(1/q)
            up = u - Lq/Lu[1]
            r329 = exp(re(f(up)[2]) - Fu[2])/q
            if w329 is None: w329 = [r329, r329]
            w329 = [min(w329[0], r329), max(w329[1], r329)]
    print(f"   sources with x >= rho x_a scanned: {nsrc}")
    print(f"   (3.17) min log(U/x)/g0 = {mp.nstr(worst[0],5)} at t-t0={mp.nstr(worst[1],3)}, Im f2={mp.nstr(worst[2],8)}, eta={mp.nstr(worst[3],3)}")
    print(f"   (3.27) min Re f1/(F(eta+d)) = {mp.nstr(w327[0],5)} at t-t0={mp.nstr(w327[1],3)}, Im f2={mp.nstr(w327[2],8)}")
    print(f"   (3.29) Z3(u')/(q Z3(u)) in [{mp.nstr(w329[0],5)}, {mp.nstr(w329[1],5)}]")
    # Lemma 3.7 rectangle, level i = 1: X+iY = f1.  walls |v| = 2W/Lam1(u)
    W = mpf(8)
    for uu in [ua, ua + log(mpf(2))/L1*F1]:   # second column: f1 roughly doubled
        l = lam(f, uu); vw = 2*W/l[0]; s = mpc(uu, vw); ff = f(s); fr = f(uu)
        # Y on the wall, X shift, phases of f2,f3, and (3.37): U*Lam1/e^X for simple and mixed costs
        Xs = re(ff[0]); 
        logratio_simple = re(ff[0]) - Xs + log(l[0])
        print(f"   tube wall at u={mp.nstr(uu,8)}: Y/(2W)={mp.nstr(im(ff[0])/(2*W),8)}  X-f1(u)={mp.nstr(re(ff[0])-re(fr[0]),4)}"
              f"  Im f2={mp.nstr(im(ff[1]),4)} Im f3={mp.nstr(im(ff[2]),4)}  Lam1/Lam2={mp.nstr(l[0]/l[1],4)}"
              f"  log[U Lam1/e^X] simple={mp.nstr(logratio_simple,4)} mixed={mp.nstr(logratio_simple+log(cos(im(ff[1]))),4)}")
# E: small d (near-equal speeds of f2 and f3), F > t^3 : tests (3.27)-(3.29), (3.17)
run("Flag E (small d)", 10, 22, '1e-3', 10)
run("Flag E (smaller d)", 14, 60, '1e-3', 14)
run("Flag E (d~1/2)", 3, 20, '1e-3', 3)
# D: F <= t^{3/2} near the anchor (small-F case), x0 = Z3(u0)^0.8, eta = Z3(u0)^-0.1
import math
for u0 in [2.0, 2.6]:
    Z = math.exp(math.exp(u0))
    run("Flag D (small F)", u0, Z**0.8, Z**-0.1, u0, dts=[mpf(k)/2 for k in range(-6, 12)] + [mpf(k) for k in range(6, 44, 2)])
