# Section 6.6, (6.62): is the source cost of the additive model really exp(-c|Q0|) with c>0 fixed (no log shortfall)?
# (i)  linear example (6.11): V' + V = 1/w^2, formal c_n = (n-1)!  (V^ = sum_{n>=2} (n-1)! w^-n)
# (ii) nonlinear: v' = -v + kappa(1+v^2)/w^2, kappa = 0.9 (pass-2 instance)
# Measured: (a) |difference of neighbouring optimal polynomials| (orders rho|w| and rho*b|w|),
#           (b) |lateral solution - optimal polynomial|,  each as  -log(.)/|w|  and  -log(.)/(|w|/log|w|).
from mpmath import mp, mpf, mpc, exp, log, pi, e1, fabs, factorial, floor, expj
mp.dps = 120
NMAX = 700
kappa = mpf('0.9')
def coeffs(nonlin):
    c = [mpf(0)]*(NMAX+1)
    for n in range(2, NMAX+1):
        conv = sum(c[k]*c[n-2-k] for k in range(2, n-3)) if nonlin else 0
        if nonlin: c[n] = (n-1)*c[n-1] + kappa*((1 if n == 2 else 0) + conv)
        else:      c[n] = (n-1)*c[n-1] + (1 if n == 2 else 0)
    return c
def trunc(c, w, J): 
    iw = 1/w; s = mpc(0); p = iw
    for n in range(1, J):
        if n >= 2: s += c[n]*p
        p *= iw
    return s
def lateral_linear(w):           # upper lateral solution, Im w > 0
    return -1/w - exp(-w)*e1(-w)
def taylor_step(v0, w0, h, kap, order=60):
    # v' = -v + kap(1+v^2)/w^2 along w = w0 + eps; returns v(w0+h)
    a = [v0]
    inv2 = [(-1)**k*(k+1)/w0**(k+2) for k in range(order+1)]   # 1/w^2 series
    sq = []                                                    # series of 1+v^2
    for n in range(order):
        sq_n = sum(a[k]*a[n-k] for k in range(n+1)) + (1 if n == 0 else 0)
        sq.append(sq_n)
        rhs = -a[n] + kap*sum(sq[k]*inv2[n-k] for k in range(n+1))
        a.append(rhs/(n+1))
    return sum(a[n]*h**n for n in range(order+1))
def lateral_nonlinear(c, w, B=mpf(260)):
    # start at -B with the optimally truncated formal value (error ~ e^-B), go up the arc through Im>0, Re increasing
    v = trunc(c, mpc(-B), int(B)); cur = mpc(-B)
    # path: -B -> i*B (straight) -> w   (Re w increasing along both legs for the targets used)
    for a, b in [(mpc(-B), mpc(0, B)), (mpc(0, B), w)]:
        n = 60
        for k in range(n):
            w0 = a + (b-a)*k/n
            v = taylor_step(v, w0, (b-a)/n, kappa)
    return v
for nonlin in [False, True]:
    c = coeffs(nonlin)
    print("\n=== ", "nonlinear kappa=0.9" if nonlin else "linear example (6.11)", "===")
    print("  Gevrey: (c_n/(n-1)!) at n=50,200,600:", [mp.nstr(c[n]/factorial(n-1), 12) for n in (50, 200, 600)])
    for R in [20, 40, 80, 160]:
        for arg in [mpf('0.3'), pi/2, mpf('2.4')]:
            w = R*expj(arg)
            # (a) neighbouring optimal polynomials: proportional orders rho|w|, bins differing by factor b = 1.25
            outs = []
            for rho in [mpf(1), mpf('0.5')]:
                J1 = int(rho*R); J2 = int(rho*R*mpf('1.25'))
                dif = fabs(trunc(c, w, J2) - trunc(c, w, J1))
                outs.append(-log(dif)/R)
            # (b) actual lateral solution vs best truncation
            if nonlin:
                if R > 80: act = None
                else: act = lateral_nonlinear(c, w)
            else: act = lateral_linear(w)
            if act is not None:
                best = min(fabs(act - trunc(c, w, J)) for J in range(max(2, R-8), R+9))
                sb = f"{mp.nstr(-log(best)/R, 6)}  [x log|w|: {mp.nstr(-log(best)/R*log(R), 5)}]"
            else: sb = "n/a"
            print(f"  |w|={R:4d} arg={mp.nstr(arg,3):>5}: -log|nbr diff|/|w| = {mp.nstr(outs[0],6)} (rho=1), {mp.nstr(outs[1],6)} (rho=.5);"
                  f"  -log|actual-opt|/|w| = {sb}")
