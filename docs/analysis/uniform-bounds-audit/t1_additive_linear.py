# Sec 6.1 example (6.11) and Lemma 6.2 (6.21) for V'+V = chi*q/w^2 (model A, delta=0, g=X=chi q/w)
from mpmath import mp, mpf, mpc, e1, exp, pi, factorial, quad, fabs, log, cos, sin, linspace
mp.dps = 50
cq = mpf(1)  # chi*q normalised to 1
def Vp(w):   # upper lateral solution: zero data at -infinity, continued through upper half plane
    w = mpc(w)
    if w.imag >= 0:
        ww = -w
        if ww.imag == 0 and ww.real < 0: ww = mpc(ww.real, -mpf(10)**(-45))
        return -1/w - exp(-w)*e1(ww)
    # below the real axis: continue across positive ray: E1(-w) on next sheet = E1(-w) principal + 2 pi i ... 
    return -1/w - exp(-w)*(e1(-w) + 2j*pi) if w.real > 0 else None
def Vm(w): return Vp(mpc(w).conjugate()).conjugate()
# (i) direct quadrature check of Vp at a first-quadrant point: integral from -B along upper path
def Vquad(w, B=mpf(200)):
    path = [-B, mpc(-B/2, B/4), mpc(0, abs(w)), w]
    return quad(lambda s: exp(-(w-s))/s**2, path)
for w in [mpc(5,7), mpc(-3,6), mpc(12,0.5)]:
    print("quad check", w, abs(Vquad(w)-Vp(w)))
# (ii) lateral difference on real ray
for x in [3, 10, 20]:
    d = Vp(x)-Vm(x); print("lateral diff / e^-x at", x, d/exp(-mpf(x)))
# (iii) transfer invariance (6.11)
q, Q, vin = mpf(3), mpf(25), mpf('0.1'); P = exp(-(Q-q))
t_up = Vp(Q)+P*(vin-Vp(q)); t_lo = Vm(Q)+P*(vin-Vm(q))
t_ode = P*vin + quad(lambda s: exp(-(Q-s))/s**2, linspace(q, Q, 12))
print("transfer up/lo/direct diffs", abs(t_up-t_lo), abs(t_up-t_ode))
# (iv) Gevrey remainder (6.21): |V - sum_{j<J} c_j w^-j| <= C^{J+1} J! |w|^-J, J<=c|w|; optimal ~ e^{-c|w|}
def partial(w, J):  # terms (j+1)! w^{-j-2}, as series in w^-n: coefficient of w^-n is (n-1)! for n>=2
    return sum(factorial(n-1)*w**(-n) for n in range(2, J))
print("arg, |w|, best J, opt err, -log(err)/|w|, max_J<=|w|/2 of (err/(J!|w|^-J))^(1/(J+1))")
for th in [-0.1, 0, 0.8, pi/2, 2.4, pi, pi+0.1]:
    for R in [20, 40, 80]:
        w = R*mpc(cos(th), sin(th))
        if th < 0: w = mpc(w.real, w.imag)
        V = Vp(w) if th <= pi else None
        if V is None:
            # continue upper solution past negative ray: -w crosses its positive axis, no cut: principal E1 fine
            V = -1/w - exp(-w)*e1(-w)
        errs = [(J, abs(V-partial(w, J))) for J in range(2, int(1.5*R))]
        Jb, eb = min(errs, key=lambda t: t[1])
        Cmax = max((er/(factorial(J)*mpf(R)**(-J)))**(mpf(1)/(J+1)) for J, er in errs if J <= R//2)
        print(f"{float(th):6.2f} {R:4d} {Jb:4d} {float(eb):.3e} {float(-log(eb)/R):.3f} {float(Cmax):.3f}")
# (v) sanity that the test can fail: outside the lateral domain (arg w = -2.0) the upper solution is not asymptotic
w = 40*mpc(cos(-2.0), sin(-2.0)); V = -1/w - exp(-w)*(e1(-w)+2j*pi)
print("outside domain arg=-2.0: |V - partial(10)| =", float(abs(V-partial(w,10))), "(huge expected)")
