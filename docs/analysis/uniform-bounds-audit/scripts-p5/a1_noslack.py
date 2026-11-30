# No-slack observation, flag A: Z1 = exp(Z2) (f1 = Z2 dependent, sigma(1)=2), Z2 free, f2 = e^s.
# Candidates G_L = exp(-Z1/L(f1)) = exp(-e^{Z2}/L(Z2)), L = id, log, loglog.  Z2 = X + iY.
# Cut G_L off for Y in [pi/2, pi/2 + w_L], w_L = half the width on which Re(e^{Z2}/L) stays > 0.
# Reports: (i) sup log|G| on band 1 and on the cut window (boundedness), (ii) precision of the cutoff source
#   -log|G| on the window, against the hypothesis cost e^X (3.7), the proof's need e^X/Lambda_1 (3.37), V_1.
from mpmath import mp, mpf, mpc, exp, log, pi, re, im
mp.dps = 40
Ls = {'id': (lambda z: z, lambda X: 1/X),
      'log': (lambda z: log(z), lambda X: 1/(X*log(X))),
      'loglog': (lambda z: log(log(z)), lambda X: 1/(X*log(X)*log(log(X))))}
def phi(L, X, Y):  # Re(e^{iY}/L(X+iY)) : log|G| = -e^X * phi
    return re(exp(mpc(0, Y))/L(mpc(X, Y)))
for name, (L, wfun) in Ls.items():
    print("== L =", name)
    for X in [mpf(50), mpf(200), mpf(1000), mpf(10)**4]:
        w = (pi/4)*wfun(X)   # predicted positivity margin is (pi/2) L'/L; take half of it
        # band 1 and window: min of phi over Y in [0, pi/2+w]  (phi>=0 means |G|<=1)
        ys = [ (pi/2+w)*k/400 for k in range(401)]
        mn = min(phi(L, X, y) for y in ys)
        # on the window [pi/2, pi/2+w]: precision  -log|G| = e^X * phi ; report phi_min and ratios
        pw = min(phi(L, X, pi/2 + w*k/50) for k in range(51))
        Lam1 = X*log(X)          # Lambda_1 = Z2 * Lambda_2 = X log X on the real ray
        print(f"  X={mp.nstr(X,5)}: min phi on band1+window = {mp.nstr(mn,4)} (>0: bounded);"
              f" window precision / e^X = {mp.nstr(pw,4)};  x X^2 = {mp.nstr(pw*X**2,4)};"
              f"  precision/(e^X/Lambda_1) = {mp.nstr(pw*Lam1,4)}   [needs >= c>0 for (3.37)]")
print("Reading: for L=id precision ~ (pi/4) e^X/X^2: hypothesis cost e^X missed by X^2, proof's need e^X/(X log X) missed by X/log X.")
print("         for L=loglog precision ~ e^X/(X log X (loglog X)^2): proof's need missed only by (loglog X)^2.")
