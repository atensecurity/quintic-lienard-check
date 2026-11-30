"""Targeted scan of the fold box (Lambda=4 tau^3/(eps lam) ~ 4, z1 ~ 2) and of the node/focus box (lam^2 ~ eps)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, sympy as sp
from collections import Counter
from classify import Field, classify, X, Z
x, z = X, Z
print('fold box: x\'=z-x^2, z\'=eps(lam-x), centre a=0, 0<x<<lam')
for eps, lam in ((1e-5, 0.1), (1e-8, 0.1), (1e-9, 0.01)):
    f = Field(z - x**2, sp.Float(eps) * (sp.Float(lam) - x), a=0.0)
    t0 = (eps * lam) ** (1 / 3)
    cnt = Counter(); ex = {}
    for Lam in np.linspace(3.0, 5.0, 41):
        tau = (Lam / 4) ** (1 / 3) * t0
        rho = eps * (lam - tau) / (2 * tau)
        for z1 in np.linspace(1.5, 2.6, 45):
            r = classify(f, tau, tau**2 + z1 * rho)
            cnt[r[0]] += 1; ex.setdefault(r[0], (Lam, z1, r))
    print('  eps=%g lam=%g tau0/lam=%.3g :' % (eps, lam, t0 / lam), dict(cnt))
    for k, v in ex.items():
        if k.startswith('i>=2') or k.startswith('FAIL'):
            print('     e.g. Lambda=%.3f z1=%.3f %s' % v)
print('node/focus box: centre a=lam, |x-lam|<<lam, Lambda\'=4 lam^2/eps ~ 4')
for eps in (1e-4, 1e-8):
    for Lp in (3.6, 3.96, 4.0, 4.04, 4.4):
        lam = (Lp * eps / 4) ** 0.5
        f = Field(z - x**2, sp.Float(eps) * (sp.Float(lam) - x), a=lam)
        cnt = Counter(); ex = {}
        for tau in lam * np.logspace(-6, -2, 9):
            for sg in (1, -1):
                xx = lam + sg * tau
                rho = eps * tau / (2 * abs(xx))
                for z1 in np.linspace(1.5, 2.6, 45):
                    for s2 in (1, -1):
                        r = classify(f, xx, xx**2 + s2 * z1 * rho)
                        cnt[r[0]] += 1; ex.setdefault(r[0], (tau / lam, z1, r))
        print('  eps=%g Lambda\'=%.2f :' % (eps, Lp), dict(cnt))
        for k, v in ex.items():
            if k.startswith('i>=2') or k.startswith('FAIL'):
                print('     e.g. tau/lam=%.2g z1=%.3f %s' % v)
