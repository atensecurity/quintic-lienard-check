"""Parametric runs: (vii) slow-fast fold / canard point, (viii) near-homogeneous quadratic (large cycles rescaled)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import math, numpy as np, sympy as sp
from classify import Field, scan, zgrid, X, Z
x, z = X, Z
taus = np.logspace(-7, -0.5, 20)
print('##### (vii) x\' = z - x^2, z\' = eps*(lam - x)')
for eps in (1e-2, 1e-5):
    for lam in (0.0, 0.3 * math.sqrt(eps), math.sqrt(eps), 3 * math.sqrt(eps), 0.1):
        for a in ((0.0,) if lam == 0 else (0.0, lam)):
            f = Field(z - x**2, sp.Float(eps) * (sp.Float(lam) - x), a=a)
            def cf(xx, eps=eps, lam=lam):
                out = [xx**2]
                if xx != 0:
                    r = eps * (lam - xx) / (2 * xx)
                    out += [xx**2 + r, xx**2 - r, xx**2 + 2 * r, xx**2 - 2 * r]
                return out
            scan('eps=%g lam=%g centre a=%g' % (eps, lam, a), f, taus, zgrid(cf, n=30))
print('##### (viii) x\' = x^2 - z^2 - mu z, z\' = 2xz + mu x  (mu = 1/R)')
for mu in (1e-1, 1e-3, 1e-5):
    f = Field(x**2 - z**2 - sp.Float(mu) * z, 2 * x * z + sp.Float(mu) * x)
    def cf(xx, mu=mu):
        return [0.0, xx, -xx, -mu, mu, -mu / 2]
    scan('mu=%g' % mu, f, taus, zgrid(cf, n=30))
