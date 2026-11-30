"""Hand-built field where case 3 (retention) of Section 9.3 occurs: x'=x^3, z'=(z-1)^2+x^4 (+ eta x^5)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, sympy as sp
from classify import Field, scan, X, Z, classify
x, z = X, Z
taus = np.logspace(-3, -0.7, 12)
for eta in (0.0, 1.0):
    f = Field(x**3 + 0*z, (z - 1)**2 + x**4 + eta * x**5)
    def zs(xx):
        out = list(np.linspace(0.2, 1.8, 17))
        for k in (0.0, 0.5, 0.9, 1.0, 1.1, 2.0, 5.0, 30.0, -1.0, -30.0):
            out.append(1 + k * xx**2)
        return out
    cnt, ex = scan('x\'=x^3, z\'=(z-1)^2+x^4+%g x^5' % eta, f, taus, zs)
    for k, v in ex.items():
        if k.startswith('i>=2'):
            for (xx, zz, r) in v[:6]:
                print('      x=%.3g  (z-1)/x^2=%.3g  %s' % (xx, (zz - 1) / xx**2, r))
