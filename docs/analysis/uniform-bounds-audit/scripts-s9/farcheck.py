"""In the far domain, check |F-1| where D0u = (leading monomial) * F, as claimed in (9.6)-(9.7), for several H."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, sympy as sp, classify as C
from classify import Field, X, Z
x, z = X, Z
flds = {'saddle': Field(x + z**2, -z + x**2), 'cusp': Field(z + 0*x, x**2 + x*z), 'homog': Field(x**2 - z**2, 2*x*z),
        'canard eps=1e-4 lam=1e-2': Field(z - x**2, 1e-4 * (1e-2 - x)), 'common factor': Field((z - x**2)*z, -(z - x**2)*x)}
rng = np.random.default_rng(1)
for H in (8.0, 32.0, 128.0):
    for name, f in flds.items():
        worst = 0.0; nfar = 0
        for _ in range(6000):
            xx = float(rng.choice([-1, 1]) * 10 ** rng.uniform(-6, -0.3)); zz = float(rng.choice([-1, 1]) * 10 ** rng.uniform(-9, 0))
            st = f.setup(xx, zz)
            if st is None: continue
            u = st['u']
            if any(r / H <= u <= r * H for r in st['radii'].values()): continue
            n = st['n']; terms = [(abs(n[l]) * u ** l, l) for l in st['nz']]
            if not terms: continue
            l0 = max(terms)[1]
            lead = n[l0] * u ** l0
            for r in st['roots']:
                w = st['sig'] * (r - st['c'])
                lead = lead / (u if abs(w) < u else -w)
            lead = lead / np.poly1d(np.trim_zeros(f.polys(xx)[0], 'f'))[len(st['roots'])]  # leading coeff of P in z
            lead = lead / (st['sig'] ** len(st['roots']))
            exact = st['N'](u) / st['Den'](u)
            worst = max(worst, abs(exact / lead - 1)); nfar += 1
        print('H=%5g %-26s far points %5d   max|F-1| = %.3g' % (H, name, nfar, worst))
