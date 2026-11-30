"""Pointwise emulation of the Section 9.2-9.3 subdivision rules (my reading) for fixed fields.

For a field (P,Q), clock x, state z, Euler centre a:  D = (x-a) d/dx, tau=|x-a|.
At each sample point (x,z):
  1. poles p_j = roots of P(x,.) in z; c = real part of the pole horizontally nearest to z (c=0 if none);
     u = |z-c|, sigma = sign(z-c).   D0 u = sigma*Q/P(x,c+sigma u) - sigma*c'(x)      [(9.2)-(9.3)]
  2. numerator N(u) = sigma*Q - sigma*c'*P (polynomial in u), denominator P(x,c+sigma u).
     radius list (9.4): |p_j-c| (nonzero) and |n_l/n_r|^(1/(r-l)).
  3. far  <=> for every radius rho: u > H rho or u < rho/H  -> monomial annulus (9.6); report (m, leading terms)
     else comparable: pick nearest radius rho, z1=u/rho, gamma = dlog rho/dlog tau,
          F(w) = (x-a)/rho * N(rho w)/Den(rho w) - gamma w                            [p.121]
     jets of F at z1 by Cauchy integrals, L = sup|F| on the disk of radius 2*d1; index i = least with |d^iF| >= eps_i L.
  4. i>=2: centre c2 = real root of d^{i-1}F near z1, A_l as in (9.10) incl. A0 = F(c2) - D c2, S as in (9.11);
     S>=delta -> nozero box (terminal, depth 1). S<delta: gamma' = dlog S/dlog tau, Ls = A_i S^(i-1) and case 1/2/3.
Preparation is replaced by the exact radii (K=1); this is legitimate pointwise for a fixed field, it does not
test the uniform cell count (that comes from the preparation theorem, not from this script).
"""
import sys, math, cmath
import numpy as np
import sympy as sp

X, Z = sp.symbols('x z')
H = 8.0
D1 = 1.0 / (8 * H) * 0.9
import os
EPS = {0: 2e-4, 1: 2e-3, 2: 2e-2, 3: 0.2, 4: 0.5, 5: 0.7, 6: 0.8}
if os.environ.get('COARSE'):
    EPS = {0: 2e-2, 1: 8e-2, 2: 0.3, 3: 0.6, 4: 0.8, 5: 0.9, 6: 0.95}
DELTA = 0.05
A_THR, B_THR = 0.05, 20.0


class Field:
    def __init__(self, P, Q, a=0.0):
        self.P = sp.Poly(P, Z); self.Q = sp.Poly(Q, Z); self.a = a
        self.Pc = [sp.lambdify(X, c, 'numpy') for c in self.P.all_coeffs()]
        self.Qc = [sp.lambdify(X, c, 'numpy') for c in self.Q.all_coeffs()]
        self.Px = sp.lambdify((X, Z), sp.diff(P, X), 'numpy')
        self.Pz = sp.lambdify((X, Z), sp.diff(P, Z), 'numpy')

    def polys(self, x):
        p = np.array([complex(f(x)) for f in self.Pc]); q = np.array([complex(f(x)) for f in self.Qc])
        return np.trim_zeros(p, 'f'), np.trim_zeros(q, 'f')

    def poles(self, x):
        p, _ = self.polys(x)
        return np.roots(p) if len(p) > 1 else np.array([])

    def setup(self, x, z):
        """return dict with c, sigma, u, N (coeffs low->high in u), Den, radii {label: value}"""
        p, q = self.polys(x)
        if len(p) == 0:
            return None
        roots = self.poles(x)
        if len(roots):
            j = int(np.argmin(np.abs(roots.real - z))); pj = roots[j]; c = pj.real
            pz = self.Pz(x, pj)
            if abs(pz) < 1e-14:
                return None
            cp = (-self.Px(x, pj) / pz).real
        else:
            c, cp, j = 0.0, 0.0, None
        sig = 1.0 if z > c else -1.0
        u = abs(z - c)
        if u == 0:
            return None
        # shift polynomials: w -> c + sig*w
        sh = np.poly1d([sig, c])
        Pn = np.poly1d(p)(sh); Qn = np.poly1d(q)(sh)
        N = sig * Qn - sig * cp * Pn
        n = N.coeffs[::-1].copy()
        # roundoff level of each coefficient: same computation with absolute values
        sha = np.poly1d([1.0, abs(c)])
        Na = (np.poly1d(abs(q))(sha) + abs(cp) * np.poly1d(abs(p))(sha)).coeffs[::-1]
        Na = np.concatenate([Na, np.zeros(max(0, len(n) - len(Na)))])
        radii = {}
        for k, r in enumerate(roots):
            d = abs(r - c)
            if d > 1e-13 * (1 + abs(c)):
                radii[('pole', k)] = d
        nz = [l for l in range(len(n)) if abs(n[l]) > 1e-9 * Na[l] and abs(n[l]) > 0]
        for i1 in range(len(nz)):
            for i2 in range(i1 + 1, len(nz)):
                l, r = nz[i1], nz[i2]
                radii[('num', l, r)] = abs(n[l] / n[r]) ** (1.0 / (r - l))
        return dict(c=c, cp=cp, sig=sig, u=u, N=N, Den=Pn, n=n, nz=nz, radii=radii, roots=roots)

    def Ffun(self, x, z, label):
        """comparable-scale field F(w) at base point x for the cell containing (x,z), radius 'label'."""
        st = self.setup(x, z)
        if st is None or label not in st['radii']:
            return None
        rho = st['radii'][label]
        dx = 1e-5 * (x - self.a)
        z2 = st['c'] + st['sig'] * st['u']  # same z; track nearest pole at shifted x by same relative position
        st2 = self.setup(x + dx, self._track(x, x + dx, st, z))
        if st2 is None or label not in st2['radii']:
            return None
        gam = (math.log(st2['radii'][label]) - math.log(rho)) / math.log(abs(x + dx - self.a) / abs(x - self.a))
        h = x - self.a
        N, Den = st['N'], st['Den']
        def F(w):
            return h / rho * N(rho * w) / Den(rho * w) - gam * w
        return F, rho, gam, st

    def _track(self, x, x2, st, z):
        # keep the same position relative to the centre c in units of u: z' = c(x2) + sig*u*(rho'/rho) is
        # unnecessary for the log-derivative of rho; only the choice of nearest pole must be the same.
        return st['c'] + st['cp'] * (x2 - x) + st['sig'] * st['u']


def jets(F, w0, rad, kmax):
    M = 64
    th = np.exp(2j * np.pi * np.arange(M) / M)
    vals = F(w0 + rad * th)
    out = []
    for k in range(kmax + 1):
        ck = (vals * th ** (-k)).mean() / rad ** k
        out.append(ck * math.factorial(k))
    return np.array(out)


def classify(fld, x, z):
    st = fld.setup(x, z)
    if st is None:
        return ('boundary',)
    u = st['u']; radii = st['radii']
    comp = [(abs(math.log(u / r)), lab) for lab, r in radii.items() if r / H <= u <= r * H]
    if not comp:
        # dominant numerator term and exact powers
        n = st['n']; terms = [(abs(n[l]) * u ** l, l) for l in st['nz']]
        if not terms:
            return ('constant-state',)
        ldom = max(terms)[1]
        # denominator: poles with |varpi|<u/H contribute u, others constants
        mden = sum(1 for r in st['roots'] if abs(r - st['c']) < u)
        return ('annulus', ldom - mden)
    lab = min(comp)[1]
    res = fld.Ffun(x, z, lab)
    if res is None:
        return ('boundary',)
    F, rho, gam, _ = res
    w0 = u / rho
    L = float(np.abs(F(w0 + 2 * D1 * np.exp(2j * np.pi * np.arange(64) / 64))).max())
    if L == 0:
        return ('constant-state',)
    J = jets(F, w0, D1, 6)
    i = next((k for k in range(7) if abs(J[k]) >= EPS[k] * L), None)
    if i is None:
        return ('FAIL-no-index', lab, w0)
    if i == 0:
        return ('nozero', lab)
    if i == 1:
        return ('simple-root', lab)
    # i >= 2 : centre
    def centre(xx, zz):
        r = fld.Ffun(xx, zz, lab)
        if r is None:
            return None
        Fx, rhox, gx, stx = r
        w = stx['u'] / rhox
        for _ in range(40):
            Jw = jets(Fx, w, D1, i + 1)
            if abs(Jw[i]) == 0:
                return None
            step = (Jw[i - 1] / Jw[i]).real
            w -= step
            if abs(step) < 1e-13:
                break
        return w, Fx
    c0 = centre(x, z)
    if c0 is None:
        return ('FAIL-centre', lab, w0, i)
    c2, Fc = c0
    dx = 1e-5 * (x - fld.a)
    st0 = fld.setup(x, z)
    # same state in z1 units at shifted base: z' chosen so that u'/rho' = w0
    def z_at(xx):
        s = fld.setup(xx, fld._track(x, xx, st0, z))
        return s['c'] + s['sig'] * w0 * s['radii'][lab]
    c1 = centre(x + dx, z_at(x + dx))
    if c1 is None:
        return ('FAIL-centre', lab, w0, i)
    Dc = (x - fld.a) * (c1[0] - c2) / dx
    Jc = jets(Fc, c2, D1, i)
    A = [(Jc[l] / math.factorial(l)).real for l in range(i + 1)]
    A[0] = A[0] - Dc
    S = max(abs(A[l] / A[i]) ** (1.0 / (i - l)) for l in range(i))
    if S >= DELTA:
        return ('i>=2:S>=delta nozero(A0)', i, lab, round(S, 4))
    if abs(w0 - c2) > H * S:
        return ('i>=2:outer annulus', i, lab)
    Ls = A[i] * S ** (i - 1)
    return ('i>=2:inner', i, lab, 'S=%.3g Ls=%.3g' % (S, Ls))


def scan(name, fld, taus, zs, show=6):
    from collections import Counter
    cnt = Counter(); ex = {}
    for sgn in (1, -1):
        for t in taus:
            x = fld.a + sgn * t
            for z in zs(x):
                try:
                    r = classify(fld, x, z)
                except Exception as e:
                    r = ('EXC', type(e).__name__)
                key = r[0] if r[0] != 'annulus' else 'annulus m=%d' % r[1]
                cnt[key] += 1
                ex.setdefault(key, []).append((x, z, r))
    print('==', name)
    for k, v in sorted(cnt.items()):
        print('   %-32s %7d   e.g. x=%.3g z=%.3g %s' % (k, v, ex[k][0][0], ex[k][0][1], ex[k][0][2][1:]))
    return cnt, ex


def zgrid(centres_fn, span=1.0, n=36):
    def zs(x):
        out = list(np.linspace(-span, span, 41) + 1.2345e-3)
        for c in centres_fn(x):
            for s in (1, -1):
                out += list(c + s * np.logspace(-9, 0, n))
        return out
    return zs


if __name__ == '__main__':
    taus = np.logspace(-6, -0.5, 23)
    x, z = X, Z
    ex = {}
    ex['i   saddle  x\'=x+z^2, z\'=-z+x^2'] = (Field(x + z**2, -z + x**2), lambda xx: [0, xx**2 / 3, abs(xx)**0.5, -abs(xx)**0.5])
    ex['ii  saddle-node x\'=x^2+z^2... x\'=x^2, z\'=-z+x'] = (Field(x**2 + 0*z, -z + x), lambda xx: [0, xx])
    ex['iii cusp x\'=z, z\'=x^2+x z'] = (Field(z + 0*x, x**2 + x*z), lambda xx: [0, abs(xx)**1.5, -abs(xx)**1.5, -xx])
    ex['iv  x\'=x^2-z^2, z\'=2xz'] = (Field(x**2 - z**2, 2*x*z), lambda xx: [0, xx, -xx])
    ex['iv\' x\'=x^2, z\'=x^2-xz+z^2+x^3 (double char. direction)'] = (Field(x**2 + 0*z, x**2 - x*z + z**2 + x**3), lambda xx: [0, xx, xx + xx**2, xx + abs(xx)**1.5, xx - abs(xx)**1.5])
    ex['v   line of zeros x\'=xz, z\'=z^2+z x^2'] = (Field(x*z, z**2 + z*x**2), lambda xx: [0, -xx**2])
    ex['v\'  curve of zeros (z-x^2)*(x\'=z, z\'=-x)'] = (Field((z - x**2)*z, -(z - x**2)*x), lambda xx: [0, xx**2])
    ex['vi  centre x\'=z, z\'=-x+x^2'] = (Field(z + 0*x, -x + x**2), lambda xx: [0])
    ex['vi\' centre x\'=-z+x z, z\'=x+z^2 (non-Hamiltonian, reversible)'] = (Field(-z + x*z, x + z**2), lambda xx: [0])
    for k, (f, cf) in ex.items():
        scan(k, f, taus, zgrid(cf))
