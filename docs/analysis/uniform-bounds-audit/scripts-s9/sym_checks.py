"""Symbolic checks of the hand computations in audit_s9.md (examples i, iv, iv', vii)."""
import sympy as sp
x, z, u, w, t, eps, lam, tau = sp.symbols('x z u w t epsilon lambda tau', positive=True)
sig = sp.Symbol('sigma')

print('--- Example 9.3 of the manuscript: R = 1/(z^2+eps^2), z1 = z/eps')
z1 = sp.Symbol('z1', positive=True)
print('  d z1/dx =', sp.simplify((1/eps) / ((eps*z1)**2 + eps**2)), ' ; value of 1/(1+z1^2) at 5/4 =', sp.Rational(1) / (1 + sp.Rational(25, 16)))

print('--- (i) saddle x\'=x+z^2, z\'=-z+x^2 : box at u ~ x^2, z1=u/x^2, clock D=x d/dx')
F = sp.simplify(x * ((-z + x**2) / (x + z**2)).subs(z, x**2 * z1) / x**2 - 2 * z1)
print('  D z1 =', sp.factor(F), ' -> at x=0:', sp.simplify(F.subs(x, 0)), ' root z1=1/3; invariant manifold z=x^2/3+...')

print('--- (iv) x\'=x^2-z^2, z\'=2xz : c=x, u=sigma(z-x)')
for s in (1, -1):
    D0u = sp.together(s * (2 * x * z / (x**2 - z**2)).subs(z, x + s * u) - s)
    num, den = sp.fraction(sp.cancel(D0u))
    print('  sigma=%+d  D0u = (%s)/(%s)' % (s, sp.expand(num), sp.factor(den)))
    Fz = sp.cancel((x * D0u).subs(u, x * z1) / x - z1)
    print('           D z1 =', sp.factor(Fz))

print("--- (iv') x'=x^2, z'=x^2-xz+z^2+x^3 : z1=z/x, r=z1-1")
r = sp.Symbol('r')
F = sp.expand(sp.cancel(x * ((x**2 - x*z + z**2 + x**3) / x**2).subs(z, x * (1 + r)) / x - (1 + r)))
print('  D r =', F, ' -> A0=x, A1=0, A2=1, S=x^(1/2), gamma=1/2')
z2 = sp.Symbol('z2')
G = sp.expand(sp.simplify(F.subs(r, sp.sqrt(x) * z2) / sp.sqrt(x) - z2 / 2))
print('  inner: D z2 =', G, ' -> Ls = x^(1/2), |gamma/Ls| -> infinity: case 2, simple root near z2 = 2 x^(1/2)')

print('--- (vii) x\' = y - x^2, y\' = eps(lam - x): c = x^2, u = sigma(y-x^2)')
lam_ = sp.Symbol('lambda', real=True); X = sp.Symbol('x', real=True)
for s in (1, -1):
    D0u = sp.together(s * (eps * (lam_ - X) / (s * u)) - s * 2 * X)
    print('  sigma=%+d  D0u =' % s, D0u)
print('  radius  rho = eps|lam-x|/(2|x|)')
print('  (a) lam=0: rho=eps/2 (gamma=0); z1=2u/eps; D=x d/dx')
F = sp.simplify((X * (-(eps * X) / u - 2 * sig * X)).subs(u, eps * z1 / 2) * 2 / eps)
print('      D z1 =', sp.factor(F), '  root z1=1 for sigma=-1 <=> y = x^2 - eps/2')
y = sp.Symbol('y')
inv = y - X**2 + eps / 2
print('      invariance of y=x^2-eps/2: d/dt =', sp.simplify((sp.diff(inv, X) * (y - X**2) + sp.diff(inv, y) * (-eps * X)).subs(y, X**2 - eps / 2)))
print('  (b) 0<x<<lam, centre 0: s=eps*lam/(2 tau), gamma=-1, Lam=4 tau^3/(eps lam)')
Lam = sp.Symbol('Lambda', positive=True)
Fb = Lam * (1 - z1) / z1 + z1
print('      F =', Fb, ' ; numerator disc in z1:', sp.factor(sp.discriminant(sp.numer(sp.together(Fb)), z1)), ' -> double root at Lam=4, z1=2')
c = sp.sqrt(Lam)
A0 = sp.simplify(Fb.subs(z1, c) - 3 * Lam * sp.diff(c, Lam))   # D Lam = 3 Lam
A2 = sp.simplify(sp.diff(Fb, z1, 2).subs(z1, c) / 2)
print('      centre c=sqrt(Lam): A0 = F(c)-Dc =', A0, ' A2 =', A2, ' ; at Lam=4: A0=%s, A2=%s, S=%s' % (A0.subs(Lam, 4), A2.subs(Lam, 4), sp.sqrt(abs(A0 / A2)).subs(Lam, 4)))
print('      without the -Dc term F(c) =', sp.simplify(Fb.subs(z1, c)).subs(Lam, 4), '(would vanish: the moving centre is what makes the fold box nozero)')
print("  (c) |x-lam|<<lam, centre lam: s=eps*tau/(2 lam), gamma=1, Lam' = 4 lam^2/eps (parameter only)")
Fc = -Lam * (1 - z1) / z1 - z1
print('      F =', Fc, ' ; disc:', sp.factor(sp.discriminant(sp.numer(sp.together(Fc)), z1)), ' -> double root at Lam\'=4 <=> lam^2=eps')
J = sp.Matrix([[-2 * lam_, 1], [-eps, 0]])
print('      linearisation at (lam,lam^2): char poly', sp.factor(J.charpoly().as_expr()), ' disc =', sp.factor(sp.discriminant(J.charpoly().as_expr())), ' (node/focus transition at lam^2=eps)')
c = sp.sqrt(Lam)
print('      centre c=sqrt(Lam\') const: A0 =', sp.simplify(Fc.subs(z1, c)), ' A2 =', sp.simplify(sp.diff(Fc, z1, 2).subs(z1, c) / 2), ' -> S parameter-only, gamma\'=0 -> case 1')
