# Sec 7, model (7.2): v_s = -q v + g(s,v), g = a(s) + v^2, a(s)=1/(2-s).  Lemma 7.2 (stable case, l=0 only), eq (7.12).
# Predictions: (i) slow graph v0(s;h) formal Gevrey-1 in h=1/q, optimal truncation error e^{-c|q|} also for arg q near pi/2;
# (ii) D(q) := (v(1) - v0_opt(1))/P, P=e^{-q}: bounded, no power of q, and
#      (D - vin) q -> 2 vin \int_0^1 a - a(0) + vin^2   (my first-order evaluation of (7.12)).
import numpy as np
from fractions import Fraction as F
from scipy.integrate import solve_ivp
from math import log
NN = 70
# c_n(s) as polynomials in y = 1/(2-s); d/ds y^k = k y^{k+1}
def dpoly(p): 
    r = [F(0)]*(len(p)+1)
    for k, a in enumerate(p): r[k+1] += k*a
    return r
def mul(p, r):
    o = [F(0)]*(len(p)+len(r)-1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(r): o[i+j] += a*b
    return o
def add(p, r):
    n = max(len(p), len(r)); return [(p[i] if i < len(p) else 0)+(r[i] if i < len(r) else 0) for i in range(n)]
c = [None, [F(0), F(1)]]            # c_1 = a = y ;  h v0' = -v0 + h(a+v0^2)  =>  c_n = -c_{n-1}' + sum_{i+j=n-1} c_i c_j
for n in range(2, NN):
    t = [-x for x in dpoly(c[n-1])]
    for i in range(1, n-1): t = add(t, mul(c[i], c[n-1-i]))
    c.append(t)
def cval(n, y): return float(sum(a*F(y)**k for k, a in enumerate(c[n])))
c1 = [0]+[cval(n, 1) for n in range(1, NN)]          # s=1 -> y=1
print("growth of c_n(1): (|c_n|/n!)^(1/n) for n=10,30,60:", [round((abs(c1[n])/float(__import__('math').factorial(n)))**(1/n), 3) for n in (10, 30, 60)])
vin = 0.8
pred = 2*vin*log(2) - 0.5 + vin**2
print("predicted limit of (D - vin) q :", pred)
for R in (30.0, 60.0, 120.0):
    for th in (1.0, 1.3, 1.45, 1.52):
        q = R*np.exp(1j*th); h = 1/q
        f = lambda s, v: -q*v + 1/(2-s) + v*v
        v1 = solve_ivp(f, [0, 1], np.array([vin], dtype=complex), method='DOP853', rtol=1e-13, atol=1e-16).y[0, -1]
        terms = [c1[n]*h**n for n in range(1, NN)]
        J = min(range(2, NN-1), key=lambda n: abs(terms[n])); v0 = sum(terms[:J])
        P = np.exp(-q); D = (v1-v0)/P
        print(f"|q|={R:.0f} arg={th:.2f} Re q={q.real:6.2f} |P|={abs(P):.1e} J_opt={J} smallest term={abs(terms[J]):.1e}  D={D:.6f}  (D-vin)q + P vin^2 ={(D-vin)*q + P*vin**2:.4f}")
print('real q omitted: there |P| is below double precision. Corrections O(1/q) expected; compare |q|=30,60,120.')
