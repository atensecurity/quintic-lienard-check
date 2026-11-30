# Sec 6.4, (6.51)/Prop 6.5 with K=1,2 on model (A): v' = -v + kappa(1+v^2)/w^2  (g(X,v)=X(1+v^2), X=kappa/w, delta=0, p=Q)
# Prediction: v_out = T(Q, P e^{I(Q)-I(q)} u_in), T(w,u)=v0+(w)+u+t2(w)u^2+..., t2(w) = -kappa/w^2 (1+O(1/w)),
# so D(Q):=(v_out-v0+(Q))/(P e^{dI}) = u_in + t2(Q) P e^{dI} u_in^2 + O(P^2), u_in independent of Q (modulus and argument).
import numpy as np
from scipy.integrate import solve_ivp
from math import factorial
kappa, q, vin = 0.9, 3.0, 0.3
N = 60
c = np.zeros(N)
for n in range(2, N):
    conv = sum(c[k]*c[n-2-k] for k in range(0, n-1)) if n >= 2 else 0
    c[n] = (n-1)*c[n-1] + kappa*((1.0 if n == 2 else 0.0) + conv)
def v0formal(w, J): return sum(c[n]*w**(-n) for n in range(2, J))
def seg(f, y0, a, b):
    g = lambda t, y: (b-a)*f(a+t*(b-a), y)
    s = solve_ivp(g, [0, 1], np.array(y0, dtype=complex), method='DOP853', rtol=1e-13, atol=1e-16)
    return s.y[:, -1]
def lateral(target, B=40.0):   # upper lateral slow graph v0+ and primitive I (I(-B):=0), path through upper half plane
    f = lambda w, y: np.array([-y[0] + kappa*(1+y[0]**2)/w**2, 2*kappa*y[0]/w**2])
    y = [v0formal(-B+0j, 38), 0.0]
    mid = 1j*max(abs(target), 6.0)
    y = seg(f, y, -B+0j, mid); y = seg(f, y, mid, target)
    return y
def vout(Q):
    f = lambda w, y: np.array([-y[0] + kappa*(1+y[0]**2)/w**2])
    return seg(f, [vin], q+0j, Q)[0]
v0q, Iq = lateral(q+0j)
print("v0+(q) =", v0q, " (imag part = lateral Stokes term, order e^-q =", np.exp(-q), ")")
rows = []
for Q in [40+0j, 9+30j, 8+30j, 8+60j, 7+60j, 9+90j, 30+30j]:
    v0Q, IQ = lateral(Q); P = np.exp(-(Q-q)); lin = P*np.exp(IQ-Iq)
    D = (vout(Q)-v0Q)/lin; rows.append((Q, D, lin))
    print(f"Q={Q}: |P|={abs(P):.2e}  D={D:.12f}  |v0+(Q)-formal_opt|={abs(v0Q-v0formal(Q, min(int(abs(Q)), 38))):.1e}")
# reference: real Q=40 has |P|~1e-16 (below double precision) so it cannot define u_in; use the prediction itself
# to remove the second-order term at the point where it is smallest (Q=9+90j), then test the others.
Qr, Dr, linr = rows[5]
u = Dr
for _ in range(5): u = Dr + kappa/Qr**2*linr*u*u
print("u_in =", u, " (complex: upper-lateral normalisation, cf. (6.11))")
for Q, D, lin in rows[1:]:
    pred = -kappa/Q**2*lin*u*u
    print(f"Q={Q}: measured D-u_in = {D-u:.3e}   predicted t2*lin*u^2 = {pred:.3e}   |D-u_in|/|lin| = {abs(D-u)/abs(lin):.2e}")
