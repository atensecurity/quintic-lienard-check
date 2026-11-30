"""Two checks (is the matching function identically zero?), in the classical form
    X' = W - G(X),  W' = -X.
(1) Identity: along any solution d/dt (X^2 + W^2)/2 = -X G(X); so on a periodic orbit  oint X G(X) dt = 0,
    equivalently  iint_D G'(X) dX dW = 0  over the enclosed region. Checked on the two cycles of
    G = 3x^5 - 50x^3 + 135x (the example of Chen-Chen-Xiao, arXiv:2610.13080, eps = 1).
(2) Large orbits are not periodic for our family: with G(X) = -F(X + lam)/sqrt(eps), F' = -x(x-a)(x-b)(x-1),
    the energy change over one turn from (0, W0) is strictly negative for large W0 and grows in size.
Numerical evidence only (scipy Radau, rtol 1e-11). usage: python energy_identity.py
"""
import numpy as np
from scipy.integrate import solve_ivp

def one_turn(G, W0, tmax=4000.0):
    """Start at (0, W0), W0 > 0; integrate until the orbit returns to X = 0 with X increasing.
    Returns (W1, integral of X G(X) dt)."""
    rhs = lambda t, s: [s[1] - G(s[0]), -s[0], s[0] * G(s[0])]
    ev1 = lambda t, s: s[0]; ev1.terminal = True; ev1.direction = -1
    ev2 = lambda t, s: s[0]; ev2.terminal = True; ev2.direction = 1
    s = [0.0, W0, 0.0]
    for ev in (ev1, ev2):
        sol = solve_ivp(rhs, (0, tmax), s, method='Radau', rtol=1e-11, atol=1e-12, events=ev, first_step=1e-8)
        if sol.t_events[0].size == 0: return np.nan, np.nan
        s = sol.y_events[0][0]
    return s[1], s[2]

if __name__ == '__main__':
    Gs = lambda x: 3 * x**5 - 50 * x**3 + 135 * x
    print("(1) identity on the two cycles of G = 3x^5 - 50x^3 + 135x")
    # attracting cycle: iterate the return map forward
    W = 150.0
    for _ in range(6): W, I = one_turn(Gs, W)
    W1, I = one_turn(Gs, W)
    print(f"    attracting cycle at W = {W:.6f}: return W1 - W = {W1 - W:+.2e}, oint X G dt = {I:+.3e}, (W^2 - W1^2)/2 = {(W*W - W1*W1)/2:+.3e}")
    for W0 in (60.0, 300.0):
        W1, I = one_turn(Gs, W0)
        print(f"    non-periodic start W0 = {W0}: W1 = {W1:.4f}, oint X G dt = {I:+.6e}, energy drop (W0^2 - W1^2)/2 = {(W0*W0 - W1*W1)/2:+.6e}")

    SQ5 = 5 ** 0.5; a, b, lam = (SQ5 - 1) / 4, (5 - SQ5) / 4, 0.6225107047669284
    F = lambda x: -(x**5 / 5 - (1 + a + b) * x**4 / 4 + (a * b + a + b) * x**3 / 3 - a * b * x**2 / 2)
    print("(2) our family at the reference coefficients: energy change over one turn for large orbits")
    for eps in (1.0, 1e-1, 1e-2):
        G = lambda X, e=eps: -(F(X + lam) - F(lam)) / e ** 0.5
        row = []
        for W0 in (0.5, 1.0, 2.0, 4.0, 8.0):
            W1, I = one_turn(G, W0)
            row.append(f"W0={W0}: W1-W0={W1 - W0:+.3e}")
        print(f"    eps = {eps:g}: " + "; ".join(row))
