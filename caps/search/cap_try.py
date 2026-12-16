import cvxpy as cp
import numpy as np
from numpy.polynomial.legendre import legvander as P


def cap(b, d=15, res=400):
    r = np.linspace(0.45, 2, 2 * res)
    t = np.linspace(-1, b, res)
    h = cp.Variable(d + 1)
    q = cp.Variable(d)
    v = cp.Variable(d)
    m = cp.Variable()
    obj = cp.Maximize(378 * h[0] - 14 * cp.sum(h[1:]) + 28 * m - 0.5 * cp.sum(v))
    constraints = [
        P(1 - r * r / 2, d) @ h <= 1 / r,
        P(t, d)[:, 1:] @ q >= m,
        cp.SOC(h[1:] + v, cp.vstack([h[1:] - v, 2 * q]), axis=0),
    ]
    prob = cp.Problem(obj, constraints)
    prob.solve(solver="CLARABEL", max_threads=1)
    print(b, round(np.arccos(b), 6), prob.value, m.value)
    return h.value, q.value
