import numpy as np
from direct import deriv


def ff(p, dim):
    return [
        (l, k) for l in range(1, len(p)) if p[l] for k in range(min(l, dim - 1) + 1)
    ]


def feat(p, dim, u, h, w):
    y = (1 - h * h) * (1 - u * u)
    A = [np.ones_like(u), w]
    for k in range(2, dim):
        A.append(2 * w * A[-1] - y * A[-2])
    return np.column_stack([A[k] * deriv(l, k, u) for l, k in ff(p, dim)])


def costmat(p, d, dim):
    h = (1 - d * d / 4) ** 0.5
    R = d / 2
    P = [(h, R * np.cos(i * np.pi / 2), R * np.sin(i * np.pi / 2)) for i in range(4)]
    z, w = np.polynomial.legendre.leggauss(17)
    phi = np.arange(32) * 2 * np.pi / 32
    z0 = z[:, None]
    r = np.sqrt(1 - z0 * z0)
    S = np.stack(np.broadcast_arrays(z0, r * np.cos(phi), r * np.sin(phi)), 2).reshape(
        -1, 3
    )
    W = np.broadcast_to(w[:, None] / 64, (17, 32)).ravel()
    F = sum(feat(p, dim, S @ x, h, S[:, 0] - h * (S @ x)) for x in P)
    norm = np.array([np.sqrt((2 * l + 1) / p[l]) for l, k in ff(p, dim)])
    G = F * norm
    return G.T @ (G * W[:, None])
