from classes import *
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix, csr_matrix, hstack, vstack
import sys, time


class Model:
    def __init__(self, n=None):
        self.stars = [
            (d, s)
            for d, s in allstars()
            if n is None or all(s.count(k) + (k == d) <= n[k] for k in C)
        ]
        self.faces = faces(self.stars)
        self.win = sorted(
            {w for t in self.faces for w in windows(t)}
            | {link(d, s, i) for d, s in self.stars for i in range(len(s))}
        )
        self.idx = {w: i for i, w in enumerate(self.win)}
        N = len(self.stars)
        M = len(self.faces)
        A = lil_matrix((4 + len(self.win), N + M))
        for j, (d, s) in enumerate(self.stars):
            A[d, j] = 1
            for i in range(len(s)):
                A[4 + self.idx[link(d, s, i)], j] -= 1
        for j, t in enumerate(self.faces):
            for w in windows(t):
                A[4 + self.idx[w], N + j] += 1
        self.A = A.tocsr()
        self.N = N
        self.M = M
    def low(self, T, V, b, n, D=1e10):
        res = linprog(
            np.r_[np.zeros(self.N), T],
            A_eq=self.A,
            b_eq=np.r_[n, np.zeros(len(self.win))],
            method="highs",
        )
        if not res.success:
            return np.inf, None
        return (res.fun + np.dot(V, n) + b) / D, res

