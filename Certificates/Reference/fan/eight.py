"""Limit the number of quadrilaterals next to a pentagon."""

from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"incidence"))
from count import (
    G,Q,S,U,X,alpha,arb,boxes,chord,lag,legs,lru_cache,mu_bound,
    mu_table,positive,T,u,v,z,monotonic,json,Row,angular,evaluate,profiles
)
if not __debug__:
    raise SystemExit("Run with assertions enabled.")
HERE=ROOT/"fan"

class Full(Row):
    def __init__(self, name, epsilon):
        self.name = name
        t = json.loads((HERE / (name + ".json")).read_text())
        self.h = t["H"]
        self.opp = t["opp"]
        self.mu = t["mu"]
        self.transfer = t["transfer"]
        self.labels = t["labels"]
        self.dual = t["dual"]
        self.eps = [q * (S // 10**6) for q in epsilon]
        assert len(self.eps) == 3
        assert all(
            type(x) is int
            for x in [*self.h, self.opp, *self.mu, *self.transfer, *self.dual]
            + sum(self.labels, [])
        )
        assert min(self.h[1:]) >= 0 and self.opp >= 0 and min(self.transfer) >= 0
        assert all(len(q) == 7 and q[5] <= 0 and q[6] >= 0 for q in self.labels)
        assert len(self.mu) == len(self.transfer) == 3 and len(self.dual) == 3
        assert self.dual[-1] >= 0

    def check(self):
        start = monotonic()
        H = legs(self.h) / S
        price = Q(self.opp, S)
        tau = Q(9,8)
        positive(1 - X * (H - Q(1, 10**7)), v, Q(2))
        positive(1 - X * (H + price * (tau - X**2) - Q(1, 10**7)), v, Q(2))
        positive(X**3 * (18 + H.derivative().derivative()) - 2, u, z)
        mu = [Q(x, S) for x in self.mu]
        charge = mu_table(mu)
        axis, other = mu_bound(mu)
        tr = lag([Q(x, S) for x in self.transfer])
        opp2 = price * (
            20 * (4 * z * z - tau - v * v) / (z - v) ** 2 + 20 * z / (z - v) + 2
        )
        beta = [Q(row[5], S) for row in self.labels]
        spoke = 4 * max(Q(row[6], S) for row in self.labels)

        @lru_cache(None)
        def res(i):
            r = Q(chord(i), G)
            return int(((1 / r - H(r)) * S).floor())

        @lru_cache(None)
        def hinge(i):
            r = Q(chord(i), G)
            return int((max(Q(0), Q(7, 10) - r) ** 2 * S).floor())

        @lru_cache(None)
        def opp(i, w):
            r = Q(chord(i), G)
            y = price
            b = y * (tau + r * r) + (2 * w - 3) * tr(r)
            return int((b * S).floor()), int((2 * y * S).ceil())

        leaves = 0
        for w, roles in enumerate([(0, 0, 0), (1, 2, 2), (4, 4, 3)]):

            @lru_cache(None)
            def floor(i, j, k):
                value = res(i) + res(j) + res(k) + self.eps[w]
                for r, (a, b, c) in enumerate([(i, j, k), (j, k, i), (k, i, j)]):
                    if r < w:
                        add, f = opp(a, w)
                        value += (
                            add
                            + charge(a, b, c)
                            - (
                                (f * (chord(b) ** 2 + chord(c) ** 2) + G**2 - 1)
                                // (G**2)
                            )
                        )
                    angle = alpha(a, min(b, c), max(b, c))
                    h = hinge(b) + hinge(c)
                    h = -h if w else h + 2
                    value -= max(
                        row[roles[r]] + (row[5] * angle + row[6] * h + S - 1) // S
                        for row in self.labels
                    )
                return value

            def bound(D):
                m = 18 + angular(beta, T(z) if w else T(v), D) + spoke
                if w:
                    m += axis + w * other + abs(tr.derivative().derivative()[0]) + opp2
                return m

            n = boxes(
                [a < w for a in range(3)],
                floor,
                bound,
                lambda i, j, k: (w == 1 or i >= j) and (w == 2 or j >= k),
            )
            floor.cache_clear()
            leaves += n
        print(
            self.name, "leaves", leaves, round(monotonic() - start, 2), "s", flush=True
        )


def verify():
    p=Full('eight',[113,130,220]);p.check()
    w=p.dual[2]
    prices=p.supports([w//2,2*w,0,0])
    assert min(prices[-2:])>0
    worst=min(evaluate(prices,*n,8,1)for n in profiles())
    assert worst>0
    print('PASS. L <= 7 for p = 1. Least margin in units of 2e13:',worst,flush=True)

if __name__=='__main__':verify()
