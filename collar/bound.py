"""Rational check on truncated positive chord ratios, allowing t >= 1."""

from functools import cache

from candidate import check
from flint import fmpq as Q
from flint import fmpq_mpoly_ctx
from scalar import positive


@cache
def chord(theta, tmax, lower, upper, poly, top=False):
    """tmax, lower and upper in percent, coefficients in thousandths."""
    T = Q(tmax, 100)
    L = 1 - Q(lower, 100)
    H = Q(upper, 100) - 1
    check(0 < T and min(L, H) > 0 and min(T, L) < 1, "ratio box")
    u, v = fmpq_mpoly_ctx.get(("u", "v")).gens()
    eta = Q(theta, 1000)
    count = 0
    for side, cap in [(-1, L), (1, H)]:
        cap = min(cap, T)
        pieces = [(cap * v, side * u * cap * v, True)]
        if cap < T:
            pieces.append((cap + (T - cap) * v, side * u * cap, False))
        for t, delta, divide in pieces:
            s = 1 + delta
            z = delta + (delta**2 - t**2) / 2
            if top:
                a, b = (Q(x, 1000) for x in poly)
                p = (1 - z + a * t**2 + b * z**2) * s - 1
                power = 2
            else:
                a, b, c = (Q(x, 1000) for x in poly)
                h = (3 * z**2 - t**2) / 2 + a * t**4 - b * z**2 * t**2 + c * z**4
                k = z * (3 * t**2 - 5 * z**2) / 2
                p = (
                    s**2
                    + eta * (z + t**2)
                    - s**3 * (1 - (1 - eta) * z + (1 - 2 * eta) * h + (1 - 3 * eta) * k)
                )
                power = 4
            if divide:
                p, rem = divmod(p, t**power)
                check(rem.is_zero(), "chord cancellation")
            count += positive(p)
    return count
