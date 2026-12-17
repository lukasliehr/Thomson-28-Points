"""Rational Legendre expansion and the univariate positivity test."""

from flint import fmpq as Q, fmpq_poly


def legendre(h):
    x = fmpq_poly([1, 0, Q(-1, 2)])
    a, b = fmpq_poly([1]), x
    y = fmpq_poly()
    for i, c in enumerate(h, 1):
        y += c * b
        a, b = b, ((2 * i + 1) * x * b - i * a) / (i + 1)
    return y


def positive(P, a, b, k=0):
    """Prove positivity by Taylor coefficients on dyadic subintervals."""
    X = P(fmpq_poly([(a + b) / 2, (b - a) / 2]))
    if X[0] > sum(abs(x) for x in X.coeffs()[1:]):
        return
    if k >= 40:
        raise ArithmeticError("univariate check failed")
    positive(P, a, (a + b) / 2, k + 1)
    positive(P, (a + b) / 2, b, k + 1)
