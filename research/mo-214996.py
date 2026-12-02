"""Evaluate the finite-path distribution in MO 214996 using mpmath.

Example: python mo-214996.py 3 4 1.5 --degree 32
The argument n is the number of edges. The matrix has n+1 vertices.
The output is the degree-d Legendre approximation, evaluated in arbitrary
precision. Increasing --digits controls rounding; increasing --degree also
changes the polynomial approximation.
"""
import argparse
from math import comb

import mpmath as mp


def largest_eigenvalue_cdf(n, degrees_of_freedom, threshold, degree, digits):
    """Return the degree-truncated analytic formula for iid chi-square rates."""
    if n < 1 or degree < 0 or digits < 2:
        raise ValueError("n and digits must be positive (digits >= 2), and degree must be nonnegative")
    with mp.workdps(digits):
        nu, x = mp.mpf(degrees_of_freedom), mp.mpf(threshold)
        if not mp.isfinite(nu) or nu <= 0 or not mp.isfinite(x):
            raise ValueError("the degrees of freedom must be finite and positive and the threshold finite")
        if x <= 0:
            return mp.mpf(0)
        shape = nu / 2
        h = 1 / (2 * x**2)
        if n == 1:
            return mp.gammainc(shape, h, mp.inf, regularized=True)

        knots = range(degree + 1)
        moments = [
            h**k * mp.gammainc(shape - k, h, mp.inf) / mp.gamma(shape)
            for k in knots
        ]
        coefficients = [mp.mpf(0) for _ in knots]
        for j in knots:
            polynomial = [
                (-1)**(j-k) * comb(j, k) * comb(j+k, k) for k in range(j + 1)
            ]
            coefficient = (2*j+1) * mp.fdot(polynomial, moments[:j+1])
            for k, term in enumerate(polynomial):
                coefficients[k] += coefficient * term

        vector = mp.matrix([mp.mpf(1)/(k+1) for k in knots])
        matrix = mp.matrix([
            [coefficients[ell] / ((k+ell+2) * comb(k+ell+1, k))
             for ell in knots] for k in knots
        ])
        for _ in range(n-1):
            vector = matrix * vector
        return mp.fdot(coefficients, vector)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="number of edges")
    parser.add_argument("nu", help="positive chi-square degrees of freedom")
    parser.add_argument("x", help="real eigenvalue threshold")
    parser.add_argument("--degree", type=int, default=28, help="Legendre truncation degree")
    parser.add_argument("--digits", type=int, help="decimal working precision")
    args = parser.parse_args()
    digits = args.digits if args.digits is not None else max(80, args.degree*(args.n+2) + 40)
    try:
        value = largest_eigenvalue_cdf(args.n, args.nu, args.x, args.degree, digits)
    except ValueError as err:
        parser.error(str(err))
    print(mp.nstr(value, min(20, digits)))


if __name__ == "__main__":
    main()
