"""Evaluate a Gaussian-damped ordered Fresnel integral.

Rows are triples [eta, a, b] for exp((-eta+i*a)*x**2+i*b*x).
The box method returns the analytic truncation bound before numeric roundoff.
"""
import argparse
import json

import mpmath as mp


def orthant(rows):
    q = [eta - 1j * a for eta, a, _ in rows]
    means = [1j * b / (2 * z) for z, (_, _, b) in zip(q, rows)]
    variances = [1 / (2 * z) for z in q]
    masses = [mp.sqrt(mp.pi / z) * mp.exp(-b**2 / (4 * z))
              for z, (_, _, b) in zip(q, rows)]
    scales = [mp.sqrt(variances[j] + variances[j + 1]) for j in range(2)]
    u, v = [(means[j] - means[j + 1]) / scales[j] for j in range(2)]
    rho = -variances[1] / (scales[0] * scales[1])

    def derivative(t):
        s = t * rho
        exponent = -(u*u - 2*s*u*v + v*v) / (2 * (1 - s*s))
        return rho * mp.exp(exponent) / (mp.sqrt(1 - s) * mp.sqrt(1 + s))

    cuts = [mp.mpf(0)]
    step = 1 / (1 + abs(rho))
    while step < 1:
        cuts.append(step)
        step *= 3
    cuts.append(mp.mpf(1))
    base = mp.erfc(-u / mp.sqrt(2)) * mp.erfc(-v / mp.sqrt(2)) / 4
    return mp.fprod(masses) * (base + mp.quad(derivative, cuts) / (2 * mp.pi))


def local_coefficients(q, b, k, degree):
    v = 1j * b - 2 * q * k
    coeff = [mp.exp(-q * k*k + 1j * b * k)]
    previous = mp.mpc(0)
    for m in range(degree):
        following = (v * coeff[-1] - 2 * q * previous) / (m + 1)
        previous = coeff[-1]
        coeff.append(following)
    return coeff


def ordered_box(rows, radius, degree):
    n = len(rows)
    q = [eta - 1j * a for eta, a, _ in rows]
    starts = [mp.mpc(0)] * n
    for k in range(-radius, radius):
        inner = [mp.mpc(1)]
        for j in reversed(range(n)):
            coeff = local_coefficients(q[j], rows[j][2], k, degree)
            product = [mp.mpc(0)] * (len(coeff) + len(inner) - 1)
            for m, c in enumerate(coeff):
                for ell, d in enumerate(inner):
                    product[m + ell] += c * d
            inner = [starts[j]] + [c / m for m, c in enumerate(product, 1)]
            starts[j] = mp.fsum(inner)
    return starts[0]


def truncation_bound(rows, radius, degree, rho=2):
    sizes, errors = [], []
    for eta, a, b in rows:
        q = eta - 1j * a
        tail = mp.exp(-eta * radius**2) / (eta * radius)
        series = mp.fsum(mp.exp(-eta*k*k + rho*abs(1j*b - 2*q*k) + rho*rho*abs(q))
                         for k in range(-radius, radius))
        sizes.append(mp.sqrt(mp.pi / eta))
        errors.append(tail + mp.mpf(rho)**(-degree-1) * series)
    return mp.fsum(errors[i] * mp.fprod(s + e for j, (s, e) in enumerate(zip(sizes, errors))
                                        if j != i) for i in range(len(rows)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows", help="nonempty JSON array of [eta, a, b] triples")
    parser.add_argument("--method", choices=["auto", "box", "plackett"], default="auto")
    parser.add_argument("--radius", type=int, default=8, help="box cutoff K (default 8)")
    parser.add_argument("--degree", type=int, default=110, help="Taylor cutoff M (default 110)")
    parser.add_argument("--digits", type=int, default=45, help="working decimal precision")
    args = parser.parse_args()
    if args.digits < 10 or args.radius < 1 or args.degree < 0:
        parser.error("digits must be at least 10, radius positive, and degree nonnegative")
    mp.mp.dps = args.digits
    try:
        parsed = json.loads(args.rows, parse_float=str)
        if not isinstance(parsed, list) or not parsed:
            raise ValueError("supply at least one row")
        if not all(isinstance(row, list) and len(row) == 3 for row in parsed):
            raise ValueError("each row must contain [eta, a, b]")
        if any(isinstance(x, bool) for row in parsed for x in row):
            raise ValueError("coefficients must be finite numbers")
        rows = [tuple(mp.mpf(x) for x in row) for row in parsed]
        if any(eta <= 0 or not all(mp.isfinite(t) for t in (eta, a, b)) for eta, a, b in rows):
            raise ValueError("all coefficients must be finite and each damping eta positive")
    except (ValueError, TypeError) as exc:
        parser.error(str(exc))
    method = args.method
    if method == "auto":
        method = "plackett" if len(rows) == 3 else "box"
    if method == "plackett" and len(rows) != 3:
        parser.error("the Plackett method requires exactly three rows")
    if method == "box":
        value = ordered_box(rows, args.radius, args.degree)
        error = truncation_bound(rows, args.radius, args.degree)
    else:
        value, error = orthant(rows), None
    result = {"dimension": len(rows), "method": method, "working_digits": args.digits,
              "real": mp.nstr(value.real, args.digits), "imag": mp.nstr(value.imag, args.digits)}
    if error is not None:
        result.update(radius=args.radius, degree=args.degree,
                      analytic_truncation_bound=mp.nstr(error, args.digits))
    print(json.dumps(result))


if __name__ == "__main__":
    main()
