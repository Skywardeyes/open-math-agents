"""Point probabilities and local Edgeworth corrections for MathOverflow 8573.

Outside the finite support the probability is exactly zero. Within the support,
exact mode counts ternary outcomes by integer convolution and quadrature mode
uses mpmath with a separate analytic Fourier truncation-error bound.
All comparison fields are on the standardized scale sigma * Pr(S = site).
"""
import argparse
from collections import Counter
from fractions import Fraction
import json
import math


def spectrum(n, literal):
    """Return the multiplicities of nonzero absolute weights."""
    counts = Counter()
    for j in range(1 if literal else 0, n + 1):
        weight = abs(j - n // 2)
        if weight:
            counts[weight] += math.comb(n, j) + int(literal)
    return counts


def parameters(counts):
    m2, m4, m6 = (
        sum(count * weight**power for weight, count in counts.items())
        for power in (2, 4, 6)
    )
    variance = Fraction(2 * m2, 3)
    a = Fraction(m4, 36) / variance**2
    b = Fraction(13 * m6, 3240) / variance**3
    return variance, a, b


def exact_mass(counts, site):
    radius = sum(k * c for k, c in counts.items())
    if abs(site) > radius:
        return Fraction(0)
    ways = [1]
    for k, count in counts.items():
        for _ in range(count):
            new = [0] * (len(ways) + 2 * k)
            for i, v in enumerate(ways):
                new[i] += v
                new[i + k] += v
                new[i + 2 * k] += v
            ways = new
    return Fraction(ways[site + radius], 3 ** sum(counts.values()))


def approximations(z, a, b, phi):
    h4 = z**4 - 6*z**2 + 3
    h6 = z**6 - 15*z**4 + 45*z**2 - 15
    h8 = z**8 - 28*z**6 + 210*z**4 - 420*z**2 + 105
    return [phi, phi * (1 - a*h4), phi * (1 - a*h4 + b*h6 + a*a*h8/2)]


def float_approximations(site, variance, a, b):
    # At |z| >= 64 even the degree-eight correction rounds to zero in binary64.
    # Compare before converting the integer site to floating point.
    if site * site >= 64**2 * variance:
        return [0.0, 0.0, 0.0]
    z = site / math.sqrt(variance)
    factors = approximations(z, float(a), float(b), 1.0)
    half_density = math.exp(-z*z/4) / (2*math.pi)**0.25
    return [(factor * half_density) * half_density for factor in factors]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("n", type=int, help="positive even row index")
    ap.add_argument("--site", type=int, default=0, help="integer lattice site")
    ap.add_argument("--literal", action="store_true", help="use the two printed inclusive index ranges")
    ap.add_argument("--method", choices=["exact", "quadrature"], default="exact")
    ap.add_argument("--digits", type=int, default=45, help="working decimal precision for mpmath")
    args = ap.parse_args()
    n = args.n
    if n < 2 or n % 2:
        ap.error("n must be positive and even")
    if args.method == "exact" and n > 10:
        ap.error("exact convolution is provided through n=10; select --method quadrature for larger rows")
    if args.method == "quadrature" and not (15 <= args.digits <= 300 and n <= 256):
        ap.error("quadrature supports n up to 256 and 15 to 300 working decimal digits")
    counts = spectrum(n, args.literal)
    variance, a, b = parameters(counts)
    radius = sum(weight * count for weight, count in counts.items())
    outside = abs(args.site) > radius
    result = {
        "n": n, "indexing": "literal" if args.literal else "binomial",
        "terms": 2**n + (n-1 if args.literal else 0),
        "site": args.site, "support_radius": radius, "variance": str(variance),
        "method": args.method, "comparison_scale": "sigma * Pr(S = site)",
    }
    if outside or args.method == "exact":
        if outside:
            prob = Fraction(0)
            result.update(method="exact support", requested_method=args.method,
                          zero_by_support=True, numerical_mass_error="0")
        else:
            prob = exact_mass(counts, args.site)
        standardized = float(prob) * math.sqrt(variance)
        series = float_approximations(args.site, variance, a, b)
        result["comparison_precision"] = "binary64"
        result["exact_probability"] = str(prob)
        output = lambda v: format(v, ".16g")
    else:
        try:
            import mpmath as mp
        except ImportError:
            ap.error("quadrature requires mpmath")
        mp.mp.dps = args.digits
        rational = lambda q: mp.mpf(q.numerator) / q.denominator
        sigma = mp.sqrt(rational(variance))
        z = mp.mpf(args.site) / sigma
        series = approximations(z, rational(a), rational(b), mp.exp(-z*z/2)/mp.sqrt(2*mp.pi))
        end = min(mp.mpf(n), sigma * mp.pi)
        # Split the scaled integral to track oscillation at the requested site.
        pieces = max(1, int(mp.ceil(end / 2)), int(mp.ceil(abs(z)*end/mp.pi)))
        if pieces > 2000:
            ap.error("this site requires more than 2000 quadrature subintervals; use a nearer site")
        def integrand(u):
            if not u:
                return mp.mpf(1)
            angle = u / sigma
            value = mp.mpf(1)
            for k, count in counts.items():
                d = -4 * mp.sin(k * angle / 2)**2 / 3
                # log1p preserves small deviations from 1 at large row indices.
                if d > -1:
                    value *= mp.exp(count * mp.log1p(d))
                else:
                    value *= (1 + d)**count
            return mp.cos(z*u) * value
        points = [end * j / pieces for j in range(pieces + 1)]
        standardized = mp.quad(integrand, points) / mp.pi
        if end == sigma * mp.pi:
            tail = mp.mpf(0)
        else:
            # On [end/sigma,pi], cos(theta/2)^n decreases. The exact
            # full-frequency bound therefore controls the discarded integral.
            angle = end / sigma
            deficit = -mp.expm1(n * mp.log1p(-2*mp.sin(angle/4)**2))
            tail = sigma * mp.exp(-mp.mpf(2**n)*deficit/3)
        output = lambda v: mp.nstr(v, min(35, args.digits-4))
        result["working_decimal_digits"] = args.digits
        result["fourier_truncation_bound_approx"] = output(tail)
        result["quadrature_note"] = "The truncation bound controls omitted frequencies. The numerical quadrature has additional rounding and integration error."
    result["standardized_mass"] = output(standardized)
    for label, value in zip(("gaussian", "first_correction", "second_correction"), series):
        result[label] = {"approximation": output(value), "absolute_error": output(abs(standardized-value))}
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
