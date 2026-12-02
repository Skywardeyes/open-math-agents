"""Exact coefficients and rational enclosures for Fretwell's two half-line sums.

python mo-365121.py coeff 2 --phase even --model posted
python mo-365121.py coeff 2 --phase even --model journal
python mo-365121.py value 1/8 1 --phase odd --pairs 12
"""
import argparse
from collections import defaultdict
from fractions import Fraction


def coefficients(n, odd, journal):
    """Return the coefficient of q**n as a polynomial in t."""
    # A hole prepays its obligatory right neighbour's energy.
    layer = {(True, False, 0, 0): 1}
    cutoff = 2*n + 2
    for site in range(1, cutoff+1):
        ground = site % 2 == int(odd)
        next_layer = defaultdict(int)
        for (previous, last_hole, energy, half_marks), count in layer.items():
            for occupied in (False, True):
                if not (occupied or previous):
                    continue
                hole = ground and not occupied
                appearance = occupied and not ground
                start = energy + int(hole) + site*int(appearance and not last_hole)
                marks = half_marks + int(appearance) + (-1 if journal else 1)*int(hole)
                stop = n+1 if occupied else min(start+1, n+1)
                for amount in range(start, stop, site):
                    next_layer[occupied, hole, amount, marks] += count
        layer = next_layer
    next_positive = (cutoff+1) % 2 == int(odd)
    result = defaultdict(int)
    for (occupied, _, energy, half_marks), count in layer.items():
        if energy == n and (occupied or next_positive):
            result[2*half_marks] += count
    return sorted(result.items())


def posted_prefix(q, t, odd, pairs):
    """Mass of all sequences frozen to their background after the last pair."""
    u = t**2
    positive = Fraction(1) if odd else u*q/(1-q)
    total = positive if odd else 1+positive
    for j in range(pairs):
        r = 2*j+(1 if odd else 2)
        s = r+1
        c = 1/(1-q**r)
        a = u*q**s/(1-q**s)
        v = u**2*q/(1-q**s)
        total, positive = c*(1+a)*total+v*positive, c*a*total+v*positive
    return total


def unit_majorant(rho):
    """Upper bound for either unit-activity sum by the reciprocal Euler product squared."""
    factor = rho
    partial = Fraction(1)
    while factor/(1-rho) >= Fraction(1, 2):
        partial *= 1-factor
        factor *= rho
    # The product of remaining (1-x) factors is at least one minus their sum.
    return 1/(partial*(1-factor/(1-rho)))**2


def posted_bounds(q, t, odd, pairs):
    if not 0 < q < 1 or t < 1 or pairs < 0:
        raise ValueError("value requires 0 < q < 1, t >= 1 and pairs >= 0")
    scale = q*t**4
    if scale >= 1:
        return None
    rho = (1+scale)/2
    lower = posted_prefix(q, t, odd, pairs)
    last = 2*pairs+(0 if odd else 1)
    min_omitted_energy = (last+2)//2
    error = (scale/rho)**min_omitted_energy*unit_majorant(rho)
    return lower, lower+error


def polynomial_text(terms):
    def monomial(degree, count):
        if not degree:
            return str(count)
        power = "t" if degree == 1 else f"t^{degree}"
        return power if count == 1 else f"{count}*{power}"
    return " + ".join(monomial(degree, count) for degree, count in terms) or "0"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    modes = parser.add_subparsers(dest="mode", required=True)
    coeff = modes.add_parser("coeff", help="exact activity polynomial at a given q-degree")
    coeff.add_argument("degree", type=int)
    coeff.add_argument("--model", choices=["posted", "journal"], default="posted")
    value = modes.add_parser("value", help="rational enclosure for the sum with the posted sign")
    value.add_argument("q", type=Fraction)
    value.add_argument("t", type=Fraction)
    value.add_argument("--pairs", type=int, default=12)
    for sub in (coeff, value):
        sub.add_argument("--phase", choices=["even", "odd"], required=True)
    args = parser.parse_args()
    odd = args.phase == "odd"
    if args.mode == "coeff":
        if args.degree < 0:
            parser.error("degree must be nonnegative")
        print(polynomial_text(coefficients(args.degree, odd, args.model == "journal")))
        return
    try:
        bounds = posted_bounds(args.q, args.t, odd, args.pairs)
    except ValueError as error:
        parser.error(str(error))
    if bounds is None:
        print("Diverges: q*t^4 >= 1.")
    else:
        print("lower =", bounds[0])
        print("upper =", bounds[1])


if __name__ == "__main__":
    main()

