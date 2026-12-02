"""Exact cubic Pisot counts and certified fixed-degree limiting probabilities.

Examples:
  python mo-482736.py cubic 10
  python mo-482736.py bound 10
  python mo-482736.py density 3 --mesh 16

The density calculation uses mesh**(degree - 1) boxes and rational arithmetic.
"""
import argparse
from fractions import Fraction
from itertools import product
from math import comb, prod


def cubic_count(height):
    if height < 0:
        raise ValueError("height must be nonnegative")
    count = height * (7 * height * height + 6 * height + 11) // 6
    return count, Fraction(count, (2 * height + 1) ** 3)


def multiply_intervals(x, y):
    values = [a * b for a in x for b in y]
    return min(values), max(values)


def absolute_bounds(interval):
    left, right = interval
    small = 0 if left <= 0 <= right else min(abs(left), abs(right))
    return small, max(abs(left), abs(right))


def schur_box(parameters):
    """Intervals enclosing the lower coefficients of a monic stable polynomial."""
    coefficients = []
    for parameter in parameters:
        new = [parameter]
        for direct, reflected in zip(coefficients, reversed(coefficients)):
            left, right = multiply_intervals(parameter, reflected)
            new.append((direct[0] + left, direct[1] + right))
        coefficients = new
    return coefficients


def jacobian_integral(step, left, right):
    # (1-t*t)**m times either 1 or (1+t).
    m, odd = divmod(step - 1, 2)
    value = Fraction(0)
    for j in range(m + 1):
        coefficient = (-1) ** j * comb(m, j)
        power = 2 * j + 1
        term = (right**power - left**power) / power
        if odd:
            term += (right**(power+1) - left**(power+1)) / (power+1)
        value += coefficient * term
    return value


def upper_bound(degree):
    """The whole monic stable-region volume divided by 2**degree * degree."""
    if degree < 1:
        raise ValueError("degree must be positive")
    volume = prod(jacobian_integral(i, Fraction(-1), Fraction(1))
                  for i in range(1, degree))
    return Fraction(volume, 2**degree * degree)


def density_interval(degree, mesh):
    if degree < 1 or mesh < 1:
        raise ValueError("degree and mesh must be positive")
    d = degree - 1
    edges = [Fraction(2 * i - mesh, mesh) for i in range(mesh + 1)]
    intervals = list(zip(edges, edges[1:]))
    masses = [[jacobian_integral(i, a, b) for a, b in intervals]
              for i in range(1, degree)]
    lower = upper = Fraction(0)
    for cell in product(range(mesh), repeat=d):
        coefficients = schur_box([intervals[j] for j in cell])
        norms = [absolute_bounds(c) for c in coefficients]
        min_norm = max([1] + [low for low, _ in norms])
        max_norm = max([1] + [high for _, high in norms])
        mass = Fraction(prod(masses[i][j] for i, j in enumerate(cell)))
        lower += mass / max_norm**degree
        upper += mass / min_norm**degree
    normalization = 2**degree * degree
    return lower / normalization, upper / normalization


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="mode", required=True)
    cubic = commands.add_parser("cubic", help="finite signed integer box in degree three")
    cubic.add_argument("height", type=int)
    bound = commands.add_parser("bound", help="simple exact upper bound on limiting density")
    bound.add_argument("degree", type=int)
    density = commands.add_parser("density", help="certified interval for the limiting density")
    density.add_argument("degree", type=int)
    density.add_argument("--mesh", type=int, default=4, help="subintervals per parameter")
    args = parser.parse_args()
    try:
        if args.mode == "cubic":
            count, probability = cubic_count(args.height)
            print(f"count = {count}")
            print(f"finite-box probability = {probability}")
        elif args.mode == "bound":
            print(f"limiting density <= {upper_bound(args.degree)}")
        else:
            lower, upper = density_interval(args.degree, args.mesh)
            print(f"certified interval = [{lower}, {upper}]")
            print(f"decimal approximations = [{float(lower):.10g}, {float(upper):.10g}]")
    except ValueError as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
