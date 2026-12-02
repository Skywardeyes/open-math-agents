"""Exact cartel probabilities for independent uniform points on a real interval.

Use: python mo-488583.py 8 2

The reciprocal event allows outsiders to point into the clique. The isolated
event requires a component of the undirected, symmetrized nearest-neighbor graph.
Calculations use the standard library and exact fractions. Inclusion-exclusion
and simplex subdivision can be expensive; this is a small-sample reference.
"""
import argparse
from fractions import Fraction
from itertools import combinations


def block_conditions(n, k, start, isolated):
    """Each returned tuple represents a linear form in the n-1 internal gaps."""
    stop = start + k
    conditions = []

    def require_larger(gap, first, last):
        values = [0] * (n - 1)
        values[gap] = 1
        for j in range(first, last):
            values[j] -= 1
        conditions.append(tuple(values))

    if start:
        require_larger(start - 1, start, stop)
        if isolated:
            if start < k + 1:
                return None
            require_larger(start - 1, start - k - 1, start - 1)
    if stop < n - 1:
        require_larger(stop, start, stop)
        if isolated:
            if n - stop - 1 < k + 1:
                return None
            require_larger(stop, stop + 1, stop + 1 + k)
    return conditions


def simplex_mass(conditions):
    """Uniform simplex probability that all listed homogeneous forms are positive."""
    if not conditions:
        return Fraction(1)
    forms = tuple(dict.fromkeys(conditions))
    # Normalizing just the active independent exponential gaps again gives a
    # uniform simplex. A vertex stores all the linear forms evaluated there.
    vertices = tuple(row for row in zip(*forms) if any(row))
    if not vertices:
        return Fraction(0)
    stack = [(vertices, 0, Fraction(1))]
    answer = Fraction(0)
    while stack:
        simplex, plane, mass = stack.pop()
        if plane == len(forms):
            answer += mass
            continue
        signs = [v[plane] for v in simplex]
        if max(signs) <= 0:
            continue
        if min(signs) >= 0:
            stack.append((simplex, plane + 1, mass))
            continue
        i = next(j for j, value in enumerate(signs) if value > 0)
        j = next(j for j, value in enumerate(signs) if value < 0)
        # wall = alpha * positive_vertex + (1-alpha) * negative_vertex.
        # Replacing either vertex by wall scales this simplex volume by that
        # vertex's barycentric coefficient. The two interiors are disjoint.
        alpha = Fraction(-signs[j], signs[i] - signs[j])
        beta = 1 - alpha
        wall = tuple(alpha * x + beta * y for x, y in zip(simplex[i], simplex[j]))
        stack.append((simplex[:i] + (wall,) + simplex[i+1:], plane, mass * alpha))
        stack.append((simplex[:j] + (wall,) + simplex[j+1:], plane, mass * beta))
    return answer


def probability(n, k, *, isolated):
    """Probability of at least one (k+1)-clique of the specified type."""
    if n < 0 or k < 0:
        raise ValueError("n and k must be nonnegative integers")
    if k >= n:
        return Fraction(0)
    if k == 0 or n == k + 1 or (k == 1 and not isolated):
        return Fraction(1)
    width = k + 1
    events = [block_conditions(n, k, first, isolated) for first in range(n - k)]
    total = Fraction(0)
    for count in range(1, n // width + 1):
        subtotal = Fraction(0)
        # Distinct cartel blocks cannot overlap. Subtracting i*k from their
        # successive starts converts disjoint starts to ordinary combinations.
        for compressed in combinations(range(n - k - (count - 1) * k), count):
            blocks = [events[start + i * k] for i, start in enumerate(compressed)]
            if all(block is not None for block in blocks):
                subtotal += simplex_mass([form for block in blocks for form in block])
        total += subtotal if count % 2 else -subtotal
    return total


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="sample size")
    parser.add_argument("k", type=int, help="neighbors chosen per observation")
    parser.add_argument("--mode", choices=["both", "reciprocal", "isolated"], default="both")
    args = parser.parse_args()
    for name in ("reciprocal", "isolated"):
        if args.mode in ("both", name):
            print(name, probability(args.n, args.k, isolated=(name == "isolated")))
