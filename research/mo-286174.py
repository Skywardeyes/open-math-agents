"""Compute Newman's martingale decomposition at one finite conditional law.

Each positional argument gives a terminal value and its conditional probability
as exact integers, decimals or fractions, for example 0:2/3 1:1/3.
"""
import argparse
from fractions import Fraction


def decompose(atoms, bound, bits):
    """Return the posterior means of the endpoint components and an error bound."""
    atoms = list(atoms)
    if bound <= 0:
        raise ValueError("the bound must be positive")
    if bits < 0:
        raise ValueError("the bit count must be nonnegative")
    if any(abs(value) > bound for value, _ in atoms):
        raise ValueError("a terminal value exceeds the given bound")
    if any(mass < 0 for _, mass in atoms) or sum(m for _, m in atoms) != 1:
        raise ValueError("probabilities must be nonnegative and sum to one")

    conditional_mean = sum(value * mass for value, mass in atoms)
    residues = [(Fraction(value + bound) / (2 * bound), mass) for value, mass in atoms]
    components = []
    approximation = Fraction(0)
    weight = Fraction(1)
    for _ in range(bits):
        weight /= 2
        mean = Fraction(0)
        next_residues = []
        for residue, mass in residues:
            doubled = 2 * residue
            upper = doubled >= 1
            mean += (bound if upper else -bound) * mass
            next_residues.append((doubled - int(upper), mass))
        residues = next_residues
        components.append(mean)
        approximation += weight * mean
    return conditional_mean, components, approximation, bound * weight


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bound", type=Fraction, default=Fraction(1))
    parser.add_argument("--bits", type=int, default=8)
    parser.add_argument("atoms", nargs="+", metavar="VALUE:PROBABILITY")
    args = parser.parse_args()
    try:
        atoms = []
        for pair in args.atoms:
            value, mass = pair.split(":")
            atoms.append((Fraction(value), Fraction(mass)))
        target, components, estimate, error = decompose(atoms, args.bound, args.bits)
    except (ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))
    print("Conditional terminal mean =", target)
    print("Endpoint-component means =", ", ".join(map(str, components)) or "(empty)")
    print("Weighted partial sum =", estimate)
    print("Absolute error =", abs(target - estimate))
    print("Guaranteed error bound =", error)


if __name__ == "__main__":
    main()
