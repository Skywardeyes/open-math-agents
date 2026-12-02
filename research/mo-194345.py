"""Exact labelled-graph census for Brendan McKay's MathOverflow question 194345."""

from argparse import ArgumentParser
from collections import Counter
from functools import cache


def census(n):
    """Return counts keyed by (edges, zero-, one-, two-, three-edge triples)."""
    if n < 0:
        raise ValueError("the number of vertices must be nonnegative")
    anchor_limit = max(0, n.bit_length() - 1)

    def normalize(rows, m):
        if m <= 1 or not rows:
            return tuple(sorted(rows))
        b = min(len(rows), anchor_limit)
        c = min(m - 1, anchor_limit)
        # Keep the next vertex (bit zero) and the c anchor columns fixed.
        rows = sorted(rows)
        mask = (1 << c) - 1
        ordered = rows[:b] + sorted(rows[b:], key=lambda row: (row >> 1) & mask)
        fixed = list(range(c + 1))
        free = sorted(range(c + 1, m), key=lambda j: tuple((row >> j) & 1 for row in ordered[:b]))
        return tuple(sum(((row >> j) & 1) << k for k, j in enumerate(fixed + free)) for row in ordered)

    @cache
    def solve(m, rows):
        if m == 0:
            return Counter({(0, 0, 0, 0, 0): 1})
        s = m - 1
        mask = (1 << s) - 1
        tails = tuple(row >> 1 for row in rows)
        result = Counter()
        for outgoing in range(1 << s):
            weight = [outgoing.bit_count(), 0, 0, 0, 0]
            for row, tail in zip(rows, tails):
                both = (tail & outgoing).bit_count()
                one = (tail ^ outgoing).bit_count()
                neither = (mask & ~(tail | outgoing)).bit_count()
                offset = 1 + (row & 1)
                weight[offset] += neither
                weight[offset + 1] += one
                weight[offset + 2] += both
            child = normalize((outgoing,) + tails, s)
            for profile, count in solve(s, child).items():
                result[tuple(a + b for a, b in zip(profile, weight))] += count
        return result

    return solve(n, ())


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="number of labelled vertices")
    parser.add_argument("--count", type=int, nargs=2, metavar=("EDGES", "ODD_TRIPLES"),
                        help="print a single G(n,e,t) entry")
    args = parser.parse_args()
    if args.n < 0:
        parser.error("n must be nonnegative")
    table = census(args.n)
    if args.count is not None:
        e, t = args.count
        print(sum(count for (m, _, one, _, three), count in table.items() if m == e and one + three == t))
        return
    print("edges,t0,t1,t2,t3,count")
    for profile, count in sorted(table.items()):
        print(*profile, count, sep=",")


if __name__ == "__main__":
    main()
