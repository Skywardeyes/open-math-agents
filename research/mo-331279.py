"""Find an exact minimizing Young diagram with a prescribed area in a rectangle.

Run: python mo-331279.py HEIGHT WIDTH AREA
In the MathOverflow question, HEIGHT = k, WIDTH = a and AREA = n - a.
The output gives the nonempty rows in decreasing (length, multiplicity) pairs.
"""
from argparse import ArgumentParser
from itertools import combinations, groupby
from math import comb


def row_lengths(profile):
    """Nondecreasing row lengths for a profile of column-height multiplicities."""
    total = 0
    rows = []
    for count in reversed(profile[1:]):
        total += count
        rows.append(total)
    return rows


def count_subshapes(rows):
    """Inclusion-exclusion on strict descents in the bounding rectangle."""
    size = len(rows)
    suffix_counts = [0] * size + [1]
    for start in range(size - 1, -1, -1):
        choices = rows[start] + 1
        count = 0
        for block_size in range(1, min(choices, size - start) + 1):
            term = comb(choices, block_size) * suffix_counts[start + block_size]
            count += term if block_size % 2 else -term
        suffix_counts[start] = count
    return suffix_counts[0]


def distinct_subset_sums(support):
    """Test injectivity of the pair (subset cardinality, sum of its heights)."""
    seen = {(0, 0)}
    for height in support:
        shifted = {(size + 1, area + height) for size, area in seen}
        if not seen.isdisjoint(shifted):
            return False
        seen.update(shifted)
    return True


def residual_counts(large, mass, area, minimum):
    """Recover the remaining zero, one or two multiplicities from two equations."""
    if not large:
        return () if mass == area == 0 else None
    if len(large) == 1:
        return (mass,) if mass >= minimum and large[0] * mass == area else None
    low, high = large
    n_high, remainder = divmod(area - low * mass, high - low)
    n_low = mass - n_high
    if remainder or min(n_low, n_high) < minimum:
        return None
    return n_low, n_high


def profiles_on_support(height, width, area, support, large):
    small = [i for i in support if i not in large]
    profile = [0] * (height + 1)

    def fill(index, mass_left, area_left):
        if index == len(small):
            counts = residual_counts(large, mass_left, area_left, height)
            if counts is not None:
                for i, count in zip(large, counts):
                    profile[i] = count
                yield tuple(profile)
            return
        i = small[index]
        available = mass_left - len(large) * height - (len(small) - index - 1)
        maximum = min(height - 1, available)
        if i:
            maximum = min(maximum, area_left // i)
        for count in range(1, maximum + 1):
            profile[i] = count
            yield from fill(index + 1, mass_left - count, area_left - i * count)

    yield from fill(0, width, area)


def candidate_profiles(height, width, area):
    for size in range(min(height + 1, width) + 1):
        if 2**size > (size + 1) * (height * size + 1):
            continue
        for support in combinations(range(height + 1), size):
            if not distinct_subset_sums(support):
                continue
            for n_large in range(min(2, size) + 1):
                for large in combinations(support, n_large):
                    yield from profiles_on_support(height, width, area, support, large)


def minimize(height, width, area):
    if min(height, width, area) < 0 or area > height * width:
        raise ValueError("The area must fit inside a nonnegative rectangle")
    if area == 0:
        return 1, [], 1
    short, long = sorted((height, width))
    best_count = None
    best_profile = None
    tested = 0
    for profile in candidate_profiles(short, long, area):
        score = count_subshapes(row_lengths(profile))
        tested += 1
        if best_count is None or score < best_count:
            best_count, best_profile = score, profile
    if best_profile is None:
        raise ArithmeticError("No candidate for a feasible rectangle")
    if height <= width:
        rows = reversed(row_lengths(best_profile))
        shape = [(length, sum(1 for _ in group)) for length, group in groupby(rows) if length]
    else:
        shape = [(i, best_profile[i]) for i in range(short, 0, -1) if best_profile[i]]
    return best_count, shape, tested


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("height", type=int)
    parser.add_argument("width", type=int)
    parser.add_argument("area", type=int)
    args = parser.parse_args()
    try:
        minimum, shape, tested = minimize(args.height, args.width, args.area)
    except ValueError as error:
        parser.error(str(error))
    print(f"minimum = {minimum}")
    print(f"rows (length, multiplicity) = {shape}")
    print(f"candidates tested = {tested}")
