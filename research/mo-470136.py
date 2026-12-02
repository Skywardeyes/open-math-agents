"""Evaluate the probability in MathOverflow 470136 using only the Python standard library."""

import argparse
import math
import random


def kernel(s, phase):
    radius = math.exp(-s)
    squared_norm_minus_one = radius * (2 * math.cos(phase) + radius)
    return 0.5 * math.log1p(max(0.0, squared_norm_minus_one))


def midpoint_probability(a, b, cutoff, panels):
    """Return the midpoint value and the analytic error bound before rounding."""
    t = b / a
    factor = 12.0 / math.pi**2 / a / a
    if b == 0:
        return (1.0 / a) / a, 0.0
    width = cutoff / panels
    if not math.isfinite(t * cutoff):
        raise ValueError("The phase at the cutoff exceeds the floating-point range.")
    terms = (kernel(s, t * s) for s in ((j + 0.5) * width for j in range(panels)))
    estimate = factor * (width * math.fsum(terms))
    error_bound = factor * (math.exp(-cutoff) + 0.5 * width * math.hypot(1.0, t))
    return estimate, error_bound


def circle_simulation(a, b, samples, seed):
    """Draw the vertices directly and test the complex-power inequality by side ratios."""
    generator = random.Random(seed)
    passed = 0
    for _ in range(samples):
        # Rotation invariance puts one vertex at 0. The other two remain iid uniform.
        angle1, angle2 = (math.tau * generator.random() for _ in range(2))
        x, y, z = sorted(abs(math.sin(angle / 2)) for angle in (angle1, angle2, angle2 - angle1))
        if x == 0:
            # If vertices coincide, the two remaining chords have equal lengths.
            passed += 1
            continue
        # Divide the complex sum by z^a and remove the common phase of y.
        log_x, log_y, log_z = map(math.log, (x, y, z))
        x_weight = math.exp(a * (log_x - log_z))
        y_weight = math.exp(a * (log_y - log_z))
        phase = b * (log_x - log_y)
        real = x_weight * math.cos(phase) + y_weight
        imag = x_weight * math.sin(phase)
        passed += math.hypot(real, imag) >= 1.0
    estimate = passed / samples
    return estimate, math.sqrt(estimate * (1.0 - estimate) / samples)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("a", type=float, help="real part of the exponent, at least 1")
    parser.add_argument("b", type=float, help="imaginary part of the exponent, nonnegative")
    parser.add_argument("--cutoff", type=float, default=32.0, help="upper integration limit")
    parser.add_argument("--panels", type=int, default=262144, help="number of midpoint panels")
    parser.add_argument("--simulate", type=int, default=0, metavar="N", help="also sample N triangles")
    parser.add_argument("--seed", type=int, default=470136, help="seed for the simulation")
    args = parser.parse_args()
    if not (math.isfinite(args.a) and args.a >= 1 and math.isfinite(args.b) and args.b >= 0):
        parser.error("a and b must be finite, with a >= 1 and b >= 0")
    if not (math.isfinite(args.cutoff) and args.cutoff > 0 and args.panels > 0 and args.simulate >= 0):
        parser.error("cutoff and panels must be positive and simulate must be nonnegative")
    try:
        value, error = midpoint_probability(args.a, args.b, args.cutoff, args.panels)
        print(f"Probability estimate          {value:.12g}")
        print(f"Quadrature bound (no rounding) {error:.5g}")
        print(f"High-frequency limit          {7.0 / 18.0 / args.a / args.a:.12g}")
        if args.simulate:
            simulated, standard_error = circle_simulation(args.a, args.b, args.simulate, args.seed)
            print(f"Direct-circle simulation      {simulated:.8g} (standard error {standard_error:.3g})")
    except (ValueError, OverflowError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
