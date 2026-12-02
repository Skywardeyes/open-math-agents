"""Finite-stage certificates for the two-ball counterexample.

The program numbers and bounded evaluator use the mathematical conventions of
Mathlib's Nat.Partrec.Code and Data.Nat.Pairing. The implementation uses an
explicit stack. All reported scales are exact dyadics in symbolic notation.
"""
import argparse
import math


def pair(a, b):
    if a < b:
        return b * b + a
    return a * a + a + b


def unpair(value):
    side = math.isqrt(value)
    offset = value - side * side
    if offset < side:
        return offset, side
    return side, offset - side


def eval_at(stage, program, argument=0):
    """Evaluate Mathlib's bounded partial-recursive code, or return None."""
    if min(stage, program, argument) < 0:
        raise ValueError("stage, program and argument must be natural numbers")
    jobs = [("eval", stage, program, argument)]
    values = []
    while jobs:
        op, *args = jobs.pop()
        if op == "pair":
            right = values.pop()
            values.append(pair(values.pop(), right))
        elif op == "compose":
            budget, outer = args
            jobs.append(("eval", budget, outer, values.pop()))
        elif op == "step":
            budget, step_program, base, previous = args
            new_input = pair(base, pair(previous, values.pop()))
            jobs.append(("eval", budget, step_program, new_input))
        elif op == "search":
            budget, code, base, counter = args
            if values.pop() == 0:
                values.append(counter)
            else:
                jobs.append(("eval", budget - 1, code, pair(base, counter + 1)))
        else:
            budget, code, n = args
            if n >= budget:
                return None
            if code == 0:
                values.append(0)
            elif code == 1:
                values.append(n + 1)
            elif code in (2, 3):
                values.append(unpair(n)[code - 2])
            else:
                payload, tag = divmod(code - 4, 4)
                if tag == 3:
                    base, counter = unpair(n)
                    jobs.append(("search", budget, code, base, counter))
                    jobs.append(("eval", budget, payload, n))
                else:
                    left, right = unpair(payload)
                    if tag == 0:
                        jobs.append(("pair",))
                        jobs.append(("eval", budget, right, n))
                        jobs.append(("eval", budget, left, n))
                    elif tag == 2:
                        jobs.append(("compose", budget, left))
                        jobs.append(("eval", budget, right, n))
                    else:
                        base, counter = unpair(n)
                        if counter == 0:
                            jobs.append(("eval", budget, left, base))
                        else:
                            jobs.append(("step", budget, right, base, counter - 1))
                            jobs.append(("eval", budget - 1, code, pair(base, counter - 1)))
    return values.pop()


def first_seen(program, stages):
    """Return the first successful stage strictly below stages, if one exists."""
    if min(program, stages) < 0:
        raise ValueError("program and stages must be natural numbers")
    if stages == 0 or eval_at(stages - 1, program) is None:
        return None
    low, high = 0, stages - 1
    while low < high:
        mid = (low + high) // 2
        if eval_at(mid, program) is None:
            low = mid + 1
        else:
            high = mid
    return low


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("program", type=int, help="Mathlib program index e")
    parser.add_argument("--stages", type=int, default=16, help="test 0 through T-1")
    opts = parser.parse_args()
    try:
        first = first_seen(opts.program, opts.stages)
    except ValueError as exc:
        parser.error(str(exc))
    e = opts.program
    width_exponent = e + 3
    amplitude_exponent = (e + 1)**2 + 8 + (opts.stages if first is None else first)
    excess_exponent = amplitude_exponent + 2 * width_exponent
    print(f"Test interval [3w, 6w], w = 2^-{width_exponent}")
    if first is None:
        print(f"No halt detected at any stage below {opts.stages}.")
        print(f"Amplitude between 0 and 2^-{amplitude_exponent} inclusive.")
        print(f"Unscaled moment excess between 0 and 2^-{excess_exponent - 3} inclusive.")
        print("Ball inclusion is unresolved by this finite observation.")
    else:
        print(f"First successful stage = {first}.")
        print(f"Amplitude = 2^-{amplitude_exponent}.")
        print(f"Unscaled moment excess between 2^-{excess_exponent}/384 and 2^-{excess_exponent - 3}.")
        print("The target ball contains points outside both covering balls.")


if __name__ == "__main__":
    main()
