"""Evaluate the forward real solution of MathOverflow 287195. Requires mpmath."""

import argparse
import json
import math
from decimal import Decimal, InvalidOperation
from fractions import Fraction

try:
    import mpmath as mp
except ImportError:
    raise SystemExit("Install the numerical dependency with: python -m pip install mpmath")


def decimal_number(text):
    try:
        value = Decimal(text)
        if not value.is_finite():
            raise ValueError
        return Fraction(value)
    except (InvalidOperation, ValueError, ZeroDivisionError, OverflowError):
        raise argparse.ArgumentTypeError("expected a finite decimal number") from None


def real(value):
    return mp.mpf(value.numerator)/value.denominator


def exp_integral(exponent, u):
    """Integral of exp(exponent*v) from zero to u, including a zero exponent."""
    return u if exponent == 0 else mp.expm1(exponent*u)/exponent


def rational_sqrt(value):
    m = math.isqrt(value.numerator)
    n = math.isqrt(value.denominator)
    if m*m == value.numerator and n*n == value.denominator:
        return Fraction(m, n)
    return None


def pole_status(c, eps, ratio, t, u):
    """Compare with the first zero in log time, before evaluating any branch."""
    delta = 1+4*c
    exact_side = None
    if delta > 0:
        if ratio >= -Fraction(1, 2) or ratio*(ratio+1) <= c:
            return "ok", None
        root = mp.sqrt(real(delta))
        # exp(root*pole_u) = 1 + 2*root/(-2*ratio-1-root).
        # Rationalize the denominator when ratio is near the lower root.
        gap = real(4*(ratio*(ratio+1)-c))/(-2*real(ratio)-1+root)
        pole_u = mp.log1p(2*root/gap)/root
        delta_root = rational_sqrt(delta)
        if delta_root and max(delta_root.numerator,delta_root.denominator) <= 256:
            edge = 1+t/eps
            target = (-2*ratio-1+delta_root)/(-2*ratio-1-delta_root)
            diff = edge**delta_root.numerator-target**delta_root.denominator
            exact_side = (diff > 0)-(diff < 0)
    elif delta == 0:
        shift = ratio+Fraction(1,2)
        if shift >= 0:
            return "ok", None
        pole_u = -1/real(shift)
    else:
        nu = mp.sqrt(real(-delta))/2
        shift = real(ratio+Fraction(1,2))/nu
        pole_u = mp.atan2(1,-shift)/nu
    pole_t = real(eps)*mp.expm1(pole_u)
    if exact_side is None:
        gap = u-pole_u
        if abs(gap) <= 32*mp.eps*max(abs(u),abs(pole_u)):
            return "unresolved_near_first_pole", pole_t
        exact_side = 1 if gap > 0 else -1
    return ("at_or_beyond_first_pole" if exact_side >= 0 else "ok"), pole_t


def evaluate_once(c, eps, x0, y0, z0, d, t):
    ratio = x0/eps
    u = mp.log1p(real(t/eps))
    status, pole = pole_status(c,eps,ratio,t,u)
    delta = 1+4*c
    regime = "distinct_real" if delta>0 else "repeated" if delta==0 else "oscillatory"
    if status != "ok":
        return regime,status,pole,None
    if t == 0:
        return regime,status,pole,tuple(map(real,(x0,y0,z0)))
    if delta > 0:
        root = mp.sqrt(real(delta))
        p, q = 2*real(c)/(1+root), -(1+root)/2
        if ratio*(ratio+1)==c:
            a, b = ((mp.mpf(0),mp.mpf(1)) if ratio < -Fraction(1,2)
                    else (mp.mpf(1),mp.mpf(0)))
        else:
            # A+B=1. Compute the smaller coefficient using the product of root gaps.
            r = real(ratio)
            product = real(ratio*(ratio+1)-c)
            if ratio >= -Fraction(1,2):
                b = -product/((r-q)*root)
                a = 1-b
            else:
                a = product/((r-p)*root)
                b = 1-a
        left, right = a*mp.exp(p*u), b*mp.exp(q*u)
        w, derivative = left+right, p*left+q*right
        energy = (a*a*exp_integral(2*p-1,u)+2*a*b*exp_integral(-2,u)
                  + b*b*exp_integral(2*q-1,u)) if y0 else 0
    elif delta == 0:
        shift = real(ratio+Fraction(1,2))
        factor = 1+shift*u
        decay = mp.exp(-u/2)
        w, derivative = decay*factor, decay*(shift-factor/2)
        def primitive(f):
            return f*f/2+shift*f/2+shift*shift/4
        energy = primitive(1)-mp.exp(-2*u)*primitive(factor) if y0 else 0
    else:
        nu = mp.sqrt(real(-delta))/2
        shift = real(ratio+Fraction(1,2))/nu
        sin_u, cos_u = mp.sin(nu*u), mp.cos(nu*u)
        factor = cos_u+shift*sin_u
        decay = mp.exp(-u/2)
        w = decay*factor
        derivative = decay*(nu*(-sin_u+shift*cos_u)-factor/2)
        joint = exp_integral(mp.mpc(-2,2*nu),u)
        energy = ((1+shift**2)*exp_integral(-2,u)/2
                  +(1-shift**2)*joint.real/2+shift*joint.imag) if y0 else 0
    if w <= 0 or (y0 and energy <= 0):
        return regime,"insufficient_working_precision",pole,None
    return regime,status,pole,(real(t+eps)*derivative/w,real(y0)*w,
                               real(z0+d*t)-real(y0*y0/eps)*energy)


def evaluate(c, eps, x0, y0, z0, d, t, digits):
    if eps <= 0 or t < 0:
        raise ValueError("epsilon must be positive and time must be nonnegative")
    if not 8 <= digits <= 1000:
        raise ValueError("digits must be between 8 and 1000")
    previous = None
    for guard in (20,45,95,205,425,865):
        with mp.workdps(digits+guard):
            regime,status,pole,state = evaluate_once(c,eps,x0,y0,z0,d,t)
            info = {"regime":regime,"status":status,
                    "first_pole_time":None if pole is None else mp.nstr(pole,digits)}
            if status == "at_or_beyond_first_pole":
                return info
            if status != "ok":
                previous = None
                continue
            if previous is not None and all(abs(a-b)<=mp.power(10,-digits-2)*max(mp.mpf(1),abs(b))
                                            for a,b in zip(state,previous)):
                info.update({key:mp.nstr(value,digits) for key,value in zip(("x","y","z"),state)})
                return info
            previous = state
    return {"regime":regime,"status":"insufficient_working_precision"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("c","epsilon","x0","y0","z0","d","t"):
        parser.add_argument("--"+name,type=decimal_number,required=True)
    parser.add_argument("--digits",type=int,default=30,
                        help="output digits with an absolute tolerance near zero (default 30)")
    args = parser.parse_args()
    try:
        result = evaluate(args.c,args.epsilon,args.x0,args.y0,args.z0,args.d,args.t,args.digits)
    except ValueError as error:
        parser.error(str(error))
    print(json.dumps(result,sort_keys=True))
    return 0 if result["status"]=="ok" else 2


if __name__=="__main__":
    raise SystemExit(main())
