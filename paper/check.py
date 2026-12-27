"""Check the algebra printed in proof.tex using exact symbolic arithmetic.

This script supplements the Lean proof. It checks identities and formal series,
not the analytic justification for Taylor remainders or the inequality itself.
"""
from math import factorial

from sympy import Rational as R, cancel, diff, exp, log, series, symbols

w, c = symbols("w c")


def check(lhs, rhs):
    error = cancel(lhs - rhs)
    if error != 0:
        raise ArithmeticError(error)


def taylor(x, n):
    return sum(x**j / factorial(j) for j in range(n + 1))


def ell(x):
    return 3*x**2 / (6 + 5*x)


def m(x):
    return x**2 - ell(x)


def phi(x):
    return x - 2*log(1 + x)


def forward():
    D, B = 4*w**2 + 7*w + 6, w**2 + 4*w + 6
    p, b = (4*w**2 + 6*w)/D, (6 - 2*w)/B
    d = 6*b + 5*p
    check((30*b + 7*p)*B*D/2, 14*w**4 - 43*w**3 + 318*w**2 + 576*w + 540)
    coefs = (34992, 373248, 1595052, 3689064, 5408748, 5301477,
             3504378, 1498760, 379072, 47552, 4608)
    C = sum(v*w**j for j, v in enumerate(coefs))
    check((b*d + 3*p**2)*taylor(p, 3) - d, 2*w**4*C/(3*B**2*D**5))
    check(diff(w + log(1 + ell(w)) - phi(-p), w),
          w**3*(240*w**5 + 2728*w**4 + 8931*w**3 + 15564*w**2 + 14868*w + 6480)
          / ((w+6)*(5*w+6)*(3*w**2+5*w+6)*D**2))


def reverse():
    r = w + w**2/2 - w**3/12
    y = r / (1 + w + w**2/2)
    check(1 + m(w) - (4+w**2)/(4-w**2),
          w**3*(10-3*w-5*w**2)/((4-w**2)*(6+5*w)))
    C1 = 15*w**6 - 223*w**5 - 348*w**4 + 3684*w**3 + 15288*w**2 + 20736*w + 9648
    C2 = 25*w**6 - 205*w**5 - 307*w**4 + 2710*w**3 + 4888*w**2 + 1908*w + 384
    check((r-w)*(6+5*y) - y**2*(3+5*y), w**4*C1/(216*(w**2+2*w+2)**3))
    den = (5*w+6)*(5*w**3+3*w**2+5*w+6)
    check(diff(w + phi(r) - log(1 + m(w)), w),
          w**3*C2/(4*den*(12+12*w+6*w**2-w**3)))
    check(diff(w - log(1 + m(w)), w), ((10*w**2-w-12)**2 + 9*w*(8-w))/(4*den))
    check(diff(w + phi(w) - w**2/2, w), -w*(w-1)/(1+w))
    check(diff(w + phi(w) - log(1 + w**2), w), 2*w**2*(w-1)/((1+w)*(1+w**2)))
    for n, x, value, bound in [
        (5, R(5, 3), R(7663, 1458), 4*(1 + m(R(2, 3)))),
        (4, R(24, 25), R(1017049, 390625), R(13, 5)),
        (7, R(16, 5), R(197856517, 8203125), R(13, 5)**2 * (1 + R(8, 5)**2)),
    ]:
        check(taylor(x, n), value)
        if not value > bound:
            raise ArithmeticError((value, bound))


def corollaries():
    k = R(5, 2)*log(1 + w/3) - 2*log(1 + w/6)
    check(diff(k, w), (w + 18)/(2*(w + 3)*(w + 6)))
    check(diff(w/(1 + w**2/3)**R(1, 4), w), (1 + w**2/6)/(1 + w**2/3)**R(5, 4))
    for h, sign in [(ell(w), -1), (m(w), 1)]:
        check(series(log(1+h), w, 0, 4).removeO(), w**2/2 + sign*5*w**3/12)
    # w is positive, so sign(u) and sign(v) are known for small w.
    for sign in (-1, 1):
        u, v = sign*w, -sign*w + w**2/2
        rhs = exp((u*exp(v) - v)/2)-1
        lhs = (u-v)/2 - (u**3-v**3)/24 - c*sign*(u**4+v**4)/16
        check(series(rhs-lhs, w, 0, 5).removeO(), w**4*(R(5, 96) + sign*c/8))


if __name__ == "__main__":
    for test in [forward, reverse, corollaries]:
        test()
        print(f"{test.__name__} passed")
