"""Exact sign certificate for elliptic-curve newforms of conductor N <= 36.

Let q = exp(-2*pi*t/sqrt(N)), t >= 1. By Hasse and the local Euler
factors, a(1)=1, |a(n)| <= d(n)*sqrt(n) <= 2*n. For p=2,3 the local
factor is (1-a(p)*X+D*X^2)^-1, with D=p at good primes and D=0 at
bad primes. At a prime dividing N only the bad-prime option occurs.
Multiplicativity and that recurrence determine a(4),a(6),
a(8),a(9); Hasse gives |a(5)|<=4, |a(7)|<=5. Bound f/q uniformly
by enumerating the possibilities through degree eight and bounding the
tail n>=10 by 2*q^9*(10-9*q)/(1-q)^2. The tail bound is increasing
as a sum of nonnegative terms.

Write phi(t) = f(i*t/sqrt(N)). The weight-two Fricke identity gives
phi(1/t)=w*t^2*phi(t), where w is the completed functional-equation sign.
Strict positivity at the fixed point t=1 therefore forces w=+1. Splitting
the Mellin integral at 1 gives Lambda(1)=2*integral_1^infinity phi(t)dt>0;
the completion factor is nonzero there. Consequently the analytic rank
is zero in this small-conductor range. The certificate uses the classical
newform, Fricke and Mellin identities. It is not a project Lean proof.
"""
from fractions import Fraction as Q
from itertools import product
from math import factorial, isqrt

def local_options(p, bad):
    radius = isqrt(4*p)
    return [(a,p) for a in range(-radius,radius+1) if not bad] + [(a,0) for a in (-1,0,1)]

def tail(q):
    return 2*q**9*(10-9*q)/(1-q)**2

def check():
    # pi > 3.14 and sqrt(32) < 17/3, hence 2*pi/sqrt(32) > 11/10.
    assert Q(314,100)*2 / Q(17,3) > Q(11,10) and Q(17,3)**2 > 32
    assert sum(Q(11,10)**k/factorial(k) for k in range(7)) > 3
    # For levels 33 to 36 the bound 6/17 holds; at primes dividing the
    # level use the actual bad-prime Euler factor rather than the good bound.
    assert sum(Q(157,150)**k/factorial(k) for k in range(7)) > Q(17,6)
    ranges = [(Q(1,3),1)] + [(Q(6,17),N) for N in (33,34,35,36)]
    lowest = Q(1)
    pieces = 128
    for qmax,N in ranges:
        for j in range(pieces):
            lo, hi = j*qmax/pieces,(j+1)*qmax/pieces
            lo_powers = [lo**k for k in range(9)]
            hi_powers = [hi**k for k in range(9)]
            remainder = tail(hi)
            for (a,d),(b,e) in product(local_options(2,N%2==0),local_options(3,N%3==0)):
                neg5 = -1 if N%5==0 else -4
                neg7 = -1 if N%7==0 else -5
                coefficients = (1,a,b,a*a-d,neg5,a*b,neg7,a**3-2*a*d,b*b-e)
                lower = sum(c*(lo_powers[k] if c>=0 else hi_powers[k])
                            for k,c in enumerate(coefficients)) - remainder
                lowest = min(lowest,lower)
    assert lowest > Q(1,60)
    return lowest

if __name__ == '__main__':
    print('Uniform lower bound for f/q:',check())
