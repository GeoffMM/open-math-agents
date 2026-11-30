"""A rational certificate for L(E,1)>1/5 when 11 <= conductor(E) <= 36.

Use the normalised newform of the rational elliptic curve at its conductor N.
The sign certificate in bsd_small_conductor.py gives root number +1. Splitting
the Mellin integral at the Fricke fixed point and integrating each Fourier
term gives L(E,1) = 2 sum a(n) q^n/n, q=exp(-2*pi/sqrt(N)).
The absolute tail from n=10 is at most 4 q^10/(1-q), since |a(n)| <= 2n.
Check every allowed combination at 2 and 3. At 5 and 7 use the worst
possible coefficients. Arithmetic in the interval calculation is exact.
"""

from fractions import Fraction as Q
from itertools import product
from math import factorial

from bsd_small_conductor import local_options


def certify():
    # pi < 22/7 < sqrt(11), and e <= 5/2 + (1/6)/(1-1/4).
    assert Q(22, 7)**2 < 11
    assert (Q(5, 2) + Q(1, 6)/(1-Q(1, 4)))**2 < 8
    # pi > 3.14, and the lower Taylor bound for exp(pi/3) exceeds 17/6.
    assert sum(Q(157, 150)**k/factorial(k) for k in range(7)) > Q(17, 6)
    lower, upper = Q(1, 8), Q(6, 17)
    step = (upper-lower)/128
    minimum = Q(1)
    for i in range(128):
        left = lower + i*step
        right = left + step
        low = [left**k for k in range(10)]
        high = [right**k for k in range(10)]
        for (a, d), (b, e) in product(local_options(2, False), local_options(3, False)):
            coeff = [1, a, b, a*a-d, -4, a*b, -5, a**3-2*a*d, b*b-e]
            partial = sum(c*(low[n] if c >= 0 else high[n])/n
                          for n, c in enumerate(coeff, 1))
            bound = 2*partial - 4*right**10/(1-right)
            minimum = min(minimum, bound)
    assert minimum > Q(1, 5)
    return minimum


if __name__ == "__main__":
    print(certify())
