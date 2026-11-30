"""Exact example for the Mellin doubling-ratio argument, using only fractions.

Write x = s - 1. For finite nonempty T in the positive reals, put U = T union
2T. P(x) = product(1 - x/u for u in U) and F(x) = (1 - P(x))^a. At every
u in U, F(u) = 1. At zero the inner factor has a simple zero because its
derivative there is sum(1/u for u in U) > 0. Thus F has order a there and
F(2x)/F(x) tends to 2^a, just as the sampled ratios all equal one.
This example uses polynomials; it imposes no modular-form hypotheses.
"""
from fractions import Fraction
from math import prod

def check_example(samples, order):
    assert order > 0 and samples and all(x > 0 for x in samples)
    nodes = set(samples) | {2*x for x in samples}
    derivative = sum(1/u for u in nodes)
    def polynomial(x):
        return (1 - prod(1 - x/u for u in nodes))**order
    ratios = [polynomial(2*x)/polynomial(x) for x in samples]
    assert derivative > 0 and all(r == 1 for r in ratios)
    return derivative, 2**order

if __name__ == "__main__":
    trial = [Fraction(1, 2**j) for j in range(1, 11)]
    derivative, limit = check_example(trial, 6)
    print(f"{len(trial)} exact ratios equal 1; inner derivative {derivative}; limiting ratio {limit}")

# The obstruction survives imposing even functional-equation parity at the centre.
# Use z = x^2 in the previous construction. The inner factor now has leading
# term (sum 1/u^2) x^2. Its third power has exact order six.
def check_even_example(samples):
    nodes = set(samples) | {2*x for x in samples}
    def polynomial(x):
        return (1 - prod(1 - (x/u)**2 for u in nodes))**3
    assert all(polynomial(x) == polynomial(-x) == polynomial(2*x) == 1 for x in samples)
    leading = sum(1/u**2 for u in nodes)**3
    assert leading > 0
    return leading

if __name__ == "__main__":
    print(f"Even example: all samples equal 1, coefficient of x^6 = {check_even_example(trial)}")
