"""Reconstruction from the kernels of multiplication by powers of 2.

Write T for the 2-primary torsion subgroup of an abelian group and suppose
T[2] is finite. Its decomposition has r copies of the Prüfer 2-group and
cyclic summands of orders 2**e for a finite multiset of positive exponents.
The logarithm of |T[2**n]| is n*r + sum(min(e,n) for e in exponents).
Its difference d[n] at the nth step is r + the number of exponents >= n.

Consequently d[n]-d[n+1] is the exact multiplicity at exponent n. A prefix
through level N >= 1 fixes every exponent below N and leaves d[N] unresolved
summands. Any multiset of d[N] exponents in {N,N+1,...,infinity} gives that
same prefix, with infinity denoting a Prüfer summand. The proof is summation
of the displayed differences in the reverse direction. The genuinely
persistent subgroup T[2] intersected with all the 2**n images has size 2**r.

Here is why the decomposition applies under the stated finiteness hypothesis.
Let D be the intersection of all 2**n T. For x in D, its square roots in T
(in additive notation, solutions of 2y=x) form a nonempty finite coset of
T[2]. The conditions y in 2**n T cut out nested nonempty subsets of that
finite set, so a root lies in D. Thus D is 2-divisible. Since multiplication
by every odd integer is invertible on T, D is divisible and splits off as a
summand. A divisible 2-group is a direct sum of Prüfer groups, and r is
finite since D[2] is finite. In the complementary summand B, intersection
of all 2**n B is zero. If B had arbitrarily large element orders, then the
subspaces B[2] intersect 2**n B would all contain a nonzero element. These
nested finite subspaces would share a nonzero element, a contradiction.
Hence B has exponent bounded by 2**k. The groups B[2**j] are finite by
induction via multiplication by 2, whose kernel is B[2]; thus B is finite.
The structure theorem for finite abelian groups supplies its exponents.
For an arbitrary ambient group, any root y of 2**n*y=x for x in T[2] is
in T[2**(n+1)], so restricting to T gives the same persistent subgroup.

The executable checks use explicit residues in finite cyclic factors.
At levels 0 through N a Prüfer summand's 2**N-torsion is cyclic of order
2**N, so it can be represented by that finite subgroup without truncation
error at those levels. The program tests the prefix and all its completions
in a bounded sample; the argument above covers arbitrary exponents.
"""

from collections import defaultdict
from itertools import combinations_with_replacement, product


def log_counts(exponents, rank, depth):
    return tuple(
        n * rank + sum(min(n, e) for e in exponents) for n in range(depth + 1)
    )


def decode(prefix):
    if len(prefix) < 2 or prefix[0] != 0:
        raise ValueError("Need log counts from level zero through level N >= 1")
    slopes = [b - a for a, b in zip(prefix, prefix[1:])]
    if min(slopes) < 0 or any(b > a for a, b in zip(slopes, slopes[1:])):
        raise ValueError("Counts must have nonnegative, nonincreasing slopes")
    return tuple(a - b for a, b in zip(slopes, slopes[1:])), slopes[-1]


def test_finite_counts():
    tests = 0
    for size in range(4):
        for exponents in combinations_with_replacement(range(1, 5), size):
            moduli = tuple(2**e for e in exponents)
            actual = [0] * 6
            for point in product(*(range(modulus) for modulus in moduli)):
                for n in range(6):
                    if all((2**n * x) % m == 0 for x, m in zip(point, moduli)):
                        actual[n] += 1
            assert tuple(actual) == tuple(2**v for v in log_counts(exponents, 0, 5))
            tests += 1
    return tests


def test_completions(depth):
    by_prefix = defaultdict(set)
    max_factors = 5
    max_exponent = 7
    for size in range(max_factors + 1):
        for exponents in combinations_with_replacement(range(1, max_exponent + 1), size):
            for rank in range(max_factors - size + 1):
                by_prefix[log_counts(exponents, rank, depth)].add((exponents, rank))
    for prefix, observed in by_prefix.items():
        exact, remaining = decode(prefix)
        short = tuple(e for e, count in enumerate(exact, 1) for _ in range(count))
        predicted = set()
        for rank in range(remaining + 1):
            for tail in combinations_with_replacement(range(depth, max_exponent + 1), remaining-rank):
                predicted.add((short + tail, rank))
        assert observed == predicted
    return len(by_prefix), sum(map(len, by_prefix.values()))


if __name__ == "__main__":
    print("Finite abelian groups checked by element enumeration:", test_finite_counts())
    for depth in range(1, 8):
        prefixes, models = test_completions(depth)
        print(f"Depth {depth}: {prefixes} possible prefixes for {models} decompositions")
