"""Exact recovery constraints for an observed 2-primary torsion count prefix.

Assume a bound 2**budget on the order of the finite reduced part.
If n >= 1, c = log2(|T[2**n]|), d = c - log2(|T[2**(n-1)]|),
then the feasible divisible ranks r are exactly those with
0 <= r <= d and c - n*r <= budget. Indeed, take the short factors
determined by earlier differences and choose order 2**n for every
unresolved nondivisible factor to attain the lower bound c - n*r.
If the reduced part carries a perfect alternating pairing (as in
elliptic-curve Sha modulo divisibles), all finite exponent multiplicities
are even. This requires d-r even as well as even short multiplicities.
Conversely pair each equal pair of cyclic groups by the standard
hyperbolic form. This last construction establishes algebraic
realizability only. For the Cassels-Tate pairing see Poonen and Stoll,
https://arxiv.org/abs/math/9911267.
"""
from collections import defaultdict
from itertools import combinations_with_replacement
from torsion_structure import log_counts, decode

def feasible(prefix, budget, paired):
    n = len(prefix)-1
    short, d = decode(prefix)
    if paired and any(k % 2 for k in short):
        return set()
    return {r for r in range(d+1)
            if prefix[-1]-n*r <= budget and (not paired or (d-r) % 2 == 0)}

def check():
    tests = 0
    for n in range(1, 6):
        for paired in (False, True):
            sums = defaultdict(dict)
            for sz in range(6):
                for es in combinations_with_replacement(range(1,6), sz):
                    if paired and any(es.count(e)%2 for e in es):
                        continue
                    for rank in range(6-sz):
                        prefix = log_counts(es, rank, n)
                        costs = sums[prefix]
                        costs[rank] = min(sum(es),costs.get(rank,sum(es)))
            for prefix, costs in sums.items():
                for budget in range(26):
                    observed = {r for r,cost in costs.items() if cost <= budget}
                    assert feasible(prefix,budget,paired) == observed
                    if n > budget and observed:
                        assert observed == {prefix[-1] // n}
                    tests += 1
    return tests

if __name__=='__main__':
    print('Exact rank-set comparisons:',check())
