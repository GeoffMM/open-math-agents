"""Reproduce the extremal classification for the nine-vertex step of Erdős 617.

Graphs are represented by symmetric adjacency bitmasks, in the complement
of the problem's graph. The forbidden witness is a triangle, or a five-set
with at most two edges. Both conditions pass to induced subgraphs.
"""
from collections import Counter, defaultdict
from itertools import combinations


def edges_on(graph, vertices):
    return sum((graph[i] >> j) & 1 for i, j in combinations(vertices, 2))


def canonical(graph):
    """Minimise the edge encoding over orders respecting invariant vertex colours."""
    def visit(colours):
        while True:
            signatures = [
                (colours[i], tuple(sorted(colours[j] for j in range(len(graph)) if row >> j & 1)))
                for i, row in enumerate(graph)
            ]
            labels = {key: j for j, key in enumerate(sorted(set(signatures)))}
            refined = tuple(labels[key] for key in signatures)
            if len(set(refined)) == len(set(colours)):
                colours = refined
                break
            colours = refined
        blocks = defaultdict(list)
        for i, colour in enumerate(colours):
            blocks[colour].append(i)
        for key in sorted(blocks):
            block = blocks[key]
            if len(block) > 1:
                return min(visit(tuple(len(graph) if i == v else c for i, c in enumerate(colours)))
                           for v in block)
        seq = [blocks[k][0] for k in sorted(blocks)]
        return tuple((graph[i] >> j) & 1 for i,j in combinations(seq, 2))
    return visit(tuple(row.bit_count() for row in graph))


def classify_eight(unique):
    # Five bipartite complements and one nonbipartite complement.
    families = {}
    for k in range(5):
        graph = tuple(sum(1 << j for j in range(8)
                          if (i < 4) != (j < 4)
                          and not (i % 4 == j % 4 and i % 4 < k))
                      for i in range(8))
        families[f'K4,4 minus {k} matching edges'] = graph
    families['Wagner'] = tuple(sum(1 << j for j in range(8) if (j-i) % 8 in (1,4,7))
                               for i in range(8))
    assert {canonical(g) for g in families.values()} == set(unique)
    for name, g in families.items():
        peak = max(10 - edges_on(g, subset) for subset in combinations(range(8), 5))
        assert peak == (6 if name == 'K4,4 minus 0 matching edges' else 7)
        print('complement:', name, 'maximum original edges in five vertices:', peak)


def classify_ten(unique):
    doubles = tuple(sum(1 << j for j in range(10) if (i//2-j//2) % 5 in (1,4))
                    for i in range(10))
    pairs = list(combinations(range(5), 2))
    petersen = tuple(sum(1 << j for j, y in enumerate(pairs) if set(x).isdisjoint(y)) for x in pairs)
    assert {canonical(doubles), canonical(petersen)} == set(unique)
    for name, g in [('doubled pentagon', doubles), ('Petersen', petersen)]:
        peak = max(10 - edges_on(g, s) for s in combinations(range(10), 5))
        assert peak == 8
        print('complement:', name, 'maximum original edges in five vertices:', peak)


def classify(required, expected):
    survivors = [()]
    for n in range(1, max(expected) + 1):
        unique = {}
        for graph in survivors:
            for row in range(1 << len(graph)):
                if any(row >> i & 1 and nbrs & row for i, nbrs in enumerate(graph)):
                    continue
                nxt = tuple(v | (((row >> i) & 1) << (n - 1)) for i, v in enumerate(graph)) + (row,)
                if any(edges_on(nxt, (*old, n-1)) < required for old in combinations(range(n-1), 4)):
                    continue
                unique.setdefault(canonical(nxt), nxt)
        survivors = list(unique.values())
        print(n, len(survivors))
        if n == 8 and required == 3:
            classify_eight(unique)
        if n == 10 and required == 2:
            classify_ten(unique)
        if n in expected:
            assert len(survivors) == expected[n]


def witness():
    sizes = (2,2,2,2,1)
    parts = [i for i, n in enumerate(sizes) for _ in range(n)]
    graph = tuple(sum(1 << j for j in range(9) if (x-parts[j]) % 5 in (1,4)) for x in parts)
    triples = Counter(edges_on(graph, s) for s in combinations(range(9),3))
    quints = Counter(edges_on(graph, s) for s in combinations(range(9),5))
    assert max(triples) == 2 and min(quints) == 2
    print('Nine-vertex complement, five-set edge histogram', sorted(quints.items()))


if __name__ == '__main__':
    classify(3, {5:10, 6:16, 7:12, 8:6, 9:0})
    classify(2, {5:12, 6:26, 7:39, 8:49, 9:7, 10:2, 11:0})
    witness()
