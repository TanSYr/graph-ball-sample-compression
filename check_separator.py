"""Check the separator code for all labeled graphs on at most four vertices.

Every legal ordered separation, target center on side 1, radius representative,
and sample subset on side 2 is tested. The separation itself is supplied to both
parties: this tests the new separator step, not the published localization lemma.
"""

from collections import Counter
from itertools import combinations, product
from math import inf


def subsets(items):
    return [frozenset(s) for k in range(len(items) + 1) for s in combinations(items, k)]


def graph_distances(vertices, edges):
    dist = [[0 if i == j else inf for j in vertices] for i in vertices]
    for i, j in edges:
        dist[i][j] = dist[j][i] = 1
    for k, i, j in product(vertices, repeat=3):
        dist[i][j] = min(dist[i][j], dist[i][k] + dist[k][j])
    return dist


def encode(positive, negative, gates, dist, center, radius):
    thresholds = {g: max(-1, radius - dist[center][g]) for g in gates}
    # Lower the current threshold to exactly the furthest still-uncovered point.
    for g in gates:
        needed = [
            p for p in positive
            if not any(dist[h][p] <= thresholds[h] for h in gates if h != g)
        ]
        threshold = max((dist[g][p] for p in needed), default=-1)
        assert threshold <= thresholds[g]
        thresholds[g] = threshold
    active = frozenset(g for g in gates if thresholds[g] >= 0)
    witnesses = set()
    for g in active:
        boundary = [
            p for p in positive if dist[g][p] == thresholds[g]
            and all(dist[h][p] > thresholds[h] for h in gates if h != g)
        ]
        witnesses.add(min(boundary))
    assert len(witnesses) == len(active)
    for g in active:
        distances = [dist[g][p] for p in witnesses]
        assert min(distances) == thresholds[g] and distances.count(min(distances)) == 1
    blocked = {
        min(negative, key=lambda q: (dist[g][q], q))
        for g in gates if negative
    }
    return active, frozenset(witnesses), frozenset(blocked)


def decode(code, side, gates, dist, candidate_traces):
    active, witnesses, blocked = code
    lower = {g: min(dist[g][p] for p in witnesses) for g in active}
    upper = {g: min((dist[g][q] for q in blocked), default=inf) for g in gates}
    must = {x for x in side if any(dist[g][x] <= lower[g] for g in active)}
    may = {x for x in side if any(dist[g][x] < upper[g] for g in gates)}
    return [trace for trace in candidate_traces if must <= trace <= may]


def check(n):
    vertices = range(n)
    totals = Counter()
    for edges in subsets(list(combinations(vertices, 2))):
        totals["graphs"] += 1
        dist = graph_distances(vertices, edges)
        for roles in product(range(3), repeat=n):
            # 0 = side 1 only, 1 = separator, 2 = side 2 only.
            if any({roles[u], roles[v]} == {0, 2} for u, v in edges):
                continue
            left = [v for v in vertices if roles[v] != 2]
            right = [v for v in vertices if roles[v] != 0]
            if not left:
                continue
            totals["separations"] += 1
            gates = [v for v in vertices if roles[v] == 1]
            traces = {
                (c, r): frozenset(x for x in right if dist[c][x] <= r)
                for c in left for r in range(-1, n)
            }
            all_traces = set(traces.values())
            decoded = {}
            for sample in subsets(right):
                for (center, radius), target in traces.items():
                    positive, negative = sample & target, sample - target
                    code = encode(positive, negative, gates, dist, center, radius)
                    if code not in decoded:
                        decoded[code] = decode(code, right, gates, dist, all_traces)
                    choices = decoded[code]
                    assert target in choices
                    assert all(positive <= b and not negative & b for b in choices)
                    totals["cases"] += 1
                    totals["multiple_traces"] += len(choices) > 1
            totals["codes_within_separations"] += len(decoded)
    return totals


if __name__ == "__main__":
    total = Counter()
    for order in range(1, 5):
        count = check(order)
        total.update(count)
        print(f"n={order}", dict(count), flush=True)
    print("total", dict(total))
