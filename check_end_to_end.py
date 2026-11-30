"""Exercise the complete treewidth main mode on three explicit decompositions.

A wire contains an unordered set of signed vertices and a tuple of bits.
The independent decoder receives only that wire and the public graph model.
Run with python3 check_end_to_end.py. The enumeration covers all sample
subsets, centers and distinct radius representatives -1,...,n-1 per fixture.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product

from check_locator import Locator, components
from check_separator import encode as choose_witnesses
from check_separator import graph_distances, subsets


class Model:
    """Public graph, verified binary tree decomposition, orders and distance table."""

    def __init__(self, bags, edges=None):
        self.bags = {p: frozenset(bag) for p, bag in bags.items()}
        nodes = frozenset(bags)
        assert "" in nodes and all(not p or p[:-1] in nodes for p in nodes)
        self.locator = Locator(nodes)
        self.vertices = tuple(sorted(frozenset.union(*self.bags.values())))
        assert self.vertices == tuple(range(len(self.vertices)))
        bag_edges = {e for bag in self.bags.values() for e in combinations(sorted(bag), 2)}
        self.edges = bag_edges if edges is None else set(edges)
        assert self.edges <= bag_edges
        self.home = {}
        for x in self.vertices:
            containing = {p for p in nodes if x in self.bags[p]}
            assert len(components(nodes, nodes - containing)) == 1
            self.home[x] = min(containing, key=lambda p: (len(p), p))
        self.dist = graph_distances(self.vertices, self.edges)
        self.balls = {
            (z, r): frozenset(x for x in self.vertices if self.dist[z][x] <= r)
            for z in self.vertices for r in range(-1, len(self.vertices))
        }
        self.width = max(map(len, self.bags.values())) - 1

    @lru_cache(maxsize=None)
    def separation(self, slots):
        marks = [None if x is None else self.home[x] for x in slots]
        region = self.locator.decode(*marks)
        left = frozenset().union(*(self.bags[p] for p in region))
        if len(region) == 1:
            right = frozenset(self.vertices)
        else:
            right = frozenset().union(*(bag for p, bag in self.bags.items() if p not in region))
        gates = tuple(sorted(left & right))
        assert left | right == set(self.vertices)
        assert not any((u in left - right and v in right - left) or
                       (v in left - right and u in right - left) for u, v in self.edges)
        assert len(gates) <= 2 * (self.width + 1)
        return left, right, gates

    @lru_cache(maxsize=None)
    def locate(self, sample, center):
        # The encoder can inspect the sample and its chosen realizing center.
        homes = {self.home[x] for x in sample}
        closure = {self.locator.pairs[a, b] for a, b in product(homes, repeat=2)}
        h = self.home[center]
        region = (frozenset({h}) if h in closure else
                  next(c for c in components(self.locator.nodes, closure) if h in c))
        for slots in product([None] + sorted(sample), repeat=3):
            marks = [None if x is None else self.home[x] for x in slots]
            if self.locator.decode(*marks) == region:
                return slots
        raise AssertionError("missing locator")


def encode(model, sample, center, radius):
    target = model.balls[center, radius]
    pos, neg = sample & target, sample - target
    slots = model.locate(sample, center)
    left, right, gates = model.separation(slots)
    assert center in left and sample <= right
    active, good, bad = choose_witnesses(pos, neg, gates, model.dist, center, radius)
    kept = frozenset(x for x in slots if x is not None) | good | bad
    xs = sorted(kept)
    flags = tuple(x == z for z in slots for x in xs)
    bits = flags + tuple(x in good or x in bad for x in xs) + tuple(g in active for g in gates)
    assert len(kept) <= 2 * len(gates) + 3 and len(bits) <= 9 * len(gates) + 12
    return frozenset((x, x in pos) for x in xs), bits


def decode(model, wire):
    signed, bits = wire
    xs = sorted(x for x, _ in signed)
    k = len(xs)
    slots = []
    for j in range(3):
        present = [x for x, b in zip(xs, bits[j*k:(j+1)*k]) if b]
        assert len(present) <= 1
        slots.append(present[0] if present else None)
    witnesses = {x for x, used in zip(xs, bits[3*k:4*k]) if used}
    good = {x for x in witnesses if (x, True) in signed}
    bad = witnesses - good
    left, right, gates = model.separation(tuple(slots))
    assert len(bits) == 4*k + len(gates)
    radii = {g: min(model.dist[g][w] for w in good)
             for g, on in zip(gates, bits[4*k:]) if on}
    required = {x for x in right if any(model.dist[g][x] <= r for g, r in radii.items())}
    # Choose a genuine full ball using the public order of center/radius pairs.
    for key, ball in model.balls.items():
        if key[0] in left and required <= ball and not (bad & ball):
            return key
    raise AssertionError("no candidate for this valid wire")


def check(model, decoder_model):
    counts = Counter()
    decoded = {}
    for sample in subsets(model.vertices):
        counts["subsets"] += 1
        for (center, radius), target in model.balls.items():
            wire = encode(model, sample, center, radius)
            assert all(x in sample and b == (x in target) for x, b in wire[0])
            if wire not in decoded:
                # Reconstruct from a fresh public model with no encoder cache.
                # The second model is created once per fixture in main.
                decoded[wire] = decode(decoder_model, wire)
            key = decoded[wire]
            output = model.balls[key]
            assert output & sample == target & sample
            counts["cases"] += 1
            left, right, gates = model.separation(model.locate(sample, center))
            counts["two_sided_nonempty_separator"] += bool(left-right and right-left and gates)
            counts["outside_center"] += center not in sample
            counts["shared_sample_home"] += len({model.home[x] for x in sample}) < len(sample)
            counts["omitted_label"] += len(wire[0]) < len(sample)
            counts["empty_sample"] += not sample
            counts["different_full_ball"] += output != target
    n = len(model.vertices)
    assert counts["cases"] == 2**n * n * (n+1)
    assert counts["two_sided_nonempty_separator"] and counts["shared_sample_home"]
    counts["distinct_wires"] = len(decoded)
    return counts


if __name__ == "__main__":
    fixtures = [
        ("path", {"0"*i: (i, i+1) for i in range(6)}, None),
        ("branching-two-tree", {"": (0, 1, 2), "0": (1, 2, 3), "00": (1, 3, 4),
                                "01": (2, 3, 5), "1": (0, 2, 6), "10": (0, 6, 7)}, None),
        ("disconnected", {"": (0, 1), "0": (1, 2), "00": (2, 3), "1": (4, 5)},
         {(0, 1), (1, 2), (4, 5)}),
    ]
    total = Counter()
    for name, bags, edges in fixtures:
        public_encoder = Model(bags, edges)
        model_for_decoder = Model(bags, edges)
        result = check(public_encoder, model_for_decoder)
        print(name, dict(result), flush=True)
        total.update(result)
    print("total", dict(total))
