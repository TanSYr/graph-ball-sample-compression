"""Exhaust the three-marker rooted-tree locator in Bourneuf et al., section 4.

The decoder sees only an ordered binary tree and three marked nodes or nulls.
The truth set is computed independently from the LCA closure of the full
sample. Unary nodes may have either a left or a right child. From the tree
with three non-null slots we use the ordered LCA equations in the source's
proof, which also specify the two boundary vertices for repeated markers.
"""

from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb
from os.path import commonprefix

MAX_N = 8


@cache
def trees(size):
    """All plane binary trees of this size, identified by their root paths."""
    if size == 0:
        return (frozenset(),)
    result = []
    for left_size in range(size):
        for left in trees(left_size):
            for right in trees(size - 1 - left_size):
                result.append(frozenset(
                    [""] + ["0" + p for p in left] + ["1" + p for p in right]
                ))
    return tuple(result)


def components(nodes, deleted):
    remaining = set(nodes - deleted)
    parts = []
    while remaining:
        component = {remaining.pop()}
        todo = list(component)
        while todo:
            v = todo.pop()
            neighbors = {v + "0", v + "1"}
            if v:
                neighbors.add(v[:-1])
            found = remaining & neighbors
            remaining.difference_update(found)
            component.update(found)
            todo.extend(found)
        parts.append(frozenset(component))
    return parts


def touches(nodes, v):
    return v + "0" in nodes or v + "1" in nodes or (bool(v) and v[:-1] in nodes)


class Locator:
    def __init__(self, nodes):
        self.nodes = nodes
        self.pairs = {(a, b): commonprefix((a, b)) for a in nodes for b in nodes}
        self.middle = {}
        self.toward_root = {}
        self.child_side = {}
        for a in nodes:
            pieces = components(nodes, {a})
            self.toward_root[a] = next((c for c in pieces if "" in c), nodes)
            for side in "01":
                self.child_side[a, side] = next((c for c in pieces if a + side in c), nodes)
            for b in nodes:
                if b != a and a.startswith(b):
                    between = [c for c in components(nodes, {a, b}) if touches(c, a) and touches(c, b)]
                    if len(between) > 1:
                        raise AssertionError("a tree has at most one component between two nodes")
                    self.middle[a, b] = between[0] if between else nodes

    def decode(self, a, b, c):
        if a is not None and b is not None and c is not None:
            lower, upper = self.pairs[a, b], self.pairs[a, c]
            if lower != upper and self.pairs[b, c] == upper:
                return self.middle[lower, upper]
        elif a is not None and b is not None:
            return frozenset({self.pairs[a, b]})
        elif b is not None and c is not None:
            return self.toward_root[self.pairs[b, c]]
        elif a is not None and b is None and c is None:
            return self.child_side[a, "0"]
        elif c is not None and b is None and a is None:
            return self.child_side[c, "1"]
        return self.nodes


def check_tree(nodes):
    vertices = sorted(nodes)
    n = len(nodes)
    bit = {v: 1 << i for i, v in enumerate(vertices)}
    locator = Locator(nodes)
    admissible = defaultdict(set)
    for a, b, c in product([None] + vertices, repeat=3):
        support = bit.get(a, 0) | bit.get(b, 0) | bit.get(c, 0)
        admissible[locator.decode(a, b, c)].add(support)

    counts = Counter(trees=1, decoder_inputs=(n + 1)**3)
    for mask in range(1 << n):
        sample = {v for v in vertices if mask & bit[v]}
        # A non-sample node is an LCA of sample vertices exactly when BOTH
        # child subtrees meet the sample. This does not use the pair table.
        closure = sample | {v for v in vertices if
                            any(x.startswith(v + "0") for x in sample) and
                            any(x.startswith(v + "1") for x in sample)}
        counts["samples"] += 1
        for v in closure:
            part = frozenset({v})
            if not any(s & mask == s for s in admissible[part]):
                raise AssertionError(("singleton", nodes, sample, v))
            counts["closure_singletons"] += 1
        for part in components(nodes, closure):
            if not any(s & mask == s for s in admissible[part]):
                raise AssertionError(("component", nodes, sample, part))
            boundary = sum(touches(part, v) for v in closure)
            if boundary > 2:
                raise AssertionError(("boundary", nodes, sample, part))
            counts[f"boundary_{boundary}"] += 1
    return counts


def main():
    total = Counter()
    for size in range(1, MAX_N + 1):
        shapes = trees(size)
        expected = comb(2 * size, size) // (size + 1)
        if len(set(shapes)) != expected or len(shapes) != expected:
            raise AssertionError(("incomplete Catalan enumeration", size))
        count = Counter()
        for tree in shapes:
            count.update(check_tree(tree))
        if count["samples"] != expected * 2**size:
            raise AssertionError(("incomplete subset enumeration", size))
        print(f"n={size}", dict(count), flush=True)
        total.update(count)
    cases = total["closure_singletons"] + sum(total[f"boundary_{i}"] for i in range(3))
    print("total", dict(total), "required_subtrees", cases)


if __name__ == "__main__":
    main()
