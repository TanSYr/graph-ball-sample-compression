"""Exhaust the two twin-cut distance formulas in Bourneuf et al., section 6.

Run with Python 3. No input files or third-party packages are required.
The test covers labeled, undirected simple graphs on 3, 4 and 5 vertices.
For each nontrivial ordered partition (C, D) and each c in C, x in D, the
reference value is the shortest-path distance in the full graph. Distances
between disconnected vertices are infinite. This checks the two metric
identities used in the clique-width proof.
"""

from collections import Counter, defaultdict, deque
from itertools import combinations, product
from math import inf


def distances_to_class(graph, sources, allowed):
    """Multi-source BFS in the subgraph induced by allowed."""
    distances = [inf] * len(graph)
    queue = deque(sources)
    for source in sources:
        distances[source] = 0
    while queue:
        vertex = queue.popleft()
        for neighbor in graph[vertex] & allowed:
            if distances[neighbor] == inf:
                distances[neighbor] = distances[vertex] + 1
                queue.append(neighbor)
    return distances


def twin_classes(graph, side, opposite):
    classes = defaultdict(set)
    for vertex in side:
        classes[frozenset(graph[vertex] & opposite)].add(vertex)
    return classes.values()


def check(vertex_count):
    vertices = frozenset(range(vertex_count))
    possible_edges = list(combinations(range(vertex_count), 2))
    counts = Counter()
    for edge_bits in product((False, True), repeat=len(possible_edges)):
        edges = [pair for pair, present in zip(possible_edges, edge_bits) if present]
        graph = [set() for _ in vertices]
        for u, v in edges:
            graph[u].add(v)
            graph[v].add(u)
        counts["graphs"] += 1
        reference = [distances_to_class(graph, {u}, vertices) for u in range(vertex_count)]

        for cut_size in range(1, vertex_count):
            for cut in combinations(range(vertex_count), cut_size):
                center_side = frozenset(cut)
                sample_side = vertices - center_side
                # For a twin class U in D, the center-to-U distance uses C ∪ U.
                first_profiles = [
                    (distances_to_class(graph, group, center_side | group),
                     distances_to_class(graph, group, vertices))
                    for group in twin_classes(graph, sample_side, center_side)
                ]
                # For a twin class V in C, the V-to-sample distance uses D ∪ V.
                second_profiles = [
                    (distances_to_class(graph, group, vertices),
                     distances_to_class(graph, group, sample_side | group))
                    for group in twin_classes(graph, center_side, sample_side)
                ]
                for center, x in product(center_side, sample_side):
                    expected = reference[center][x]
                    for formula, profiles in (("U", first_profiles), ("V", second_profiles)):
                        actual = min(left[center] + right[x] for left, right in profiles)
                        if actual != expected:
                            raise AssertionError(
                                f"{formula}: edges={edges}, C={cut}, c={center}, x={x}, "
                                f"expected={expected}, observed={actual}"
                            )
                        counts["checks"] += 1
                        counts["unreachable"] += expected == inf

    # Count graph × ordered vertex pair × side assignments of the other vertices
    # × two formulas independently of the loop that performs the checks.
    expected_checks = (2 ** len(possible_edges) * vertex_count * (vertex_count - 1)
                       * 2 ** (vertex_count - 2) * 2)
    if counts["checks"] != expected_checks:
        raise AssertionError(f"n={vertex_count}: incomplete enumeration {counts}")
    return counts


if __name__ == "__main__":
    total = Counter()
    for n in (3, 4, 5):
        result = check(n)
        total.update(result)
        print(f"n={n}", dict(result), flush=True)
    print("total", dict(total))
