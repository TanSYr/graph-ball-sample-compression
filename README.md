# Optimal-order proper sample compression for graph balls

**Ziren TANG** (The Hong Kong University of Science and Technology (Guangzhou)) and **OpenAI Codex** · Research preprint · 30 November 2026

On a fixed graph, some vertices are labeled inside an unknown distance ball, others outside. Which labeled vertices must we retain so that a decoder can return a single graph ball agreeing with **all** the original labels? Bourneuf, Hodor, Micek and Rambaud (BHMR) gave ordinary proper compression schemes of size $O(t\log t)$ and explicitly asked whether $O(t)$ suffices for both treewidth and cliquewidth. We give an affirmative answer for both parameters. [Research paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Original question, §9](https://arxiv.org/html/2604.02949v1#S9)

| Fixed finite nonempty graph | Retained labeled vertices | Extra bits | Lean upper-bound theorem |
| --- | ---: | ---: | --- |
| Treewidth at most $t$ | $4(t+1)+3$ | $18(t+1)+13$ | [treewidth_ball_scheme](TreeBinarize.lean) |
| Cliquewidth at most $t$ | $4t+3$ | $18t+13$ | [cliquewidth_ball_scheme](CliqueScheme.lean) |

Both the encoder and the decoder are fixed before the sample. The encoder receives only the two sets of signed examples. [Two-function scheme](Scheme.lean)

The decoder outputs an actual center and radius, with a separate value for the empty ball. On a nonempty graph that value represents a ball of radius $-1$, as in the source. The retained vertices are all drawn from the sample and carry their original signs. Reordering or repeating transmitted labeled vertices does not alter the answer. In BHMR's model, size is the sum of the worst-case number of retained vertices and the worst-case number of auxiliary bits. Both bounds are independent of the number of vertices in the graph. The known lower bounds give $\Omega(t)$ in the worst case for each graph parameter. The constants above are upper bounds. [Model and lower bounds](https://arxiv.org/html/2604.02949v1#S1)

## Why the extra logarithm disappears

After the structural reduction, each admissible ball restricted to the sample side is a union of prefixes of $m$ fixed rankings. BHMR encoded the correspondence between rankings and witnesses using the order of an array. Our decoder recovers what it needs from two **unordered** witness sets.

Fix a realizing ball. Shrink its $m$ cutoffs coordinatewise until reducing any active cutoff loses a positive example. Each active ranking then has a positive boundary example covered only by that ranking. In the pool of these witnesses, its own example is strictly nearest for that ranking. Its cutoff can be recovered from the pool and an activity bit.

For each ranking also keep a closest negative, if the sample has any negatives. Decode by selecting a member of the original family that contains the reconstructed positive region and avoids all retained negatives. The original ball qualifies. Any qualifying candidate that included a discarded negative would include the closest retained negative in some ranking as well. This proves properness even when the available family is an arbitrary subclass of unions of those prefixes. [Formal certificate](Compression.lean)

## What Lean checks

The graph theorems use the Lean 4 standard library. They start from a finite graph given by adjacency and the corresponding definition of bounded width. They prove existence using classical choice. They do not assert an efficient algorithm for finding a decomposition or a runtime bound on reconstruction.

- **Ordinary messages.** A packet consists of a labeled subsample and one bit string. One bit gives the locator direction. For each retained vertex, four further bits record membership in the three locator slots and in the witness set; the vertex's label distinguishes positive from negative witnesses. The remaining bits are the activity mask. For at most $m$ rows this costs at most $2m+3$ points and $9m+13$ bits. Roles may overlap and locator slots may repeat. [Packet encoding and decoding](Packet.lean) · [Fixed decoder and bounds](Localized.lean)
- **Three sample markers.** A binary-tree node is its left/right address. The longest common prefix of two marked addresses gives their lowest common ancestor. Three sample addresses and one direction bit suffice to recover either a singleton bag or a rooted subtree with at most one nested subtree removed. In the latter case the region contains the center and avoids all sample addresses. The proof shows that at most two tree edges leave the region. [Locator and its proof](Locator.lean)
- **Treewidth.** The input is a finite rooted tree decomposition of arbitrary branching. Children are numbered, so nodes are addressed by finite sequences of natural numbers. Binarization preserves width and the connectedness of the bags containing each vertex. At a separator, splitting actual walks gives a public distance ranking for each separator vertex, including disconnected graphs. [Binarization and final theorem](TreeBinarize.lean) · [Binary decomposition decoder](TreeCharts.lean) · [Walk and separator proofs](Separator.lean)
- **Cliquewidth.** A finite labeled expression builds the graph by disjoint unions, relabelings and edge insertions. Lean compiles it to an NLC expression over the same colors, proves that same-colored leaves in a subtree have the same external neighbors and derives both distance identities from walks. The address locator selects the required subtrees. A final theorem transports the whole scheme to the original vertex names. [Expression compiler](CliqueWidth.lean) · [NLC semantics](NLC.lean) · [Twin-cut identities](TwinCut.lean) · [Locator-to-ball decoder](CliqueCharts.lean) · [Final theorem](CliqueScheme.lean)

## Worst-case optimality

For every $t\ge 2$, our formal witness has both widths at most $t$. If a scheme for this graph retains at most $p$ labeled vertices and uses at most $b$ extra bits, then $t\le 6(p+b)+5$. Thus no uniformly sublinear budget is possible for either family. BHMR already gave the linear lower bound. The artifact supplies a self-contained counting argument and checks it in exactly the upper bound's message model. [Joint lower-bound theorem](Sharpness.lean)

The witness is an incidence graph, with one vertex for each element and another for each subset. Each radius-one ball centered at a subset induces its characteristic labeling on the element vertices. For $2n$ such elements, group them into $n$ pairs. A transmitted pair has eight possible nonempty signed states, and at most $p$ pairs are occupied. There are at most $2^n8^p$ signed patterns and fewer than $2^{b+1}$ side strings. Recovering all $2^{2n}$ labelings requires $n\le 3p+b+1$. Lean proves that order-invariance allows an ordinary message to be represented in exactly this coordinate system. [Incidence graph](LowerBound.lean) · [Tree decomposition](IncidenceTree.lean) · [Clique-width expression](IncidenceClique.lean) · [Counting](Counting.lean) · [Connection to the ordinary decoder](IncidenceCounting.lean)

## Reproduce

With Lean 4.19.0 available through `elan`, run from the repository root:

```sh
lake build
```

The build checks the axiom dependencies of the two upper bounds and the joint lower bound. It fails if any of them depend on an assumption outside `propext`, `Classical.choice` and `Quot.sound`. [Axiom check](Verify.lean) · [GitHub verification runs](https://github.com/TanSYr/graph-ball-sample-compression/actions/workflows/verify.yml)

The following independent checks use Python 3 and its standard library:

```sh
python3 check_end_to_end.py
python3 check_locator.py
python3 check_separator.py
python3 check_clique_cuts.py
```

| Check | Coverage |
| --- | --- |
| [End-to-end graph examples](check_end_to_end.py) | 28,288 cases across a path, a branching width-2 example and a disconnected graph. The decoder receives only the public model and the wire. It returns a different but equally consistent ball in 6,991 cases. |
| [Ordered locator](check_locator.py) | 2,055 rooted ordered binary trees with 1–8 nodes, 431,058 sample subsets and 2,761,704 required subtrees. |
| [Separator geometry](check_separator.py) | 329,230 center, radius and sample instances on all 1–4 vertex labeled simple graphs, with a separation supplied. |
| [Clique cut identities](check_clique_cuts.py) | 334,016 distance identities on all 3–5 vertex labeled simple graphs. |

The first two Python checks use an ordered three-marker variant of BHMR's locator. The Lean locator has its own address-based proof and slot layout. The Python scripts are independent stress tests.

## Attribution and status

Ziren TANG set the research direction. OpenAI Codex developed the argument, formalized it and ran the checks. This is a public preprint awaiting independent review. Our search through 30 November 2026 found no earlier proof of these two linear proper graph-ball bounds. The priority of the abstract prefix lemma in isolation remains open. The graph results specialize to metric balls under the two stated width parameters; the general linear sample-compression conjecture for arbitrary binary VC classes remains open in the general-VC source below. [BHMR](https://arxiv.org/abs/2604.02949) · [Earlier graph-ball results](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2022.31) · [General-VC results](https://arxiv.org/abs/2611.25011)
