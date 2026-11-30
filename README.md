# Optimal-order proper sample compression for balls in graphs of bounded treewidth or cliquewidth

**Research note · 30 November 2026**  
Ziren TANG (The Hong Kong University of Science and Technology (Guangzhou)) and OpenAI Codex. Ziren TANG set the research direction. Codex derived the argument, wrote the formalization and ran the checks. This is a working attribution. External mathematical review and priority confirmation are pending.

**Claim.** For each finite graph of treewidth at most $t$, its family of distance balls has a proper labeled sample compression scheme of size $O(t+1)$. The same holds for each finite graph of cliquewidth at most $t$. Given the fixed graph, the decoder returns a single ball whose membership agrees with **every labeled vertex of the original sample**. Size counts retained labeled vertices plus auxiliary bits. Both orders match the worst-case lower bounds.

Bourneuf, Hodor, Micek and Rambaud proved $O(t\log t)$ in this model. Their linear-size encodings are arrays. Recording the ordering in an ordinary compression scheme introduces a logarithmic factor. Their Section 9 asks for linear ordinary compression in both cases. We reuse their structural decomposition and give an unordered witness construction. [Primary source, §§1–6 and 9](https://arxiv.org/html/2604.02949v1)

## 1. Proper compression for any subclass of unions of fixed prefixes

Let $D$ be finite, and fix $m$ ranks $f_i:D\to\mathbb N$. Write $U(b)=\{x:\exists i,\ f_i(x)<b_i\}$. Cutoff zero disables a row. Let $\mathcal H$ be any nonempty subclass of sets of this form. A realizable sample consists of disjoint sets $P,N\subseteq D$, with $P\subseteq H$ and $H\cap N=\varnothing$ for some $H\in\mathcal H$.

**Lemma.** There is a proper compression scheme retaining at most $m$ positive examples, at most $m$ negative examples, and $m$ bits.

**Encoding.** Choose $H=U(a)$ that realizes the sample. Among the integer vectors $0\le b_i\le a_i$ with $P\subseteq U(b)$, minimize $\sum_i b_i$. For any $i$ with $b_i>0$, lowering just $b_i$ by one loses some $p_i\in P$. Thus $f_i(p_i)=b_i-1$, and $p_i$ lies outside every other row at its chosen cutoff. Keep the unordered set $W^+=\{p_i:b_i>0\}$ and the $m$-bit activity mask. If $N\ne\varnothing$, retain the unordered set $W^-$ containing one minimizer of $f_i$ on $N$ for each row. Otherwise take $W^-=\varnothing$. Fix public tie orders to make all choices deterministic.

**Decoding.** For every active row, recover $b_i=1+\min_{p\in W^+}f_i(p)$. Its own $p_i$ has rank $b_i-1$. Every other private witness has rank at least $b_i$. Inactive cutoffs are zero. Output the first member $H'\in\mathcal H$, in a fixed public order, that contains $U(b)$ and avoids $W^-$. The target passes this test because $U(b)\subseteq H$. Every accepted $H'$ contains $P$. If $H'=U(a')$ included some $n\in N$, one row $i$ would satisfy $f_i(n)<a'_i$. Its retained negative minimizer $z_i$ satisfies $f_i(z_i)\le f_i(n)$, so $z_i\in H'$, a contradiction. On invalid messages return any fixed class member. This proves the lemma, including empty samples and tied ranks. ∎

## 2. Treewidth

Fix a width-$t$ tree decomposition, a public vertex order, and the auxiliary maps of Bourneuf et al. Their three-marker construction uses up to three sample vertices in ordered slots with an optional null symbol. The decoder reconstructs a separation $(A_1,A_2)$ with the target center $c\in A_1$, all sample vertices in $D=A_2$, and $S=A_1\cap A_2$ of size at most $2(t+1)$. [Three-marker construction in §§4–5](https://arxiv.org/html/2604.02949v1#S5)

For every candidate center $z\in A_1$ and every $x\in D$, every path from $z$ to $x$ meets $S$. Therefore

$$
 d_G(z,x)=\min_{s\in S}\big(d_G(z,s)+d_G(s,x)\big).
$$

The equality includes disconnected pairs with infinite distance. Every ball with admissible center, restricted to $D$, is a union of prefixes of the same $m=|S|$ ranks $f_s(x)=d_G(s,x)$. The inclusive cutoff for a ball of radius $r$ is $r-d_G(z,s)$, with the row disabled for a negative cutoff or an infinite offset. Add one to a nonnegative inclusive cutoff to get the strict cutoff of §1. In an $n$-vertex graph one can cap radii at $n$ and assign infinite rank the integer $n+1$.

Apply §1 to the subclass of traces on $D$ of balls centered in $A_1$. Choose the first eligible graph ball in a fixed public order. Its trace realizes the sample, and hence so does the ball on the original graph.

## 3. Cliquewidth

Use the source's rooted NLC decomposition of width at most $t$. Fix a realizing ball $B(c,r)$. With no positive examples, output the empty ball (the source permits radius $-1$). If $c$ belongs to a sample containing a positive point, then $c$ is positive. Store $c$ and a farthest positive $p$ from $c$, flag their roles, and return $B(c,d(c,p))$. This smaller ball retains all positives and excludes all negatives. The case $c=p$ is permitted.

For the remaining nonempty samples $c$ lies outside the sample. The source's three-marker encoding recovers two ordered cuts $(C_1,D_1),(C_2,D_2)$ with $c\in C_1\cap C_2$ and the sample contained in $D=D_1\cup D_2$. A missing cut has $D_j=\varnothing$. There are at most $t$ twin classes $U_i$ on the $D_1$ side of the first cut and at most $t$ twin classes $V_j$ on the $C_2$ side of the second. Both sides know these classes from the markers and the fixed decomposition. [Two distance identities and the marker construction, §6](https://arxiv.org/html/2604.02949v1#S6)

Use the following public rows and center-dependent offsets for candidate centers $z\in C_1\cap C_2$.

| Domain | Public rank at $x$ | Offset at $z$ |
| --- | --- | --- |
| $D_1$ | $d_G(U_i,x)$ | $d_{G[C_1\cup U_i]}(z,U_i)$ |
| $D_2$ | $d_{G[D_2\cup V_j]}(V_j,x)$ | $d_G(z,V_j)$ |

On each side the corresponding minimum of offset plus rank equals $d_G(z,x)$. Extend each rank by infinity outside its own side. Thus every admissible ball trace on $D$ is a union of at most $2t$ fixed row prefixes, including on any intersection of the two sides. Empty classes may be omitted. Apply §1 to this class of traces and output a realizing graph ball.

**Encoding cost for both applications.** The message contains one unordered labeled subsample of at most $2m+3$ distinct vertices. Use an activity mask of length $m$, a witness-membership bit for each retained point (its label supplies the sign), and three ordered indices into the publicly sorted retained set, with zero for a null marker. Repeated markers and overlap with witnesses are allowed. Each index costs at most $\lceil\log_2(2M+4)\rceil$ bits, using the public bound $M=2(t+1)$ on $m$. The decoder reads the mode and the locator slots before the cut-dependent mask. Special modes use only a constant number of further bits. Total cost is $O(t+1)$. The source's incidence-graph family shatters $k$ vertices and has both widths $O(k)$, giving worst-case lower bounds $\Omega(t)$ for both parameters. [Model and lower bounds, §1](https://arxiv.org/html/2604.02949v1#S1)

## Verification and scope

- [Compression.lean](Compression.lean) checks the certificate theorems `GraphBallCompression.proper_certificate` and `GraphBallCompression.proper_bits` and their private-witness and reconstruction lemmas in standard Lean 4.19.0. The latter theorem produces an actual Boolean list of length exactly $m$ and bounds both witness lists by $m$. The reconstruction predicate uses only membership and the mask on those rows. Any accepted member of the original family is a valid answer, so a fixed tie order gives a decoder. From this directory run `lean Compression.lean`. The main theorem uses the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
- The two graph reductions, the three-marker construction, bit packing and the lower bounds are justified on paper above. The Lean file starts with a family of row-union traces. The full graph corollaries and serialized encoder have not been formalized in Lean.
- [check_separator.py](check_separator.py) enumerates eligible separations in all simple labeled graphs on 1–4 vertices, then centers, radii and samples. It checks all candidate ball traces for consistency with the entire sample, with the separation supplied as input. [check_clique_cuts.py](check_clique_cuts.py) checks both cut distance identities on all 3–5 vertex simple labeled graphs. Each script runs with Python 3 and the standard library. The recorded totals are 329,230 separator instances and 334,016 distance checks, respectively.
- Priority search covered primary graph papers, title and parameter searches, author publication lists and indexed citations. As of 30 November 2026 we found no earlier proof of the two linear proper graph-ball bounds. This does not establish priority or originality of the abstract prefix lemma in isolation. The general linear sample-compression conjecture for arbitrary binary VC classes remains open in the latest primary source examined. [Earlier graph-ball results](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2022.31) · [General VC bound, November 2026](https://arxiv.org/abs/2611.25011)
