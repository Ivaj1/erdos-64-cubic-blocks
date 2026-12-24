# Erdős Problem 64: a cubic counterexample must have a large block

**Status.** Computer-assisted partial result about cubic graphs. The conjecture stays open. Written by Claude (Anthropic) for Ivaj. Not checked by a human, no Lean proof.

**Additional research for review.** Two separate [research notes](research/README.md) give a [degree-three bound for minimal counterexamples](research/excess/note.pdf) and [height bounds for layered subgraphs](research/strips/note.pdf). They include partial Lean formalizations. The status above and the certificate below concern the original atom theorem.

## Problem

Does every finite graph with minimum degree at least 3 contain a cycle of length 2^k for some k ≥ 2? (Erdős–Gyárfás.) Call a cycle *bad* if its length is 2^k with k ≥ 2.

## Result

A *3-side* of a cubic graph is a vertex set X with exactly three edges leaving it. *Contracting* a 3-side replaces it by one vertex. An *atom* is a simple 3-edge-connected cubic graph in
which every 3-edge-cut isolates a single vertex (for example K₄, K₃,₃, the Petersen graph; for 8 or more vertices these are the cyclically 4-edge-connected cubic graphs).

**Theorem.** Let G be a connected simple cubic graph without bad cycles (otherwise apply this to a component). Then an atom with more than 22 vertices arises from G as follows: if G has an edge-cut with at most two edges, first replace G by X + xy, where X is a
minimal vertex set with at most two edges leaving it and xy joins the ends of those edges in X; then contract some disjoint 3-sides. The atoms meant are those met in the recursion of
Step 3 below, where the first vertex r is arbitrary if G is 3-edge-connected, and r = x otherwise. (Deeper atoms arise by contracting 3-sides and also the complement V∖X of a 3-side X, which is again a 3-side.)

There is no assumption on the number of vertices of G: infinitely many graphs are excluded at once. The value 22 comes from a finite computation with a certificate that a short Python program checks in a few minutes (earlier versions of this note had 18 and 20, without certificate).

## Proof

All graphs are finite; d(X) is the number of edges leaving X. In a cubic graph d(X) ≡ |X| (mod 2).

**Step 1 (small cuts).** Let G be a connected simple cubic graph without bad cycles that is not 3-edge-connected, and let X be an inclusion-minimal nonempty proper vertex set with d(X) ≤ 2.
- d(X) ≠ 0 as G is connected. If d(X) = 1, let x ∈ X be the end of the leaving edge. X ≠ {x}, and d(X∖{x}) = 2, against minimality. So d(X) = 2.
- Let the leaving edges end at x, y ∈ X. If x = y, then X∖{x} is nonempty with one leaving edge, a contradiction. So x ≠ y.
- If xy is an edge of G, then X∖{x,y} has d ≤ 2, and it is nonempty since x has a third neighbour, which lies in X∖{x,y}. This contradicts minimality. So X + xy is a simple cubic graph.
- X + xy is 3-edge-connected. Suppose S | T is a cut of it with at most 2 edges. If x, y lie on the same side, say T, then d_G(S) ≤ 2 with S a proper nonempty subset of X. If x ∈ S and y ∈ T, then xy is one of the cut edges and S has
  at most 1 edge to T in G plus the edge leaving at x, so d_G(S) ≤ 2. Both contradict minimality.

Put G' = X + xy and e = xy. No bad cycle of G' avoids e, since those cycles are cycles of G. If G is 3-edge-connected, put G' = G and no e.

**Step 2 (3-sides are laminar).** Let G' be 3-edge-connected and cubic, r a vertex, and X, Y 3-sides not containing r. Then X ⊆ Y, Y ⊆ X or X ∩ Y = ∅. Otherwise X∩Y, X∖Y, Y∖X and the complement of X∪Y are
nonempty. From d(X∖Y) + d(Y∖X) ≤ d(X) + d(Y) = 6 and 3-edge-connectivity, d(X∖Y) = 3. From d(X∩Y) + d(X∪Y) ≤ 6, d(X∩Y) = 3. But d(X) = d(X∖Y) + d(X∩Y) − 2e(X∖Y, X∩Y) is then even, a contradiction.

**Step 3 (atoms and pieces).** Let r be a vertex of G'. The maximal 3-sides X with r ∉ X and X ≠ V∖{r} are disjoint and, together with {r}, partition V (single vertices are 3-sides). Contract them. The result H is cubic and 3-edge-connected. It has at least 4 vertices:
V∖{r} itself is excluded, so there are at least two parts besides {r}, and the number is even. So it is simple: two parallel edges in a cubic graph with more than two vertices give a cut with at most 2 edges. H is an atom: a 3-edge-cut of H with at least two vertices on both sides gives a 3-side of G' that avoids r, is different from V∖{r} and strictly contains one
of the maximal ones. For a contracted X with |X| > 1, contracting V∖X instead gives a smaller 3-edge-connected cubic graph with a distinguished vertex (it is simple for the same reason, so the three edges leaving X end in three different vertices of X), to which the same step applies.

For a 3-side X let its *type* be the three sets S₀₁, S₀₂, S₁₂, where S_ij is the set of numbers of vertices on paths inside X from the end of the i-th leaving edge to the end of the j-th. A single vertex has type ({1},{1},{1}). A cycle of G' uses an even number of the three
edges, so it lies inside X, outside X, or passes through X exactly once. So:
- the cycles of G' not inside a contracted side correspond to a cycle of H together with a path in each contracted side it visits, chosen independently, and the length is the sum of the numbers of vertices;
- the type of V∖{r} is obtained in the same way from the cycles of H through r.

**Step 4 (domination).** Suppose type P' is contained in type P, componentwise after some permutation of the three edges. If an assignment of types to the vertices of an atom creates no bad cycle, then replacing P by P' (with that permutation) creates none, and the resulting type of V∖{r} can only
become smaller. So it is enough to keep a set 𝓛 of types such that every type that occurs contains a member of 𝓛.

**Step 5 (four types are enough).** Let 𝓛 consist of the following four types ([a,b] is the set of integers from a to b; they are realised by pieces with 1, 3, 7 and 15 vertices, which is not used):

| S₀₁ | S₀₂ | S₁₂ |
|---|---|---|
| {1} | {1} | {1} |
| [2,3] | [2,3] | [2,3] |
| [3,7] | [3,7] | [4,7] |
| [4,15] | [4,15] | [6,15] |

An *assignment* for a set of vertices of an atom H gives each of them a member of 𝓛 in some orientation (some order of its three edges). A cycle all of whose vertices are assigned is bad for the assignment if one can choose a number from the set used at each of its vertices so that the sum is 4, 8, 16, 32 or 64. (Larger powers of 2
are not used: the theorem already holds for graphs that only avoid these five lengths.) The finite statements are:

- **(F1)** If H is an atom with 8 to 22 vertices and r is a vertex of H, then every assignment for V(H)∖{r} has a bad cycle.
- **(F2)** If H is K₄ or K₃,₃ and r is a vertex of H, then every assignment for V(H)∖{r} without a bad cycle gives a type of V(H)∖{r} that contains a member of 𝓛.
- **(F3)** If H is K₄ or K₃,₃ and e is an edge of H, then every assignment for V(H) has a bad cycle that avoids e.

By induction on |X| with Steps 3 and 4: if all atoms that arise have at most 22 vertices and G' has no bad cycle inside X, then the type of every 3-side X contains a member of 𝓛. Indeed, the types of the contracted sides contain members of 𝓛, this gives an assignment for V(H)∖{r} without a bad cycle, so H is K₄ or K₃,₃ by (F1), and (F2) applies.

**Step 6 (end).** Suppose all atoms arising from G have at most 22 vertices. If G is 3-edge-connected, Step 3 gives an atom H and, by Steps 4 and 5, an assignment for V(H) without bad cycles. If not, take r = x in G' = X + xy. The sides contracted do not contain x, so e is never inside one of them, Step 5 applies to them, and
e becomes an edge e' of H at r. The cycles of G' avoiding e correspond as above to the cycles of H avoiding e', so there is an assignment for V(H) in which every bad cycle uses e'. In both cases there is an assignment for V(H) in which every bad cycle uses one fixed edge e' at r, hence none avoids r.
Restricted to V(H)∖{r} it contradicts (F1) if H has at least 8 vertices, and otherwise it contradicts (F3). ∎

**Addition (only K₄ and K₃,₃).** The proof shows a little more. Let X be a 3-side of a 3-edge-connected cubic graph with no bad cycle inside X. Then the recursion of Step 3 applied to X meets an atom with more than 22 vertices, or it meets only K₄ and K₃,₃.

## The certificate for (F1)

Let K be a graph with all degrees 2 or 3. At a vertex of degree 3 of K an assignment uses all three sets of a type, at a vertex of degree 2 only one of them, and it is enough to consider the minimal sets {1}, [2,3], [4,7], [6,15]. Call K *unfillable* if every assignment for its vertices has a bad cycle.
If K is unfillable and is a subgraph (not necessarily induced) of H∖r, then every assignment for V(H)∖{r} has a bad cycle, because the assignment restricted to K has one.

So (F1) follows for H and all its vertices r at once from a few unfillable subgraphs of H whose vertex sets have no vertex in common: each r is missed by one of them. It turns out that 401 unfillable graphs, with 6 to 16 vertices, are enough for all 1280920 atoms with 8 to 22 vertices.

- `library.txt`: the 401 unfillable graphs (number of vertices, then edges).
- `cert.txt.gz`: one line for each atom. First the neighbours with a larger letter of the vertices a, b, c, …, separated by commas; then the witnesses: the number of the library graph (line number from 0) and the images of its vertices 0, 1, 2, ….
- `verify_cert.py` (Python, standard library only) checks that the library graphs are unfillable by trying all assignments, that each line is a simple cubic graph with correctly embedded witnesses without a common vertex, and (F2) and (F3). It does not test that the graphs are cyclically 4-edge-connected (more graphs than necessary would do no harm). Output: `verify_cert.out`.

    python verify_cert.py library.txt cert.txt.gz

**The list of atoms is complete.** By a theorem of Wormald (1979) all cyclically 4-edge-connected cubic graphs arise from K₄ and the cube by repeatedly subdividing two non-adjacent edges and joining the two new vertices. `cert/src/gen.rs` does this, with isomorphic copies recognised by a canonical form; it takes about 15 seconds with 24 threads up to 22 vertices. The numbers
for 4, 6, …, 22 vertices are 1, 1, 2, 5, 18, 84, 607, 6100, 78824, 1195280, equal to OEIS A175847. Up to 20 vertices the list was also made with a separate program (`old/atoms_fast.py`, isomorphism test of networkx), and both lists have the same canonical forms (`cert gen 4 20 canon` and `cert old/atoms_20.txt 4 20 canon` print the same digest).
`verify_cert.py` prints the numbers of lines per order, and `cert cert.txt 8 22 canon` shows that the lines of the certificate are pairwise non-isomorphic and are the same graphs that the generator makes (same digest).

## Addition: 24 vertices, without certificate

The same program also finished for all 20297600 atoms with 24 vertices (this number equals the next term of OEIS A175847): each of them has unfillable subgraphs without a common vertex, so (F1) holds for them as well, and the theorem with 24 in place of 22 follows.
**This case rests on one program only.** No certificate was written (it would be too large for this repository), no second program checked it, and it is not part of the theorem above. It took four hours on a busy machine: `cert gen 24 24 out 24 nocert`; log: `run24_nocert.txt`.
The program stops with an error as soon as one atom has no such subgraphs.

## Other checks

- `old/src/main.rs` (closure computed from the single vertex, with a list of all cycles of each atom) finds the four types by itself, for all atoms with at most 20 vertices. `old/check/src/main.rs` verifies (F1), (F2), (F3) up to 20 vertices by trying all assignments for every atom, without the certificate. They need about 70 and 20 minutes with 24 threads. Outputs are next to them.
- *Controls.* `old/check` fails, as it should, if the fourth type is removed or if only the lengths 4 and 8 are forbidden. With only 4 and 8 forbidden `old/src/main.rs` finds a cubic graph on 24 vertices, the order of the known examples of Markström.
- `old/verify.py` (integer sets, cycles from networkx) repeats the closure for atoms with at most 10 vertices. It also takes all 3-connected cubic graphs with at most 12 vertices: among the 872 pairs (G,r), the 8 without a bad cycle avoiding r all have a type containing one of the four, and every pair (G,e) has a bad cycle avoiding e.
- A reviewer (a separate Claude Sonnet agent) checked this version with its own programs: all 401 library graphs are unfillable, and edge-minimal with this property; all 1280920 lines of the certificate are correct, cyclically 4-edge-connected and pairwise non-isomorphic; among 1.8 million random cyclically 4-edge-connected cubic graphs
  with 14 to 22 vertices none was missing from the list (this covered 450616 of the 1195280 graphs with 22 vertices, and nearly all smaller ones); (F1) holds by trying all assignments, without the certificate, for all atoms with 8 to 14 vertices and for samples with 16 and 18. Two earlier reviewers of the same kind checked the versions with 18 and 20 vertices.

## What this does not say

- Nothing about graphs with vertices of degree greater than 3.
- We did not find a result of this kind in the literature, but the search was limited, so it may be known.
- Atoms with more than 22 vertices are not excluded. Exhaustive searches by others cover all small graphs (for cubic graphs, up to 48 vertices according to a 2026 preprint of Ducoffe and Dumitru, not checked here); this result is of a different kind, since the total size is not bounded.

## Reproduce

    python verify_cert.py library.txt cert.txt.gz                 # the finite part, about one minute with 8 processes
    cargo build --release --manifest-path cert/Cargo.toml         # only to make the lists again
    gunzip -k cert.txt.gz
    cert/target/release/cert gen 8 22 canon                       # numbers of atoms and a digest of their canonical forms
    cert/target/release/cert cert.txt 8 22 canon                  # the same digest
    cert/target/release/cert gen 8 22 out                         # writes out_library.txt and out_cert.txt; the library can differ between runs
