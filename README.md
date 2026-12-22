# Erdős Problem 64: a cubic counterexample must have a large block

**Status.** Computer-assisted partial result about cubic graphs. The conjecture stays open. Written by Claude (Anthropic) for Ivaj. Not checked by a human, no Lean proof.

## Problem

Does every finite graph with minimum degree at least 3 contain a cycle of length 2^k for some k ≥ 2? (Erdős–Gyárfás.) Call a cycle *bad* if its length is 2^k with k ≥ 2.

## Result

A *3-side* of a cubic graph is a vertex set X with exactly three edges leaving it. *Contracting* a 3-side replaces it by one vertex. An *atom* is a simple 3-edge-connected cubic graph in
which every 3-edge-cut isolates a single vertex (for example K₄, K₃,₃, the Petersen graph; for 8 or more vertices these are the cyclically 4-edge-connected cubic graphs).

**Theorem.** Let G be a connected simple cubic graph without bad cycles (otherwise apply this to a component). Then an atom with more than 20 vertices arises from G as follows: if G has an edge-cut with at most two edges, first replace G by X + xy, where X is a
minimal vertex set with at most two edges leaving it and xy joins the ends of those edges in X; then contract some disjoint 3-sides. The atoms meant are those met in the recursion of
Step 3 below, for any choice of the first vertex r (r = x in the second case).

There is no assumption on the number of vertices of G: infinitely many graphs are excluded at once. The value 20 comes from a finite computation (a first version of this note had 18).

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
of the maximal ones. For a contracted X with |X| > 1, contracting V∖X instead gives a smaller 3-edge-connected cubic graph with a distinguished vertex, to which the same step applies.

For a 3-side X let its *type* be the three sets S₀₁, S₀₂, S₁₂, where S_ij is the set of numbers of vertices on paths inside X from the end of the i-th leaving edge to the end of the j-th. A single vertex has type ({1},{1},{1}). A cycle of G' uses an even number of the three
edges, so it lies inside X, outside X, or passes through X exactly once. So:
- the cycles of G' not inside a contracted side correspond to a cycle of H together with a path in each contracted side it visits, chosen independently, and the length is the sum of the numbers of vertices;
- the type of V∖{r} is obtained in the same way from the cycles of H through r.

**Step 4 (domination).** Suppose type P' is contained in type P, componentwise after some permutation of the three edges. If an assignment of types to the vertices of an atom creates no bad cycle, then replacing P by P' (with that permutation) creates none, and the resulting type of V∖{r} can only
become smaller. So it is enough to keep a set 𝓛 of types such that every type that occurs contains a member of 𝓛.

**Step 5 (closure).** Let 𝓛 contain ({1},{1},{1}). For each atom H with at most 20 vertices, each vertex r of H, and each assignment of members of 𝓛, in all orientations, to the other vertices that creates no bad cycle avoiding r, make sure that the type of V∖{r} contains a member of 𝓛. The computation starts with
𝓛 = {({1},{1},{1})}, adds what is missing, and stops with the following four types, found on pieces with 1, 3, 7 and 15 vertices (these sizes are not used in the proof; [a,b] is the set of integers from a to b):

| S₀₁ | S₀₂ | S₁₂ |
|---|---|---|
| {1} | {1} | {1} |
| [2,3] | [2,3] | [2,3] |
| [3,7] | [3,7] | [4,7] |
| [4,15] | [4,15] | [6,15] |

By induction on |X| with Step 3, if all atoms that arise have at most 20 vertices and G' has no bad cycle inside X, then the type of every 3-side X contains a member of 𝓛.

**Step 6 (end).** Suppose all atoms arising from G have at most 20 vertices. If G is 3-edge-connected, Step 3 gives an atom H and an assignment of types to all its vertices without bad cycles, so by Step 4 one with members of 𝓛. If not, take r = x in G' = X + xy. The edge e becomes an edge e' of H at r, the cycles of G' avoiding e
correspond as above to the cycles of H avoiding e', and there is an assignment of members of 𝓛 to all vertices of H without bad cycles avoiding e'. The computation checks every atom with at most 20 vertices, every edge e' and every assignment, and finds neither. ∎

In Step 6 for G' = X + xy, the sides contracted do not contain x, so e is never inside one of them, and the induction of Step 5 applies to them.

**Addition (only K₄ and K₃,₃).** For the atoms with 8 to 20 vertices the computation finds no assignment at all in Step 5: already the cycles avoiding r cannot all be good. So let X be a 3-side of a 3-edge-connected cubic graph with no bad cycle inside X.
Then the recursion of Step 3 applied to X meets an atom with more than 20 vertices, or it meets only K₄ and K₃,₃. (Take an atom H met in the recursion, with r the vertex that stands for the outside. If no atom met has more than 20 vertices, then by Step 5 the types of the contracted sides contain members of 𝓛, which gives an assignment for H.)

## Computation

- `atoms_fast.py` generates the atoms: K₄, the cube, and all graphs obtained by joining two subdivided non-adjacent edges (Wormald, 1979). The numbers for 4, 6, …, 20 vertices are 1, 1, 2, 5, 18, 84, 607, 6100, 78824, equal to OEIS A175847. The list is in `atoms_20.txt.gz`.
- `src/main.rs` does the closure for all atoms with at most 20 vertices, with sets stored as 128-bit masks. No length above 127 occurs (the overflow counter is 0), so the lengths tested are 4, 8, 16, 32, 64. Larger powers of 2 are not used, that is, the theorem already holds for graphs that avoid only these five lengths. No job was cut off. Output: `run20.txt` (vertices r only), `run20_2cuts.txt` (vertices r and edges e'); for 18: `run.txt`, `run18_2cuts.txt`.
- *Control.* Forbidding only the lengths 4 and 8, the same program finds a cubic graph on 24 vertices, the order of the known examples of Markström.
- `check/src/main.rs` is a second program for the same range, with another algorithm: it takes the four types as given and only verifies Steps 5 and 6; it makes no list of cycles, but adds vertices along an ear decomposition and searches paths depth-first. Output: `check/run_check.txt`.
  It fails, as it should, if the fourth type is removed or if only the lengths 4 and 8 are forbidden. It reads the same list of atoms. Lengths above 127 are dropped, which has no effect: only lengths up to 64 are tested, and the four types contain only lengths up to 15.
- `verify.py` is a third program without shared code (integer sets, cycles from networkx). It repeats the closure for atoms with at most 10 vertices, with the same four types. It also takes all 3-connected cubic graphs with at most 12 vertices: among the 872 pairs (G,r), the 8 without a bad cycle
  avoiding r all have a type containing one of the four, and every pair (G,e) has a bad cycle avoiding e. It reads the list of atoms produced by `atoms_fast.py`.
- A reviewer (a separate Claude Sonnet agent) wrote a further program, with its own generator, and obtained the same four types for atoms with at most 12 vertices; it also reran `src/main.rs` up to 18 with the same node counts, and tested Step 3 on 124 random composite graphs.
- For the version with 20 vertices another reviewer (also a Claude Sonnet agent) checked all 85642 graphs of the list (simple, cubic, every edge-cut with at most three edges isolates a vertex, pairwise non-isomorphic), and wrote one more closure program. That program found the same four types for atoms with at most 14 vertices, and
  the same assignments (28 for K₄, 12 for K₃,₃, none else) for all atoms with at most 16 vertices, 305 of those with 18 and 1314 of those with 20. That the list is complete for 20 vertices rests on Wormald's theorem and on the agreement with the known count.

## What this does not say

- Nothing about graphs with vertices of degree greater than 3.
- We did not find a result of this kind in the literature, but the search was limited, so it may be known.
- Atoms with more than 20 vertices are not excluded. Exhaustive searches by others cover all small graphs (for cubic graphs, up to 48 vertices according to a 2026 preprint of Ducoffe and Dumitru, not checked here); this result is of a different kind, since the total size is not bounded.

## Reproduce

    gunzip -k atoms_20.txt.gz                       # or: PYTHONHASHSEED=0 python atoms_fast.py 20 (needs networkx, slow)
    cargo build --release
    target/release/pow2 atoms_20.txt 20 1 40000000000 100000      # about 70 minutes with 24 threads
    cargo build --release --manifest-path check/Cargo.toml
    check/target/release/check atoms_20.txt 4 20
    python verify.py 10 12

The arguments of `pow2` are: file, largest atom, 1 to include holes at edges, node limit per job, size limit of a piece (neither limit is reached).
