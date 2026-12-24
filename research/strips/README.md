# Polynomial height bounds for two types of strips

[Read the English note (PDF)](note.pdf) · [LaTeX source](note.tex) · [Sources and data](SOURCES.md) · [Companion degree-three note](../excess/README.md)

**Partial results for Erdős Problem 64.** The conjecture asks whether every nonempty finite simple graph of minimum degree at least three contains a simple cycle of length $2^k$ for some integer $k\ge2$. Call this a dyadic cycle. Both the general and cubic cases remain open here.

The note proves two sufficient conditions for a dyadic cycle in a subgraph with $H$ nonempty consecutive levels.

- **A.** Vertical paths, each active over one interval of levels, with a perfect matching at each level. Let $w$ count all paths including singletons. Without a dyadic cycle, $H<4096w^8$, and $H<w^8$ if the strip is bipartite.
- **B.** Each slot is a pair of vertices. From one end there are at most two links to opposite ends at the next level and at most two links arrive at each receiving end. With $m$ slots and $e$ links, put $Q=2m-e$. Without a dyadic cycle, $H<Q^7$.

For complete strips these bounds improve the asymptotic growth of the specific quasipolynomial upper bounds in the [full rail](https://itsdavis.com/solved-conjectures/results/erdos-gyarfas-abelian-covers/full-rail-strip-cycles/) and [two-permutation](https://itsdavis.com/solved-conjectures/results/erdos-gyarfas-abelian-covers/two-permutation-strip-cycles/) notes curated by Cinna Davis and OpenAI Codex. No priority claim is made.

Section 6 applies the estimates to perfect matchings and oriented 2-factors, with a leaf-component argument for bridges. Sections 8–9 exhibit families of arbitrarily large girth on both sides of applicability. Sufficient expansion precludes either height threshold even for subgraphs. This rules out an argument that simply assumes one of the two structures is always present at the required height.

## Exactly what is checked

| Part | Status |
| --- | --- |
| Closing an even route | [Rail.reached_power](Lean/Reach.lean) constructs a simple dyadic cycle under the interval, partner, scale and reachability assumptions. |
| Theorem A | **[Rail.polynomial](Lean/Growth.lean) requires `Rail.Descent`.** [Grades and phases](Lean/Cuts.lean), selection, thresholds and averaging have checked lemmas. Building the cut subgraphs, relabeling paths, summing the change budgets and transferring the smaller instances remain in prose. |
| Theorem B | **[Seam.polynomial](Lean/Fork.lean) requires `Seam.Descent`.** Closure from specified disjoint paths, deficit arithmetic and scale selection have checked lemmas. Constructing the matchings, terminal paths, separator and smaller instances remains in prose. |
| Other results | [EG.mixed_power](Lean/Coins.lean) proves the two-scale detour criterion from a certificate. [Barrier.order](Lean/Barrier.lean) proves the order bound from expansion and the given cut and deficit bounds. The probabilistic existence argument is written. |

The replay covers 13 project modules and 353 theorems including generated declarations. It skips one compiler-generated execution entry and no theorem. The transitive axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Finite checks and review request

[stress.py](stress.py) compares 14,000 parity queries with direct enumeration and tests cuts and changes of color. The direct search in [strip.py](strip.py) does not implement the full induction. Failure to find a cycle is inconclusive. [forks.py](forks.py) tests two-path reachability versus a separator on 800 instances. [regression.py](regression.py) checks the 122-vertex graph from RA fangtang for lengths 4, 8, 16 and 32. [SOURCES.md](SOURCES.md) credits the data under CC BY 4.0 and records the conversion. The [independent checker](check_cycle.py) verifies [three examples](examples/) of simple cycles of lengths 1,024, 256 and 32. No finite test establishes the general bounds.

This work was developed with AI assistance. A separate AI review (Astra 6.3 Medium) reproduced the proof check. There has been no human validation. **External review is welcome**, especially of the root-change budget in Section 3, the persistent paths and endpoint choices in Section 5, and the obstruction in Sections 8–9.

## Reproduce from this directory

Run the first command for hashes and finite tests. The second includes a clean Lean build and kernel replay. Replace the example path with a prepared checkout.

```sh
python3 -B verify.py
python3 -B verify.py --mathlib /path/to/mathlib4
```

The finite tests use only the Python standard library. Tested on Linux with Python 3.12.14. Use normal Python with assertions enabled. Git, Lean and Lake are required for the proof check. The pinned releases are [Lean 4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0), commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`, and [Mathlib 4.24.0](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7), commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, with the dependencies fixed by its manifest.

With Lean available, an alternative for a new Mathlib directory is

```sh
USE_FRO_CACHE=1 python3 -B Lean/verify_lean.py --prepare /path/to/new/mathlib4
```

That command needs network access for GitHub and the Mathlib cache. [The verifier](Lean/verify_lean.py) validates versions, gets Lake's search path and builds the project's sources in a fresh temporary directory. [Inspect.lean](Lean/Inspect.lean) prints the statements and assumptions. [Replay.lean](Lean/Replay.lean) replays project declarations with only the external dependencies preloaded, using the same Lean kernel. Lean and imported modules remain in the trust base. No local axiom, proof placeholder or native decision procedure is used in the proof modules.

For an optional typeset build with pdfLaTeX and ReportLab (tested with 4.4.9), run `python3 -B build_pdf.py --output /tmp/rebuilt-note.pdf`. The diagram is generated locally. PDF bytes may depend on tool versions. [SHA256SUMS](SHA256SUMS) covers the distributed files except itself.
