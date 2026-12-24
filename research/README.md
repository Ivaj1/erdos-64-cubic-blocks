# Research notes on Erdős Problem 64

These two AI-assisted notes are available for external review. The general and cubic conjectures remain open. The original [atom theorem and certificate](../README.md#result) are separate. Their certified atom cutoff remains 22. The computation at 24 remains uncertified.

1. **[A polynomial excess of degree-three vertices in minimal counterexamples](excess/note.pdf)** · [Source, Lean and checks](excess/README.md). For a counterexample minimizing order and then edges, the written argument gives $\ell\ge 2n/3+n^{1/(2+\log_3 16)}/30$. The Lean theorem `EG.minimal_polynomial` requires `build`. The fixed bound of `EG.minimal_four` independently formalizes a consequence of [Zackary Loevseth's earlier statement](https://github.com/ZackaryLoevseth/erdos-64-excess-degree-bounds).
2. **[Polynomial height bounds for two types of strips](strips/note.pdf)** · [Source, Lean and checks](strips/README.md). The height bounds are $H<4096w^8$ for interval rails, $H<w^8$ for their bipartite case and $H<Q^7$ for linked pairs in the absence of a dyadic cycle. The expansion obstruction shows why the thresholds cannot be assumed in arbitrary cubic graphs. `Rail.polynomial` and `Seam.polynomial` each require the corresponding `Descent` hypothesis.

Each folder is self-contained. From the repository root, run the following with a prepared Mathlib 4.24.0 checkout. Omit the optional argument for the integrity checks and finite experiments alone.

```sh
python3 -B research/excess/verify.py --mathlib /path/to/mathlib4
python3 -B research/strips/verify.py --mathlib /path/to/mathlib4
```

**Review request.** A separate AI review reproduced the Lean checks. Neither note has been validated by a human referee. The most helpful checks would address the steps in prose that construct the hypotheses above. Please identify the note, section and disputed inference, or provide a counterexample to the stated lemma.
