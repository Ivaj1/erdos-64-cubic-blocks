# A polynomial excess of degree-three vertices in minimal counterexamples

[Read the English note (PDF)](note.pdf) · [LaTeX source](note.tex) · [Lean statements](Lean/Minimal.lean) · [Companion strip note](../strips/README.md)

**Partial result for Erdős Problem 64.** The conjecture asks whether every nonempty finite simple graph of minimum degree at least three contains a simple cycle of length $2^k$ for some integer $k\ge2$.

Suppose a counterexample is chosen first by minimum order $n$, then by minimum number of edges among all counterexamples of that order. If $\ell$ counts degree-three vertices, the written proof gives

$$
\ell \ge \frac{2n}{3}+\frac{n^{1/(2+\log_3 16)}}{30}.
$$

The argument uses the auxiliary graph of [Ducoffe and Dumitru](https://arxiv.org/html/2609.28594v1), two increasing path partitions and a discrete packing by base-16 words. The minimality assumption ranges over all counterexamples. The estimate is automatic on cubic graphs. Both versions of the conjecture remain open here.

**Attribution.** [Zackary Loevseth's earlier statement](https://github.com/ZackaryLoevseth/erdos-64-excess-degree-bounds) and [historical archive](https://github.com/ZackaryLoevseth/Erd-s-Problem-64/blob/main/proofs/minimal-counterexample-excess-theorem.md) give $3\ell\ge2n+s+4$ with $s=\sum_{\deg v\ge4}(\deg v-4)\ge0$. For the minimum-order, minimum-size setting, `EG.minimal_four` is an independent formalization of the consequence $3\ell\ge2n+4$. It does not formalize the full excess-sensitive inequality. We claim no priority. Other comparisons and sources are in Section 6 of the note.

## Exactly what is checked

| Part | Status |
| --- | --- |
| Fixed corollary | [EG.minimal_four](Lean/Minimal.lean) follows from the finite nonempty graph model and its minimality assumptions. |
| Growing term | **[EG.minimal_polynomial](Lean/Minimal.lean) requires `build`.** If $h=n-\ell>0$ and $100B\le h$, the hypothesis supplies a common [Layout](Lean/GraphBound.lean). Here $B$ is the total positive deficit from degree four of the auxiliary graph. |
| Construction still in prose | Sections 2–4 construct increasing paths, the [Route](Lean/Bands.lean) and endpoint errors for marked positions, and the component-to-pair double count. Producing these data simultaneously from the input graph remains to be formalized. |
| Checked implications | Auxiliary construction and doubling, degeneracy, local pairing, interval realizability from turn data, [integer packing](Lean/Packing.lean), scale selection and [real exponent](Lean/Endpoint.lean). |

The replay covers 17 project modules and 417 theorems including generated declarations. It skips two compiler-generated execution entries and no theorem. The transitive axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Finite checks and review request

[adversarial.py](adversarial.py) tests 25,400 increasing color assignments through six vertices, 406,398 consecutive blocks after excluding four-cycles, and negative controls. A separate optional-detour example on 576 vertices has a [graph](examples/layers.graph.json), [certificate](examples/layers.cert.json), [generator](layers.py) and [independent cycle checker](check_detours.py). These experiments are separate from the proof.

This work was developed with AI assistance. A separate AI review (Astra 6.3 Medium) reproduced the proof check. There has been no human validation. **External review is welcome**, especially of simultaneous substitutions, the common middle contribution in (2), and the double count in Section 4. Please give the section and the exact step you are questioning.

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
