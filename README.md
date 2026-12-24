# List growth under interleaving

Lean 4 formalization of the general-code results in *When Does Interleaving Enlarge a Decoding List?*

An array is a list of codewords, one per row. A column counts as one error if any entry in it differs from the received array. Write $d$ for the minimum distance, $w<d$ for the radius, $g=d-w$, $t=\lfloor d/g\rfloor$, and $L$ for a scalar list bound at the same radius.

For $t=4$ and $L\ge 3$, the largest possible list, allowing all finite alphabets, codes and widths with scalar maximum $L$, satisfies

$$
\left\lfloor\frac{(L+1)^2}{4}\right\rfloor
\le A_4(L) \le
\left\lfloor\frac{(L+4)^2}{4}\right\rfloor .
$$

Both inequalities have Lean proofs. The upper bound starts from Hamming distance and applies to every finite list. The lower bound supplies a code with exact distance four and scalar maximum $L$ at radius three. Its designated center has exactly the claimed number of candidates. The two finite bounds leave a linear gap.

## Reproduce

Install [Elan](https://lean-lang.org/install/), clone this repository, and run the following in its root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The toolchain is Lean 4.36.0. The manifest pins mathlib to [fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The build treats warnings as errors. [Audit.lean](Audit.lean) prints the axiom dependencies of 18 named statements. The expected set for each is `propext`, `Classical.choice`, and `Quot.sound`.

## What is checked

Start with [Main.lean](Interleaved/Main.lean). Its `Instance` has exactly the radius, distance, scalar list, row membership and column error hypotheses. [Geometry.lean](Interleaved/Geometry.lean) constructs a finite combinatorial model from these inputs. The width is unrestricted in the upper bounds. In particular, no graph sparsity assumption is required of the caller.

| Manuscript | Lean entry points |
| --- | --- |
| Theorem 1, weighted inequality and real power bound | [Instance.weighted_bound](Interleaved/Main.lean), [Model.weighted](Interleaved/Weighted.lean), [F_le_rpow](Interleaved/Power.lean) |
| Theorem 1, exact size for $L=2$ | [two_upper and two_lower](Interleaved/Two.lean) |
| Theorem 1, equality at $t=2,3$ | [Early.Two.attained, Early.Three.attained, Early.Attains.optimal](Interleaved/Early.lean) |
| Lemma 2, integer split | [F_split](Interleaved/Potential.lean) |
| Proposition 3, strictness for $L\ge3$ and $t\ge4$ | [Model.strict_bound](Interleaved/Strict.lean), [Instance.strict_list_bound](Interleaved/Main.lean) |
| Theorem 4, upper bound | [Instance.four_upper](Interleaved/Main.lean), [Model.four_aux](Interleaved/Upper.lean), [two_partition_bound](Interleaved/Graph.lean) |
| Theorem 4, explicit lower bound and exact ball at its center | [Four.lower_bound and Four.candidates_iff](Interleaved/Construction.lean) |
| Corollary 5, uniform loss and dyadic formula | [G_split and G_uniform](Interleaved/Envelope.lean), [Model.refined, Model.uniform_loss and Model.dyadic_loss](Interleaved/Refined.lean) |

The functions `F c n` and `G c n` use $c=L-1$. The coefficient $1/4$ follows by comparing the two explicit finite inequalities. There is no separate asymptotic limit theorem. [StrictFour.lean](Interleaved/StrictFour.lean) also gives a direct proof of strictness at four, independent of the general induction.

## Scope and provenance

The linear-code classification at $w=2d/3$, the repeated Hamming code analysis, the decoder call bounds and the final field-size criterion remain paper proofs. This repository does not certify the complete manuscript.

OpenAI Codex developed the arguments and wrote the Lean proofs under human direction. No part of the contribution is claimed to have been checked and understood by a human. Kernel checking establishes the Lean statements under their stated assumptions. It does not establish novelty or the accuracy of the translation of every claim in the paper.
