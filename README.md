# List growth under interleaving

Lean 4 proofs for *When Does Interleaving Enlarge a Decoding List?*

An array is a list of codewords, one per row. A column counts as one error if any entry in it differs from the received array. Write $d$ for the minimum distance, $w<d$ for the radius, $g=d-w$, $t=\lfloor d/g\rfloor$, and $L$ for a scalar list bound at the same radius.

For $t=4$ and $L\ge 3$, the largest possible list, allowing all finite alphabets, codes and widths with scalar maximum $L$, satisfies

$$
\left\lfloor\frac{(L+1)^2}{4}\right\rfloor
\le A_4(L) \le
\left\lfloor\frac{(L+4)^2}{4}\right\rfloor .
$$

Both inequalities have Lean proofs. The upper bound starts from Hamming distance and applies to every finite list. The lower bound supplies a code with exact distance four and scalar maximum $L$ at radius three. Its designated center has exactly the claimed number of candidates. The two finite bounds leave a linear gap.

At the first growth threshold $d=3g$, $w=2g$, a linear code over a field with $q$ elements has a second description. If one list exceeds the scalar maximum, its syndrome space is a plane with a disjoint block of $g$ coordinates for each direction. The list consists of all pairs of directions. [Pairs.lean](Interleaved/Pairs.lean) proves both directions of the attainable-pair classification and the exact maximum increase, including the exception for ternary codes with even $g$.

## Reproduce

Install [Elan](https://lean-lang.org/install/), clone this repository, and run the following in its root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The toolchain is Lean 4.36.0. The manifest pins mathlib to [fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The build treats warnings as errors. [Audit.lean](Audit.lean) prints the axiom dependencies of 41 named statements. The only permitted dependencies are `propext`, `Classical.choice`, and `Quot.sound`.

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
| Theorem 6, classification at a center and over all centers | [Plane.growth](Interleaved/Plane.lean), [Plane.complete_count](Interleaved/PlanePairs.lean), [Threshold.classification](Interleaved/Maxima.lean) |
| Equivalent embedded Hamming code | [Threshold.plane_iff_copy](Interleaved/PlaneCopy.lean), [Threshold.copy_lower](Interleaved/Embedding.lean) |
| Lemma 7, scalar maximum after repetition | [Hamming.perfect](Interleaved/Hamming.lean), [Repeat.upper](Interleaved/RepeatUpper.lean), [Repeat.attained](Interleaved/Repeat.lean) |
| Theorem 8, all attainable pairs and the greatest increase | [Threshold.attainable_iff and Threshold.largest_increase](Interleaved/Pairs.lean) |
| Theorem 9, general decoder | [Decoder.decode_correct and Decoder.one_call](Interleaved/Decoder.lean) |
| Theorem 10, linear decoder at the threshold | [Decoder.critical_correct](Interleaved/DecoderThreshold.lean), [Decoder.decode_at_threshold](Interleaved/Reference.lean) |
| Proposition 11, sufficient field size | [Projection.field_size](Interleaved/Projection.lean), [Projection.field_size_exact](Interleaved/FieldSize.lean) |

The functions `F c n` and `G c n` use $c=L-1$. The coefficient $1/4$ follows by comparing the two explicit finite inequalities. There is no separate asymptotic limit theorem. [StrictFour.lean](Interleaved/StrictFour.lean) also gives a direct proof of strictness at four, independent of the general induction.

## Scope and provenance

[Threshold.words and Peak](Interleaved/Threshold.lean) use column distance and quantify over every received array. The scalar width is `Unit`. [Threshold.at_center](Interleaved/Centers.lean) proves equality of list sizes under subtraction from the received array. The syndrome map is the quotient by the code. [Threshold.Copy](Interleaved/Copy.lean) represents a repeated Hamming subcode by disjoint blocks with arbitrary nonzero coordinate scalings.

[Decoder.Spec](Interleaved/DecoderRows.lean) fixes the full and bounded scalar queries. Both decoders return the exact list and explicit upper bounds on the numbers of calls. The linear decoder tests all input rows, scans directions until failure, and solves a successful plane by radius-zero calls with erasures. It needs at most one full call and $B+8BL$ bounded calls. [Reference.lean](Interleaved/Reference.lean) instantiates the interfaces by finite filtering.

The counts refer to the mathematical recursion with local reuse of probe results. The code uses classical finite sets. Runtime, enumeration delay, and the implementation of an efficient scalar oracle lie outside the formalization. The polynomial auxiliary-work argument in Section 5 assumes lazy enumeration of field elements.

OpenAI Codex developed the arguments and wrote the Lean proofs under human direction. No part of the contribution is claimed to have been checked and understood by a human. Kernel checking establishes the Lean statements under their stated assumptions. It does not establish novelty or the accuracy of the translation of every claim in the paper.
