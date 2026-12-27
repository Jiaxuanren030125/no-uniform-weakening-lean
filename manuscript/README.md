# From the manuscript to Lean

[Eight-page revision](Ren_Lean_revision.pdf) · [LaTeX source](Ren_Lean_revision.tex) · [Formal statements](../TDA/Paper.lean) · [Verification records](../verification/README.md)

Page numbers refer to the revision in this directory. The mathematical starting point is Jiaxuan Ren's [Zenodo preprint, v006](https://doi.org/10.5281/zenodo.24545866). The revision gives explicit definitions, rewrites the proofs and numbers two intermediate propositions. It discloses AI assistance with the formalization and drafting.

For a quick check of conventions, columns are sources and rows are destinations. In (1), first intersect the forward and backward sets for a single left vertex. Only then take the union over the left vertices in $S$. Example 2 shows that reversing those two operations changes the answer from 3 to 15.

| Result or calculation | Page | Lean declaration or file |
| --- | ---: | --- |
| Definitions 1–2 and (1). Each row has one 1. A single left vertex witnesses both walks. | 1 | [`CI.rowSimple_iff`](../TDA/CI/Rows.lean#L19) · [`CI.simple_iff`](../TDA/CI/Problem.lean#L59) · [`neighbors`](../TDA/CI/Profile.lean#L14) |
| Example 1. Matching changes between radii 1 and 3. | 1 | [`Examples.change_of_radius`](../TDA/Examples.lean#L85) |
| Theorem 1 and (2). Exact counts, the strict deficit and both growth rates. | 2, 5 | [`Paper.theorem_1`](../TDA/Paper.lean#L19) · [`strict_defect`](../TDA/CI/Main.lean#L54) · [`theorem1_growth`](../TDA/CI/Growth.lean#L194) |
| Definition 3 and column 30. Shift, query and update endpoints. | 2 | [`lowBit`](../TDA/CI/DyadicFenwick.lean#L34) · [`integerH_column30`](../TDA/CI/Integer.lean#L147) · [`integerCH_column30`](../TDA/CI/Integer.lean#L158) |
| Proposition 1. Factorization by even and odd sites. | 3 | [`Paper.proposition_1`](../TDA/Paper.lean#L50) · [`double_factor`](../TDA/CI/Dyadic.lean#L161) |
| Equation (3) and Lemma 1. Tensor words and binary weight. | 3 | [`Seed.tensor`](../TDA/CI/Tensor.lean#L86) · [`closed_walk_lower_bound`](../TDA/CI/Binary.lean#L115) |
| Equations (4) and (5). Square inverse in both orders. | 4 | [`sqA`](../TDA/CI/Square.lean#L24) · [`sqB`](../TDA/CI/Square.lean#L34) · [`sq_inverse`](../TDA/CI/Inverse.lean#L44) |
| Lemma 2. Each projected leg has length at most $2c-1$. | 4 | [`project_mutual`](../TDA/CI/Projection.lean#L135) |
| Equations (6) and (7). The four arcs at the chosen copies. | 5 | [`step_arcs`](../TDA/CI/Canonical.lean#L118) · [`char_two_diagonal`](../TDA/CI/Canonical.lean#L135) · [`char_two_entries`](../TDA/CI/Canonical.lean#L158) |
| All layers and both directions. | 5 | [`lift_mutual_visits`](../TDA/CI/Visits.lean#L128) · [`Rect.exact_neighbors`](../TDA/CI/Count.lean#L59) |
| Example 2. Three genuine partners, twelve spurious ones. | 5 | [`EndpointExample.endpoint_example`](../TDA/CI/EndpointExample.lean#L176) |
| Indecomposable summands. A retraction has a complement. Idempotents detect direct sums. | 6 | [`split_iff_binarySum`](../TDA/General/DirectSum.lean#L123) · [`Split.pfd`](../TDA/General/DirectSum.lean#L133) · [`indecomp_iff_unsplit`](../TDA/General/DirectSum.lean#L152) · [`barcode_iff_unsplit`](../TDA/General/DirectSum.lean#L198) · [`ranks_eq_unsplit`](../TDA/General/DirectSum.lean#L205) |
| Definitions 4–5. Shifts, arbitrary summands, matching and common subquotients. | 6 | [Diagram definitions](../TDA/General/Base.lean) · [Erosion conditions](../TDA/General/Neighborhood.lean) · [Refinements](../TDA/General/Refinement.lean) |
| Proposition 2. Inverse matrices, rank, matching and refinement. | 6–7 | [`Paper.proposition_2`](../TDA/Paper.lean#L61) · [`barcode_recovery`](../TDA/General/Barcode.lean#L24) · [`common_iff_family`](../TDA/General/Refinement.lean#L54) |
| Equations (8) and (9). Planar generators and directed reachability. | 7–8 | [`planar_realization`](../TDA/Persistence/Geometry.lean#L276) · [`Planar.eligible_iff`](../TDA/Threshold.lean#L70) |
| Corollary 1. Extended nonnegative real distances, with the same witness throughout the cutoff. | 7–8 | [`Paper.corollary_1`](../TDA/Paper.lean#L39) · [`joint_witness`](../TDA/Threshold.lean#L113) |
| Negations of Conjectures 6.10 and 6.1. | 5, 8 | [`bjerkevik_6_10_false`](../TDA/CI/Rows.lean#L54) · [`conjecture_6_1_false`](../TDA/General/Main.lean#L109) · [`no_distance_bound`](../TDA/General/Main.lean#L117) |

Names in the table are abbreviated. The root namespace is `TDA`. For the precise statements, inspect the [client examples](../checks/Claims.lean) or their [elaborated output](../verification/claims.log).

## How the formal and written proofs correspond

- In §2.1 the written induction works directly over the integers. The Lean development proves the block identity over every field, deduces the integer statement by injectivity into the rationals, and checks reduction from the integers into any field.
- In §3 one verified product suffices for square inverses. The library exports both products. The upper inclusion for the neighborhood applies to unrestricted walks, including changes in height and zero-length projections of diagonal entries of $D$.
- In §4 the main Lean proof uses any permissible different copy. The [canonical choice](../TDA/CI/Canonical.lean) separately checks the literal successor copy and midpoint substitution used in the manuscript, including the characteristic-two case.
- In §5 the interleaving criterion holds for arbitrary nonempty finite families of the displayed size. The diagonal endomorphism argument uses incomparability *within each original family*. Refined supports may coincide. The written proof follows cycles of the two determinant permutations. The Lean proof tracks the same inclusions on the finite sets of active labels at each grade.
- The construction needs only diagrams on the ordered real plane. Fibers and the field use the same Lean universe in the general interface, and barcode label types live in the lowest type universe. They are not assumed finite. The result about the displayed decompositions is proved for the examples. The background uniqueness theorem for arbitrary pointwise finite-dimensional modules is cited separately.

## Rebuild the manuscript

The LaTeX file is self-contained. With Python 3.10 or later and [Tectonic](https://tectonic-typesetting.github.io/) on the path, run this command at the repository root.

```sh
python scripts/build_paper.py
```

The new PDF is written under `tmp/paper/`. The checked-in PDF remains unchanged. The original verification used Tectonic 0.17.0. Reproducing its exact bytes can depend on the TeX bundle and fonts. With pypdf, Pillow and Poppler's pdftoppm installed, run `python checks/pdf_check.py` after compiling to inspect the output.
