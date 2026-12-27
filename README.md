# No uniform weakening for constrained invertibility

Jiaxuan Ren · Lean 4 and mathlib

[Revised manuscript (8 pages)](manuscript/Ren_Lean_revision.pdf) · [LaTeX](manuscript/Ren_Lean_revision.tex) · [Proof index](manuscript/README.md) · [Verification report](verification/README.md) · [Software archive](https://doi.org/10.5281/zenodo.25675404)

This repository formalizes the counterexamples to Conjectures 6.10 and 6.1 of [Håvard Bjerkevik](https://doi.org/10.1007/s10208-025-09695-w). It accompanies [Jiaxuan Ren, *No uniform weakening for constrained invertibility*, Zenodo v006](https://doi.org/10.5281/zenodo.24545866).

For every field and every positive odd integer $c$, there is a solvable constrained invertibility problem whose $c$-weakening has no simple solution. The obstruction is a set of left vertices with too few possible partners. The two directed walks to and from a partner must use the same left vertex. In the order-19 example, that requirement leaves three partners for four vertices. Allowing different endpoints would count fifteen.

For every real $K \ge 1$, the construction gives two pointwise finite-dimensional persistence modules on the ordered real plane. Each is a finite sum of upset indicators. Their distances satisfy

$$
d_I(M,N)=1,\qquad K < d_B(M,N)= f_R(M,N)<\infty.
$$

The largest fiber dimension of an indecomposable summand of either module is one. The proof also rules out a common refinement at a prescribed scale, so it does not assume an infimum is attained.

## Check the proofs

Install [elan](https://lean-lang.org/install/), Git and Python 3.10 or later. Run the commands below in a terminal. Lake uses the pinned [toolchain](lean-toolchain) and [dependency manifest](lake-manifest.json). On the first run, allow network access and space for the mathlib cache.

```sh
git clone https://github.com/Jiaxuanren030125/no-uniform-weakening-lean.git
cd no-uniform-weakening-lean
lake exe cache get
lake build
lake env lean checks/Claims.lean
```

For the full check, including a build, finite examples, lint, an axiom audit and two kernel replays, run

```sh
python scripts/verify.py --kernel both --jobs 1
```

Use `python3` if that is the name of the Python interpreter on your system. The verification script needs only the Python standard library. It saves new logs in `logs/recheck/`. The [archived JSON report](verification/report.json) lists the commands, versions, counts and SHA-256 digests of the inputs. To verify the two original files against Zenodo, run `python scripts/source_check.py --online`.

## Where to start in Lean

Use `import TDA`. [The four numbered statements](TDA/Paper.lean) follow the notation of the revised manuscript. The [proof index](manuscript/README.md) gives page numbers and source lines for the definitions, lemmas and examples.

| Question | Declaration |
| --- | --- |
| How many partners are possible at radius $c$? | [`TDA.Paper.theorem_1`](TDA/Paper.lean#L19) |
| Why does the root contribution cancel? | [`TDA.Dyadic.integerCH_column30`](TDA/CI/Integer.lean#L158) |
| Does the proof work in characteristic two? | [`TDA.Dyadic.Canonical.char_two_entries`](TDA/CI/Canonical.lean#L158) |
| Which definition of a simple solution is used? | [`TDA.bjerkevik_6_10_false`](TDA/CI/Rows.lean#L54) |
| Can a different decomposition change the answer? | [`TDA.General.barcode_recovery`](TDA/General/Barcode.lean#L24) |
| How do the same matrices give the two counterexamples? | [`TDA.joint_witness`](TDA/Threshold.lean#L113) |
| Where are the scale and distance claims refuted? | [`TDA.General.conjecture_6_1_false`](TDA/General/Main.lean#L109) and [`TDA.General.no_distance_bound`](TDA/General/Main.lean#L117) |

## Citation and license

For the mathematical results, cite Jiaxuan Ren, *No uniform weakening for constrained invertibility*, Zenodo, version v006 (2026), [doi:10.5281/zenodo.24545866](https://doi.org/10.5281/zenodo.24545866).

For the formalization, cite Jiaxuan Ren, *No uniform weakening for constrained invertibility — Lean 4 formalization*, version 0.1.0, [doi:10.5281/zenodo.25675404](https://doi.org/10.5281/zenodo.25675404). See [CITATION.cff](CITATION.cff) for machine-readable citation metadata. For work based on another commit, include the Git revision used.

The Lean sources, checks and build scripts are distributed under the [Apache License 2.0](LICENSE). The preprint is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The manuscript in this repository is a revised exposition of that preprint. The software license applies only to the code. The manuscript acknowledges AI assistance in the formalization and writing.
