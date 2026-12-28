<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean checked the proofs of the seven theorems, the corollary, three propositions and three lemmas. | Passed |
| nanoda | A separate kernel checked the exported proofs of the ten comparison declarations. | Passed |
| Comparator | The ten proved declarations match their Lean statements in `RegistryChallenge.lean`. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_parallel_box_ellipsoid_sections_slicing/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# No Symmetric Convex Body with Parallel Box or Ellipsoid Sections Centered on a Line Beats the Cube's Isotropic Constant

Dave Goel

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_parallel_box_ellipsoid_sections_slicing).

## Results

A body is compact and convex with nonempty interior in its coordinate space. Theorem 1.1 concerns an origin-symmetric convex body with sections perpendicular to a fixed axis and centers on one line. In fiber dimension d ≥ 1, the conclusions depend on the shape of the sections.

| Sections | Bound on the isotropic constant | Equality |
| --- | --- | --- |
| Parallelepipeds at almost every interior height | 1/√12 | Precisely for parallelepipeds |
| Ellipsoids at every interior height | The isotropic constant of the cylinder over the d-dimensional unit ball, strictly below 1/√12 for d ≥ 2 | Precisely for linear images of the cylinder |

We write G for twice the differential entropy minus the dimension times log 12 minus the logarithm of the covariance determinant. We use natural logarithms.

* **Profile inequality.** Theorem 2.1 concerns locally absolutely continuous data on a nonempty finite or infinite half-interval. The density is positive, the matrix is positive definite and the weighted integrability and four inequalities of Section 2 hold. The result gives second-moment finiteness, the determinant bound and its equality cases. Lemma 2.2 supplies the scalar estimate. Proposition 3.1 establishes the four inequalities under the radial hypotheses.
* **Independent factors.** For Theorem 4.1 and Theorem 5.1 the positive half of the axis is [0,L), with 0 < L ≤ ∞. The scales are positive, concave, nonincreasing and equal to one at zero. The potential V is convex and nondecreasing with V(0) = 0. The axial weight has finite mass. In Theorem 4.1 a nonempty finite list of independent centered factors in positive dimensions has densities, finite entropy and finite positive definite covariance. The factors are independent of the axis. The gap after scaling dominates the sum of the factor gaps. The equality cases include a single linear taper only for a scalar block.
* **Sections.** Lemma 4.2 gives common edge directions for parallelepiped sections on a dense set of interior base points. Under the respective symmetry, shape and center assumptions of Theorem 1.1, Corollary 4.3 and Proposition 4.4 give the weighted bounds with equality for convex nondecreasing axial potentials on [0,L). Proposition 4.5 gives a separate criterion under the profile, conditional law and two majorant assumptions of Section 4.
* **Moving centers.** In positive fiber dimension with half-widths satisfying the scale assumptions above and the same axial weight, Theorem 5.1 allows odd centers compatible with convexity. Total variation distance to the family of uniform laws on centered parallelepipeds is at most C times the gap obtained by setting all centers to zero. There is an absolute θ > 0 such that if θ times each half-width plus and minus the corresponding center are concave on (0,L), the moving gap is at least half the centered gap. Under that same condition the distance is at most 2C times the moving gap, and the theorem classifies the zero cases. Lemma 5.2 gives the planar stability estimate for origin-symmetric convex bodies.
* **Common bend.** Theorem 6.1 concerns uniform origin-symmetric convex bodies with positive-dimensional box sections. The normalized half-widths are constant from zero to a common nonnegative distance and affine over the remaining unit interval, with rates of decrease in [0,1]. For every compatible odd center motion the gap is nonnegative, with equality precisely for parallelepipeds.
* **Sums.** For a nonempty finite family of origin-symmetric convex bodies in spaces sharing a line with independent quotients, Theorem 7.1 compares the gap of their sum to the sum of the enlarged gaps and transfers rigidity. Theorem 7.2 gives the dimension, sharp bound and rigidity for origin-symmetric planar convex bodies joined along a finite tree by identifying nonzero vectors.

The general symmetric slicing and entropy conjectures remain open. The comparison concerns the stated classes of bodies and profiles. The [claim map](CLAIM_MAP.tsv) distinguishes the ten comparison declarations from additional results in the library. The comparison includes both parts of Theorem 1.1, Theorems 2.1, 4.1, 5.1, 6.1, 7.1 and 7.2, Corollary 4.3 and Proposition 4.4. The [guide](WHAT_TO_READ.md) describes the hypotheses, coordinates and proof methods.

## Assumptions and sources

There are no cited axiom declarations or unchecked numerical inputs. The planar slide, the local theorem used to prove planar stability and the Brunn–Minkowski results used in the volume application all have proofs in this source tree.

The [notices](../NOTICE) credit the authors of the included contributions from the log-rank, EllipticRegularityLean, formal-papers and TauCeti projects. Their license texts are in [licenses/](../licenses/).

## How to verify

Install [Elan](https://github.com/leanprover/elan), Git and Python 3. Use the pinned Lean and Mathlib versions in this directory. In a fresh checkout, from `lean/`, run

```sh
lake exe cache get
./scripts/check.sh
```

The script builds the solution, checks the ten axiom reports and runs Lake Comparator. A successful comparison ends with `Your solution is okay!` and exit status zero. The ten open bodies in [RegistryChallenge.lean](RegistryChallenge.lean) are the statements used for comparison. The proof library and [RegistrySolution.lean](RegistrySolution.lean) do not import them.

Copyright (C) Dave Goel 2026–now. The original Lean work and documentation are licensed under CC-BY-NC-SA-4.0. See [LICENSE](../LICENSE).
