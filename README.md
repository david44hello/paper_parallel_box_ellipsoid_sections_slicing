# No Symmetric Convex Body with Parallel Box or Ellipsoid Sections Centered on a Line Beats the Cube's Isotropic Constant

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/WGMJR.PRZQR  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25707035  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25675607

## Abstract

The sharp slicing conjecture states that no origin-symmetric convex body has a larger isotropic constant than the cube, that is, L_K ≤ 1/√12. We prove this bound for every origin-symmetric convex body K of dimension at least two whose sections perpendicular to one fixed axis are parallelepipeds with centers on one line. Equality holds exactly when K is a parallelepiped. If the sections are ellipsoids with centers on one line, then L_K is at most the isotropic constant of the cylinder of the same dimension over a Euclidean ball, even when the principal axes vary. Both bounds have entropy forms, which allow an even log-concave weight along the axis that is positive over the interior of the body. For sections that are parallelepipeds the entropy gap also controls the shape: the total variation distance to the set of uniform laws on centered parallelepipeds is at most an absolute constant times the gap, in every dimension. This remains true when the centers leave the line, as long as in common edge coordinates their second derivatives, as measures, are in absolute value at most a small absolute fraction of those of the half-widths. The proof compares a matrix of conditional second moments with its averages over the tails of the axis. For the uniform law and arbitrary motions of the centers that keep the body convex and symmetric, we prove the sharp bound when the half-widths of the parallelepipeds are constant up to a common distance from the middle and affine beyond it. A separate formula for Minkowski sums along a common line proves it for sums of symmetric planar convex bodies joined along a tree, again with equality exactly for parallelepipeds. The proof is computer-assisted: the signs of finitely many integer coefficients of explicit polynomials are checked by exact multiplication, as specified in full. The conjecture and its entropy form remain open in general.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_parallel_box_ellipsoid_sections_slicing/tree/main/lean

All 10 compared statements covering all 7 main theorems are proved unconditionally in Lean 4 from Lean's three standard axioms alone, verified with `lake comparator` and `nanoda 0.4.32` (see [`lean/README.md`](lean/README.md) for the exact scope and build instructions).

## Contents

- `paper/parallel_box_ellipsoid_sections_slicing_v2.pdf`: the paper (v2, 22 pages).
- `paper/parallel_box_ellipsoid_sections_slicing_v2.tex`: its LaTeX source.
- `lean/`: Lean 4 formalization of the paper's theorems ([proof overview](lean/README.md)).
- `NOTICE`: third-party sources and license notices for adapted Lean modules.
- `LICENSE`: repository license terms (All rights reserved for the paper and new proof files; third-party files retain their original licenses).
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`) and new Lean proof files (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. Third-party adapted files retain their original licenses; see [`NOTICE`](NOTICE) and `lean/licenses/`.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1-lean`** — [`timestamps/v1-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_parallel_box_ellipsoid_sections_slicing/blob/main/timestamps/v1-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_parallel_box_ellipsoid_sections_slicing/blob/main/timestamps/v1-lean/SHA256SUMS.txt) (432 files in `lean/`) | RFC 3161 (DigiCert): `2026-12-28 05:54:05 UTC` (verified) | Bitcoin (OpenTimestamps): submitted (calendar confirmation pending)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_parallel_box_ellipsoid_sections_slicing/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_parallel_box_ellipsoid_sections_slicing/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 04:55:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981793** (`2026-12-27 05:11:33 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_parallel_box_ellipsoid_sections_slicing/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_parallel_box_ellipsoid_sections_slicing/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 06:35:41 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981959** (`2026-12-28 07:03:10 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
