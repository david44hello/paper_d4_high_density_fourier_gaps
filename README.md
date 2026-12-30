# The Torquato–Stillinger (2008) 4D Gaussian Crystallization Conjecture Holds at High Density for Structured Non-Lattice Classes

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/XKXKH.DPWPQ  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25771324  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25771323

## Abstract

Torquato and Stillinger (2008) conjectured that the four-dimensional checkerboard root lattice D₄ minimizes the Gaussian core energy at every density, a prediction supported numerically by Cohn, Kumar, and Schürmann (2009) and recently established among full-rank lattices at all densities by Luo and Wei (2026) and among arbitrary locally finite configurations at low density in prior work (2026). We develop a unified Fourier-gap framework for the high-density regime (equivalently, small Gaussian rate a > 0 at centered density 1/2). First, we prove a general reduction: high-density Gaussian optimality of D₄ and periodic uniqueness follow for any family of density-1/2 configurations whose translation-bounded local limits satisfying the exact unit Fourier gap μ̂ = (1/2)δ₀ on {|ξ| < 1} are isometric to D₄. We verify this classification and high-density comparison (with small arbitrary site displacements) for stacks of arbitrary parallel three-dimensional Bravais layers of common covolume at most 2U < 4 (with thresholds depending on U) and for configurations with three independent periods of covolume up to 2√6 + σ for an absolute constant σ > 0. Second, we prove one-ball global rigidity: at the exact unit gap, a translation-bounded configuration is globally isometric to D₄ if, in just one sufficiently large ball, the first and twenty-fourth neighbor distances of all sites inside the ball (measured in the full configuration) are sufficiently close to √2, or satisfy a lower separation bound √2 − b for a small absolute b > 0. When the gap radius shrinks to 1 − δ under a uniform local regularity bound, the supremum squared neighbor-distance error obeys the sharp bound (12 + o(1))δ; at high density (T = π²/a), Gaussian optimality holds whenever such regular balls recur within distance exp(κT) (for an absolute κ > 0) or in any periodic configuration with at most exp(κT) sites per period containing one regular ball. Third, using Viazovska's eight-dimensional magic function, we prove exact-gap rigidity (on 1 ≤ |ξ| < √2) and high-density Gaussian optimality (on β < |ξ| < √2 for any fixed 0 < β < 1) for translation-bounded configurations whose annular shift graph admits a four-coloring or, more generally, unit vectors (measurable for uncountable shift sets) with all inner products at least −1/3 and edge inner products equal to −1/3; for countable shifts this reduces to finite positive semidefinite Gram matrices without measurability. We also establish quantitative periodic defect estimates, pass them to limiting pair measures without uniform local count bounds, construct a thirteen-vertex open annular shift set separating the vector hypothesis from fractional four-coloring, prove a positive-tolerance finite semidefinite matrix criterion allowing small site displacements, and determine exact small-radius multiplier costs around the 24 shortest reciprocal vectors of D₄*, uncovering an order-r⁶ arithmetic oscillation around odd reciprocals 1/r. Finally, we prove high-density D₄ crystallization for configurations on parallel lines projecting into a translated three-dimensional Bravais lattice of density up to (1 + √3)/2 + σ (with exact-gap rigidity up to (1 + √3)/2), for parallel planes indexed by a planar Bravais lattice of density up to 1 + σ carrying independent Bravais lattices, short-period patterns, or line grids, and under an annular Fourier spacing threshold √3/2 in {β < |ξ| < 4/3}. The unrestricted high-density Gaussian comparison and unrestricted unit-gap classification remain open.

## Lean 4 verification

**Partial formalization of version 1 of the paper.**

- **Lean 4 source:** https://github.com/david44hello/paper_d4_high_density_fourier_gaps/tree/main/lean
- **Scope:** Assembles six independently verified standalone Lean 4 (`v4.37.1`) subprojects (`part1_fourier_gap/` through `part6_annular_spacing/`) covering Parts I–VI of version 1 of the paper (40 compared declarations in total: 31 unconditional and 9 conditional on explicit typed hypotheses), checked by Lean 4, `nanoda`, and `lake comparator` with no custom axioms and no external computer checks.
- **Why partial:** Cross-part dependencies among Parts I–VI and cited external theorems (Viazovska 2017; de Laat, Leijenhorst, and de Muinck Keizer 2024; Goel 2026) are passed as explicit typed hypotheses inside each subproject rather than wired into one combined package, and two subprojects assume unformalized steps of this paper's own proof inside explicit hypotheses (`AGInputFor` analytic clauses in Part IV Theorem 1; Schwartz extension `periodic_parseval` in Part VI Theorems 2–3). See [`lean/README.md`](lean/README.md) for the complete part-by-part statement map, open-step disclosures, and verification commands.

## Contents

- `paper/d4_high_density_fourier_gaps_v1.pdf`: the paper (v1, 79 pages).
- `paper/d4_high_density_fourier_gaps_v1.tex`: its LaTeX source.
- `lean/`: partial Lean 4 formalization of Parts I–VI (`part1_fourier_gap/` through `part6_annular_spacing/`).
- `LICENSE`, `NOTICE`, `third_party/Apache-2.0.txt`: copyright, licensing, and third-party attribution notices.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`), new Lean work (`lean/`), and documentation: Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).
- The adaptation in `lean/part3_vector_colorings/Annular/BochnerBase.lean` retains its Apache-2.0 license (full text in [`third_party/Apache-2.0.txt`](third_party/Apache-2.0.txt)).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_d4_high_density_fourier_gaps/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_d4_high_density_fourier_gaps/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 00:48:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982231** (`2026-12-30 00:58:51 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_d4_high_density_fourier_gaps/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_d4_high_density_fourier_gaps/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (1,751 files: `lean/`) | RFC 3161 (DigiCert): `2026-12-30 01:56:17 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-30 01:56 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
