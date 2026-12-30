<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

**Partial formalization of version 1 of the paper.** This folder assembles six independently verified Lean 4 subprojects (`part1_fourier_gap/` through `part6_annular_spacing/`) covering Parts I–VI of the paper (40 compared declarations in total: 31 unconditional and 9 conditional on explicit typed hypotheses), with no custom axioms and no external computer checks. The overall formalization is **partial** for two reasons: (1) cross-part dependencies among Parts I–VI and cited outside results (Viazovska 2017; de Laat, Leijenhorst, and de Muinck Keizer 2024; Goel 2026) are passed as explicit typed hypotheses inside each subproject rather than linked into a single combined Lean package, and (2) two subprojects assume unformalized steps of this paper's own proof inside explicit hypotheses—specifically, three packaged analytic steps in `AGInputFor` (`unit_gap_pair_limit`, `unit_gap_compactness`, and the compactness/discrepancy-to-Fourier transfer clause of `discrepancy_tools`) under Part IV Theorem 1, and the extension of periodic Parseval from unit-ball tests to arbitrary compactly supported Schwartz tests (`periodic_parseval`) under Part VI Theorems 2–3. The unrestricted high-density Gaussian comparison and unrestricted unit-gap classification remain open mathematically.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked every subproject's proofs (v4.37.1). | Passed (all 6 subprojects) |
| nanoda | An independent proof checker verified the exported proofs of every subproject. | Passed (all 6 subprojects) |
| Comparator | The proved theorems in each subproject match its independent `RegistryChallenge.lean` statements (40 declarations total). | Passed (all 6 subprojects) |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_d4_high_density_fourier_gaps/
<!-- LIVE-LINKS-END -->

# The Torquato–Stillinger (2008) 4D Gaussian Crystallization Conjecture Holds at High Density for Structured Non-Lattice Classes

Theorem numbers as in version 1 of the paper.

Copyright (C) Dave Goel 2026--now. All rights reserved. (See the [repository LICENSE](../LICENSE) and [NOTICE](../NOTICE); the adaptation in `part3_vector_colorings/Annular/BochnerBase.lean` retains its Apache-2.0 license.)

The paper's link and release details are on the [front page of this repository](../README.md).

## Overview of the Six Subprojects

Version 1 of the paper is organized into six self-contained parts, each with local theorem and equation numbering. Each part corresponds to one standalone, independently verified Lean 4 subproject below (40 compared declarations in total: 31 unconditional, 9 conditional, no custom axioms, no computer checks):

| Paper part | Subdirectory | Compared declarations | Unconditional / Conditional | External & cross-part hypotheses and open steps |
| --- | --- | --- | --- | --- |
| **Part I:** Fourier-Gap Reduction, Varying Bravais Layers, and Three Periods | [`part1_fourier_gap/`](part1_fourier_gap/README.md) | 7 (`high_density`, `high_density_layers`, `high_density_periods`, `gap_reduction`, `signed_estimate`, `varying_classification`, `period_classification`) | 7 / 0 | None (proved directly from Mathlib; covers Part I Theorems 1–2, Lemma (4), Propositions 3–4). |
| **Part II:** One-Ball Global Rigidity, Sharp Stability, and Exponential Recurrence | [`part2_one_ball_rigidity/`](part2_one_ball_rigidity/README.md) | 2 (`all_results`, `lattice_witness`) | 1 / 1 | `lattice_witness` is unconditional. `all_results` (Part II Theorems 1–3, Corollary 4, Theorem 5) assumes two cited external inputs: 4D kissing uniqueness (de Laat, Leijenhorst, and de Muinck Keizer 2024, Theorem 5.3) and low-density Gaussian comparison (Goel 2026). |
| **Part III:** Vector Colorings, Eight-Dimensional Packing Lift, and Limiting Pair Measures | [`part3_vector_colorings/`](part3_vector_colorings/README.md) | 15 (`unit_gap`, `comparison`, `estimates`, `limiting_criterion`, `finite_cost`, `separation`, `four_colors`, `fractional_colors`, `probability`, `weights`, `normalization_at_one`, `lift_bound`, `lift_limit_bound`, `periodic_cost`, `reference_example`) | 11 / 4 | 11 statements are unconditional. The 4 main statements (`unit_gap`, `comparison`, `estimates`, `limiting_criterion`) assume explicit typed hypotheses for Viazovska's 8D magic function (2017) and the Part I and Part II results. |
| **Part IV:** Finite Semidefinite Matrix Tests and Sharp Multiplier Costs | [`part4_finite_sdp/`](part4_finite_sdp/README.md) | 10 (`theorem1`, `section2_proposition`, `section2_quantitative_variant`, `theorem2`, `section4_proposition`, `section5_proposition`, `theorem3`, `section1_accepted_example`, `section1_clique_obstruction`, `witness_basic_objects`) | 9 / 1 | 9 statements (Part IV Sections 2–6 including Theorems 2–3, plus Section 1 example, clique obstruction, and basic witnesses) are unconditional. Part IV Theorem 1 (`theorem1`) assumes explicit cross-part hypotheses from Parts I, II, III (including Viazovska), and VI, **plus three unformalized analytic steps from Part IV Section 1** packaged in `AGInputFor` (`unit_gap_pair_limit`, `unit_gap_compactness`, and the compactness/discrepancy-to-Fourier transfer clause of `discrepancy_tools`). |
| **Part V:** Parallel Lines and Planes | [`part5_parallel_lines_planes/`](part5_parallel_lines_planes/README.md) | 3 (`theorem_one`, `theorem_two`, `theorem_three`) | 3 / 0 | None (proved directly from Mathlib; covers Part V Theorems 1–3). |
| **Part VI:** Annular Fourier Spacing | [`part6_annular_spacing/`](part6_annular_spacing/README.md) | 3 (`theorem1_exact_gap_rigidity`, `theorem2_relaxed_annulus_optimality`, `theorem3_quantitative_periodic_defect`) | 0 / 3 | All 3 statements assume explicit cross-part hypotheses for Part V line-projection rigidity (`part6_annular_spacing/AnnularFourierD4/Defs.lean`); Theorems 2–3 also assume the Part I signed-energy/collar/Parseval package, whose `periodic_parseval` field assumes periodic Parseval for all compactly supported Schwartz tests (an unformalized extension of Part I's unit-ball statement used in Part VI §7). |

## Open Steps and Scope Disclosures

1. **Cross-part wiring:** Each of the six subprojects builds and checks independently on Lean `v4.37.1`. Cross-part theorems (Parts I and II used in Part III; Parts I, II, III, and VI used in Part IV; Parts I and V used in Part VI) are verified in their own subprojects and passed as explicit typed `Prop` hypotheses in the consuming subprojects, rather than wired together by a single umbrella Lean import.
2. **Cited external theorems:** Viazovska's 8D sphere-packing magic function (2017), 4D kissing-number uniqueness (de Laat, Leijenhorst, and de Muinck Keizer 2024, Theorem 5.3), and the low-density 4D Gaussian crystallization theorem (Goel 2026) are passed as explicit typed hypotheses where used and are not proved inside these files.
3. **Unformalized paper steps in Parts IV and VI:**
   - In `part4_finite_sdp/CheckerboardWeights/Defs.lean`, `AGInputFor` packages three analytic steps used in Part IV Theorem 1 (`unit_gap_pair_limit`, `unit_gap_compactness`, and the compactness/discrepancy-to-Fourier transfer clause of `discrepancy_tools`) that remain unformalized in Lean.
   - In `part6_annular_spacing/AnnularFourierD4/Defs.lean`, `periodic_parseval` assumes Parseval's identity on the period torus for all compactly supported Schwartz tests (extending the unit-ball statement of Part I to the annular tests of Part VI §7); this extension is not proved in Lean.
4. **Inner subproject guides:** Each subdirectory preserves its verified `README.md`, `WHAT_TO_READ.md`, `CLAIM_MAP.tsv`, `AUDIT.md`, `comparator.json`, `PrintAxioms.lean`, `RegistryChallenge.lean`, and `RegistrySolution.lean`. Any version number printed inside a subdirectory's inner `README.md` refers to the standalone draft version of that individual part prior to merging into version 1 of the combined paper; theorem and section numbering inside each part is local and unchanged in version 1.

## How to Verify Each Subproject

Install Lean with [elan](https://github.com/leanprover/elan), Python 3, and Bash. Every subproject pins Lean `v4.37.1` and Mathlib via its own `lean-toolchain` and `lake-manifest.json`. From inside any subdirectory `partK_.../`:

```sh
bash scripts/check.sh
lake env lean PrintAxioms.lean
lake --no-cache comparator
```

Each subproject's `RegistryChallenge.lean` contains intentional proof placeholders (`sorry`) for the comparison targets only; the library and `RegistrySolution.lean` contain none and declare no custom axioms.
