# Kernel axiom audit

Lean reported dependencies for 74 distinct declarations in 74 mapped rows of CLAIM_MAP.tsv. Of these, 0 rows lack a declaration.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `D4GaussianOptimality.summable_D4Nonzero_exp` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `FourierGaps.Config.Displaced.halfDensity` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `FourierGaps.checkerboard_energy` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `FourierGaps.gap_reduction` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `FourierGaps.varying_classification` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.AffineRows.layers` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.ArcBox.character` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.ArcBox.intersection` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.AxialLength.high` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.AxialLength.low` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.Box.inequality_three` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.BoxGap₂.aperture_537` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.BoxGap₂.aperture_635` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.BoxGap₂.arcBox` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.BoxGap₃.character` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.DiskGap.grid_endpoint` | 67 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.DoubledRows.repeated_transverse` | 75 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.DoubledRows.unique_partner` | 74 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.FiberRows.length_bounds` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.Mixed.common_atom` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.Mixed.detects_normal` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.Mixed.fiber_rows` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.Mixed.lines` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.Mixed.short_basis` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.Mixed.site_phase` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.Rank.Gap.character_of_min` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.Reduced.cover_cases` | 61 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.Reduced.phase` | 60 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.RowArray.TransverseGap.weighted` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.RowArray.Valid.transverse` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.RowArray.limiting_rows` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.Rows.affine` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.SixExample.primitive` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.SixExample.projection` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.SliceArcs.finite_zero` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.SliceArcs.triple_zero` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.TwoHarmonics.two_harmonic_exclusion` | 57 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.atom_box_gap` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.axial_length` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.bravais_classification` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.checkerboard_lines_six` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.checkerboard_witness` | 72 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.comb_boxGap` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.coset_parameters` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.deep_aligned` | 64 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.deep_order_two` | 63 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.deep_unique` | 62 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.dualPoint_covol` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.endpoint_comb` | 65 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.enlarged_step` | 71 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.exists_pair_rounding` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.first_range` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.first_shell_unique` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.fixed_limit` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.full_lines_rigid` | 66 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.isLeast_plane_covering_radius` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.lines_limit` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.mixed_closure` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.period_test` | 69 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.plane_closure` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.plane_disk_gap` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.plane_disk_gap_sharp` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.repeated_fixedRows_witness` | 73 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.rows_of_alternating_twins` | 68 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.rows_of_period` | 70 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.small_cover` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.small_line_combs` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.small_lines_rigid` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.theorem_one` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.theorem_three` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.theorem_two` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.triangularHole_sub_neg_order` | 59 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.triangular_hole_iff` | 58 | `Classical.choice`, `Quot.sound`, `propext` |
| `Projected.variable_limit` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
