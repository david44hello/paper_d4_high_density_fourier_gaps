# Kernel axiom audit

Lean reported dependencies for 15 distinct declarations in 15 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Annular.Paper.comparison` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Annular.Paper.estimates` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Annular.Paper.finite_cost` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Annular.Paper.four_colors` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Annular.Paper.fractional_colors` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Annular.Paper.lift_bound` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Annular.Paper.lift_limit_bound` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Annular.Paper.limiting_criterion` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Annular.Paper.normalization_at_one` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Annular.Paper.periodic_cost` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Annular.Paper.probability` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Annular.Paper.reference_example` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `Annular.Paper.separation` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Annular.Paper.unit_gap` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Annular.Paper.weights` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
