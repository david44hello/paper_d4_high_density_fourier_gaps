# Kernel axiom audit

Lean reported dependencies for 3 distinct declarations in 3 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `AnnularFourierD4.theorem1_exact_gap_rigidity` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `AnnularFourierD4.theorem2_relaxed_annulus_optimality` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `AnnularFourierD4.theorem3_quantitative_periodic_defect` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
