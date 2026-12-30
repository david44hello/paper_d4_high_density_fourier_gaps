# Kernel axiom audit

Lean reported dependencies for 10 distinct declarations in 10 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `CheckerboardWeights.Paper.section1_accepted_example` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `CheckerboardWeights.Paper.section1_clique_obstruction` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `CheckerboardWeights.Paper.section2_proposition` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `CheckerboardWeights.Paper.section2_quantitative_variant` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `CheckerboardWeights.Paper.section4_proposition` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `CheckerboardWeights.Paper.section5_proposition` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `CheckerboardWeights.Paper.theorem1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `CheckerboardWeights.Paper.theorem2` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `CheckerboardWeights.Paper.theorem3` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `CheckerboardWeights.Paper.witness_basic_objects` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
