# Kernel axiom audit

Lean reported dependencies for 50 distinct declarations in 55 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `BallRigidity.Fixed.rigid_of_flux` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.Frame.control` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.Frame.flux` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.Frame.positive` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.MatchedWindow.exists_match` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.MatchedWindow.segment_bound` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.Sample.recovery_exists` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.aligned_of_improvement` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.all_results` | 2, 3, 4, 5, 6, 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.coercive_cone` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.comb_complete` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.edge_recovery` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.exact_separated` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.exceptional_energy` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.exponential_of_rigidity` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.finite_detection` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.fixed_rigidity` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.forward_matching` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.frontier_support` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.gap_density` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.gap_limit` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.gap_window_bound` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.half_space` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.improves_standard` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.inward_moment` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.kissing_from_unit` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.lattice_witness` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.near_of_one_ball` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.observed_decay` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.one_ball_of_half` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.one_regular_ball` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.recurring_balls` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.recurring_of_one_ball` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.reference_rows` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.reference_windows` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.screen_exists` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.separation_of_global` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.sharp_lattice` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.sharp_local` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.sharp_ratio` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.shell_bound` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.slab_support` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.sparse_recurrence` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.squared_control` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.steep_rescale` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.support_recurrence` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.time_exists` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.uniform_tails` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `BallRigidity.window_match` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `FourierGaps.gap_reduction` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
