# What the audit checks
Version 1.00. Scope of the main comparisons and the supporting declarations.

Dave Goel

Copyright (C) Dave Goel 2026–now. See [LICENSE](../LICENSE).

The compared results are `Projected.theorem_one`, `Projected.theorem_two` and `Projected.theorem_three`. All three are closed proofs. The quantifiers over configurations, classes, positive bounds and periodic equality are in the definitions in [Foundation](D4GaussianOptimality/Foundation.lean). Supporting results often have premises proved elsewhere in the development. Only the rows marked yes in the final column of [CLAIM_MAP.tsv](CLAIM_MAP.tsv) are comparison targets.

Some shared definitions in [Defs](D4GaussianOptimality/Defs.lean) come from a different local optimality problem. In particular, `DLMK_Kissing24`, `CDM_CubicRigidity` and `BernsteinSchurCert36` are names for propositions, with no assertion of their truth. None is a hypothesis of a comparison here. The numerical bounds in these three comparisons are proved within Lean.

The [audit](AUDIT.md) reports the dependencies found by Lean for the declarations named in the map. A proof may depend on propositional extensionality, classical choice and soundness of quotients. No additional mathematical result or numerical computation is assumed. The axiom list does not certify that a formal statement expresses a particular sentence. The [guide](WHAT_TO_READ.md) explains the choices of coordinates, normalizations and test functions.

Run `scripts/check.sh` from this directory to check the sources and regenerate the results in memory. To print the audit as a Markdown table, run `python3 -B scripts/audit.py --markdown`. To exercise the source scanner and the axiom-report parser on positive and negative controls, use `scripts/check.sh --test`.

The statement file [RegistryChallenge](RegistryChallenge.lean) contains one open proof for each of the three goals. The solution imports none of them. Comparisons against those goals and independent kernel replays are separate from the axiom audit.
