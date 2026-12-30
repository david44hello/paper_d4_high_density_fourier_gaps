# Reading the audit
Version 1.10. Scope of the proof library and the independent statement file.

The [claim map](CLAIM_MAP.tsv) summarizes each result. PROVED means that the named Lean type is proved, including any hypotheses of that type. PROVED GIVEN highlights intermediate implications whose inputs are supplied in the full proof. For instance, the two chart bounds use the same family of sampled fields. The signed estimate uses those bounds and rigidity. The reduction uses that estimate and the final stability theorem applies the reduction to both limit classes. Seven entries are selected for comparison. Theorem 1 has a combined declaration and separate declarations for its two parts. Theorem 2, Lemma (4), Proposition 3 and Proposition 4 each have one declaration.

The [audit](AUDIT.md) records the axioms of the proof declarations in the map. It does not certify the mathematical interpretation of the definitions. In particular, the gap-limit condition in Theorem 2 is a premise, and helper lemmas with hypotheses can also use just the standard axioms. The final stability theorem applies the reduction after establishing that condition for the two classes.

The seven open theorem bodies in [RegistryChallenge](RegistryChallenge.lean) are intentional. The independent statements define the comparison targets. [RegistrySolution](RegistrySolution.lean) imports the proofs from the library. The challenge is excluded from the solution and from the axiom audit.

Run `python3 -B scripts/audit.py --markdown` after building to regenerate the table.
