# NT-0370 source audit


## 2026-10-13: intrinsic infinity character and nonzero modulus

Neukirch printed p.484 Exercise4 identifies characters of the small ray class group with Grössencharaktere modulo m whose infinity character is 1. The scanned primary source is retained at `.workspace/tmp/nt0370-pages2/p492.png`. The formal model now uses the actual infinite adele unit group and a continuous infinity character, retaining the explicit p/q presentation tied to that character by a defining equality.

The previous all-complex-embeddings exponent tuple was redundant on conjugate pairs: opposite real exponent values cancel there, so zero character did not imply the raw tuple was zero. No faithfulness implication is now assumed. The endpoint is the textbook intrinsic infinity character being identically 1. Modulus m is required nonzero; zero modulus admits the nontrivial absolute-value character counterexample over Q and prevents ray-ratio density. This is an explicit editorial correction rather than an unstated assumption.

A complete proof establishes ray-ratio density and both directions of the original small-ray characterization. Root compilation of the full candidate and target axiom check exited0 with only propext, Classical.choice, Quot.sound. No desired detection or density result occurs as an input field. All proof-only support is inline the standalone solution.
