# Source fidelity and statement foundations

Compilation, proof completion, source identity, and expert source review are four
separate checks. The new release manifest certifies only source identity. Existing
review status and attribution remain unchanged. The 431 in-review entries have
not been automatically promoted. Mathematical difficulty recalibration is out of
scope by user instruction.

A faithful generalization is acceptable when the actual source objects instantiate
its hypotheses and the target recovers the original result. A named abstract field
is not, by itself, evidence of that instantiation. For each problem, the reviewer
must record the original citation, map every object and hypothesis to the source,
and check quantifiers and all public subtargets. Corrected source statements must
state what was corrected and distinguish the correction from the printed claim.

For conditional interfaces, document:

- Which facts are assumptions, with their original source propositions.
- Why none supplies a target conjunct or its mathematically equivalent hard step.
- A concrete intended model, or an explicit remaining realization obligation.
- Whether the measured task is an abstract consequence or a theorem about the
  actual number-theoretic construction.

An ordinary `#print axioms` audit does not resolve these questions: assumptions
passed as theorem parameters do not appear as global axioms. Report conditional
results separately. `interface: none` is not proof that no abstract assumptions
exist; inspect the statement and its dependencies.

Priority examples for expert review include Rubin Corollary 6.4 (NT-0386), whose setup supplies exactness and a
Leopoldt-to-finite-kernel implication, and Brinon–Conrad Corollary 6.3.4 (NT-0106),
which uses abstract fields, a semilinear action and a period eigenvector despite
`interface: none`. These are review questions, not determinations that the
statements are false or unusable.

For Common, trace the transitive imports for each problem. Classify imported
results as object construction, facts necessary to interpret the source objects,
or proof-only support. Move confirmed proof-only support into the corresponding
solution only after checking all dependents and verifying the exact solution.
No Common lemma has been moved or declared leakage solely because it is a lemma.

Remaining release limitations:

- Source-book expert review and Common-boundary review have not been completed
  by these engineering changes.
- Source-work reporting groups do not establish theorem-family disjointness
  across books. No hidden-test or contamination-free claim is made.
- Docker end-to-end execution and a full Bench build require a suitable environment;
  see the validation limits in README.md in this directory.
