# NT-0137 source correction: Galois descent hypotheses

## Primary source

Olivier Brinon and Brian Conrad, *CMI Summer School Notes on p-adic Hodge
Theory*, preliminary version, pp. 28–32, especially Lemma 3.1.7 and Theorem
3.1.8.  A copy of the authors' current PDF is cached for this task as
`brinon-conrad-notes.pdf` in this directory.

The source fixes a field `E` of characteristic `p`, a separable closure `E_s`,
and the actual absolute Galois group `G_E = Gal(E_s/E)`.  Its category
`Rep_{F_p}(G_E)` consists of finite dimensional `F_p` vector spaces with
continuous `G_E` action.  Since the vector space has the discrete topology,
continuity is equivalently expressed by saying that every vector has an open
stabilizer.

The proof of Lemma 3.1.7 applies classical Galois descent to the continuous
semilinear action on `E_s ⊗_{F_p} V_0`.  This gives the scalar extension
isomorphism

```
E_s ⊗_E (E_s ⊗_{F_p} V_0)^{G_E} ≃ E_s ⊗_{F_p} V_0.
```

Theorem 3.1.8 then uses this isomorphism, together with the Frobenius fixed
field calculation and the numerical Lang argument, to obtain both natural
quasi-inverse isomorphisms.  Thus the group being the full absolute Galois
group and continuity of `V_0` are source hypotheses used essentially in the
descent step.

## Defect in PR 584 head `7257f2a`

The reviewed statement replaces `G_E` by an arbitrary group `G` acting on
`E_s`, and it quantifies over every finite dimensional `F_p` representation of
that group without a continuity hypothesis.  The hypotheses only say that
the fixed scalars are `E`; they neither identify `G` with the full Galois group
nor give descent for arbitrary representations.

This makes the symmetric clause false.  For example, in odd characteristic
one may let a nontrivial group act trivially on a separably closed scalar field
and by a nontrivial character on a one dimensional `F_p` representation.  Its
diagonal tensor invariants vanish, so the universally quantified clause can
be instantiated with `DV0 = 0`; its conclusion would then give a linear
equivalence from zero to a one dimensional space.

## Corrected scratch signature

`NT0137-source-correct.lean` makes the following changes.

1. It requires `[IsSepClosure E Es]`.
2. It defines `G_E` as `Gal(Es/E)`, whose mathlib topology is the Krull
   topology.
3. It equips `V₀` with the discrete topology and requires
   `[ContinuousSMul G_E V₀]` in the symmetric representation clause.  Mathlib's
   `continuousSMul_iff_stabilizer_isOpen` says this is equivalent to every
   vector stabilizer being open.
4. It removes `hGfix` and `hGφ`.  For the concrete action, the first is the
   fixed field theorem for a separable closure and the second follows because
   field automorphisms commute with `p`th powers.
5. It retains the existing numerical fixed-vector/Lang clause and all pinned
   tensor and Frobenius data.

The correction does not assume the scalar extension descent isomorphism or
either quasi-inverse conclusion.  Those remain conclusions to be proved from
the concrete Galois and continuity hypotheses.

## Verification

From the project root:

```
lake env lean .workspace/tmp/NT0137-source-correct.lean
```

This succeeds with only the expected warning that the corrected benchmark
target still contains `sorry`.  The compiler output is saved in
`NT0137-source-correct.log`.

`NT0137-galois-inputs.lean` separately compiles the two consequences that the
old statement carried as assumptions: fixed scalars descend through
`algebraMap E Es`, by
`InfiniteGalois.mem_range_algebraMap_iff_fixed`, and every Galois automorphism
commutes with Frobenius, by `map_pow`.

## Proof implementation audit (2026-10-13, corrected target)

A search of the pinned Mathlib checkout found no theorem implementing either
of the two central inputs needed to discharge the corrected target:

* no Lang--Steinberg or nonabelian Hilbert 90 theorem for `GL_n` under
  Frobenius;
* no linear semilinear Galois descent theorem identifying scalar extension of
  fixed vectors.

`Mathlib.Algebra.Category.ModuleCat.Descent` currently proves only that
faithfully flat scalar extension is comonadic and explicitly leaves effective
descent as a TODO. The Galois files prove fixed-field results for scalars and
the finite normal basis theorem, but no descent theorem for semilinear modules.
Consequently the existing scalar Artin--Schreier and `GL_1` Lang lemmas do not
close any of the arbitrary-rank conclusions in `thm_3_1_8`.

The corrected theorem requires both developments in full generality. The first
is already needed for its leading rank equality for arbitrary finite etale
Frobenius modules; the second is needed for the symmetric `V_E(D_E(V_0))`
clause. Tensor and dual rank clauses then require reapplying the first
development. No standalone solution has been produced, and the corrected file
therefore remains scratch rather than being copied into `solutions/`.


Primary source: https://math.stanford.edu/~conrad/papers/notes.pdf (printed pp.28–32; source checked 2026-10-13). Root independently compiled corrected statement. PR584 updated to concrete separable closure/full absolute Galois group and continuous discrete representations; target remains unproved. No descent conclusion introduced as an assumption.

Published statement commit: `077f4acca79bea84c3f2d87b65462595c50695cd`.

## Supplied tensor action and universe repair (2026-10-13)

Lean can resolve unqualified tensor `g • x` through `TensorProduct.leftHasSMul`, while `MulAction.fixedPoints` uses the separately supplied `DistribMulAction`. The earlier elementary-tensor pinning therefore did not constrain the action used in the fixed-point conclusions. Each tensor action is now named and its pinning, equivariance, and invariant restriction explicitly use that supplied instance. This repairs the actual diagonal actions without adding a descent or invariant dimension conclusion as a hypothesis.

The existential witness `DV` uses the same universe parameter as `M₀`. The universe remains arbitrary; tying them permits the natural witness `DV = M₀` and removes an unintended independent universe requirement. Other representation universes remain general.

A complete standalone reference proof is now in `solutions/BrinonConrad_Thm_3_1_8.lean`: it proves the invariant rank, both Frobenius/Galois compatible quasi-inverse clauses, and the stated tensor/dual rank clauses. All proof-only construction and descent lemmas are inline with only Mathlib imported. Independent root compilation and target axiom audit are required before assigning `proved`. The earlier implementation audit above records the previously missing library inputs, now constructed in this solution. The benchmark still explicitly carries tensor and dual numerical rank consequences rather than the full functorial isomorphisms.
