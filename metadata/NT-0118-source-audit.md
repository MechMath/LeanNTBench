# NT-0118: completed maximal unramified extension and continuity

Source: Brinon–Conrad, CMI notes, Theorem 2.4.6, printed/PDF pp. 20–21.
Local source: `brinon-conrad.pdf`.
SHA256: `f27d508bc64b3c9e2e9de5041429b2cb6a909b2cd72ff8096c20493f27b5a187`.

The original PR565 at 6e53998 allowed an arbitrary scalar field `Khat_un` and
only defined `G_un` as its pointwise stabilizer. This does not specify the
completed maximal unramified extension. It also omitted continuity of the
representation, explicitly used on source p.21 for inertial descent.

`Common/PAdicHodge/UnramifiedCompletion.lean` now defines the actual valuation
integers of `PadicAlgCl p`, inertia via the kernel on their residue field,
the inertia fixed field, its canonical image in `C_p`, and the closure of
that image as an intermediate field. Completeness follows from closedness
in `C_p`. These are statement objects and their well-definedness only;
no fixed-field comparison in `C_p`, descent, or Hodge–Tate theorem is assumed.

The repaired target pins the image of `Khat_un` to that closed intermediate
field and pins `G_un` to actual inertia. It uses a finite-dimensional normed
`C_p`-space and a continuous joint semilinear action. All four original
comparison/Hodge–Tate conclusions remain unchanged. The finite extension
part and cyclotomic/eigenspace pinning remain as before.

Independent mathematical review found no conclusion encoded as a hypothesis.
The foundation builds under Lean 4.29.1; all four object/predicate axiom audits
use only `propext`, `Classical.choice`, `Quot.sound`. The statement compiles
with its single intended proof hole. The theorem is not proved or accepted
into main Bench by this repair.
