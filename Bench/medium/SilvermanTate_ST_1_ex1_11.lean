/- @problem
id:          NT-0409
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, ST.1.ex1.11
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_ST_1_ex1_11.lean
status:      in-review
targets:     statement_a, statement_b, statement_b', statement_c, statement_d, statement_e
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/409
upstream:
reviewed_by:
defects:
-/
import Mathlib

namespace SilvermanTate_ST_1_ex1_11



/- ═══════════════ [P30] Ex 1.11 — abstract composition law `*` with P*Q=Q*P, P*(P*Q)=Q, and the derived law P+Q=O*(P*Q) ═══════════════ -/

namespace ST_1_ex1_11

/-!
`S` is a set with a composition law `*` (here `star`) satisfying
  (1) `P * Q = Q * P` (hypothesis `hcomm`) and
  (2) `P * (P * Q) = Q` (hypothesis `hinvol`).
For a fixed `O ∈ S` the new law is `P + Q = O * (P * Q)` (`add star O`).
-/

variable {S : Type*}

/-- The derived composition law `P + Q := O * (P * Q)`. -/
def add (star : S → S → S) (O : S) (P Q : S) : S := star O (star P Q)

/-- [P30] Ex 1.11(a): `+` is commutative and `O` is an identity element. -/
theorem statement_a (star : S → S → S)
    (hcomm : ∀ P Q, star P Q = star Q P)
    (hinvol : ∀ P Q, star P (star P Q) = Q) (O : S) :
    (∀ P Q, add star O P Q = add star O Q P) ∧ (∀ P, add star O P O = P) := by
  sorry

/-- [P30] Ex 1.11(b): for any `P, Q ∈ S` the equation `X + P = Q` has the unique
solution `X = P * (Q * O)`. -/
theorem statement_b (star : S → S → S)
    (hcomm : ∀ P Q, star P Q = star Q P)
    (hinvol : ∀ P Q, star P (star P Q) = Q) (O : S) (P Q : S) :
    add star O (star P (star Q O)) P = Q ∧
      ∀ X, add star O X P = Q → X = star P (star Q O) := by
  sorry

/-- [P30] Ex 1.11(b), second half: with `-P := P * (O * O)`, the element `-P` is
the unique solution in `S` of `X + P = O`. -/
theorem statement_b' (star : S → S → S)
    (hcomm : ∀ P Q, star P Q = star Q P)
    (hinvol : ∀ P Q, star P (star P Q) = Q) (O : S) (P : S) :
    add star O (star P (star O O)) P = O ∧
      ∀ X, add star O X P = O → X = star P (star O O) := by
  sorry

/-- [P30] Ex 1.11(c): `+` is associative (and thus `(S, +)` is a group) if and
only if `(3)`: `R * (O * (P * Q)) = P * (O * (Q * R))` for all `P, Q, R ∈ S`. -/
theorem statement_c (star : S → S → S)
    (hcomm : ∀ P Q, star P Q = star Q P)
    (hinvol : ∀ P Q, star P (star P Q) = Q) (O : S) :
    (∀ P Q R, add star O (add star O P Q) R = add star O P (add star O Q R)) ↔
      (∀ P Q R, star R (star O (star P Q)) = star P (star O (star Q R))) := by
  sorry

/-- [P30] Ex 1.11(d): for another point `O' ∈ S` define `P +' Q = O' * (P * Q)`.
If `+` is associative then so is `+'`, and `P ↦ O * (O' * P)` is a group
isomorphism `(S, +) → (S, +')` (encoded as: bijective and operation-preserving). -/
theorem statement_d (star : S → S → S)
    (hcomm : ∀ P Q, star P Q = star Q P)
    (hinvol : ∀ P Q, star P (star P Q) = Q) (O O' : S)
    (hassoc : ∀ P Q R, add star O (add star O P Q) R = add star O P (add star O Q R)) :
    (∀ P Q R, add star O' (add star O' P Q) R = add star O' P (add star O' Q R)) ∧
    Function.Bijective (fun P => star O (star O' P)) ∧
    (∀ P Q, star O (star O' (add star O P Q))
      = add star O' (star O (star O' P)) (star O (star O' Q))) := by
  sorry

/-- [P30] Ex 1.11(e): there is a set `S` with a composition law `*` satisfying
(1) and (2) such that `(S, +)` is NOT a group.

FIDELITY: by parts (a) and (b), the law `+` is always commutative with identity
`O` and with unique solutions to `X + P = Q`; hence `(S, +)` fails to be a group
exactly when `+` fails to be associative, which is how "not a group" is encoded. -/
theorem statement_e :
    ∃ (S : Type) (star : S → S → S) (O : S),
      (∀ P Q, star P Q = star Q P) ∧
      (∀ P Q, star P (star P Q) = Q) ∧
      ¬ (∀ P Q R, add star O (add star O P Q) R = add star O P (add star O Q R)) := by
  sorry

end ST_1_ex1_11

end SilvermanTate_ST_1_ex1_11
