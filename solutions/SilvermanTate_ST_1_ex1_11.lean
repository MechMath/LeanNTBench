/- @problem
id:          NT-0409
book:        SilvermanTate
source:      Silverman & Tate, Rational Points on Elliptic Curves, ST.1.ex1.11
difficulty:  medium
origin:      NTbenchmark@21f1a31:medium/SilvermanTate_ST_1_ex1_11.lean
status:      staging
targets:     statement_a, statement_b, statement_b', statement_c, statement_d, statement_e
interface:   none
issue:       https://github.com/EonMath/LeanNTBench/issues/409
upstream:
reviewed_by:
defects:
-/
import Mathlib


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

private def exampleStar6 (x y : Fin 6) : Fin 6 :=
  Fin.ofNat 6 (match x.val, y.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 3 | 0, 3 => 2 | 0, 4 => 5 | 0, 5 => 4
    | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 4 | 1, 3 => 5 | 1, 4 => 2 | 1, 5 => 3
    | 2, 0 => 3 | 2, 1 => 4 | 2, 2 => 2 | 2, 3 => 0 | 2, 4 => 1 | 2, 5 => 5
    | 3, 0 => 2 | 3, 1 => 5 | 3, 2 => 0 | 3, 3 => 4 | 3, 4 => 3 | 3, 5 => 1
    | 4, 0 => 5 | 4, 1 => 2 | 4, 2 => 1 | 4, 3 => 3 | 4, 4 => 4 | 4, 5 => 0
    | 5, 0 => 4 | 5, 1 => 3 | 5, 2 => 5 | 5, 3 => 1 | 5, 4 => 0 | 5, 5 => 2
    | _, _ => 0)

/-- [P30] Ex 1.11(a): `+` is commutative and `O` is an identity element. -/
theorem statement_a (star : S → S → S)
    (hcomm : ∀ P Q, star P Q = star Q P)
    (hinvol : ∀ P Q, star P (star P Q) = Q) (O : S) :
    (∀ P Q, add star O P Q = add star O Q P) ∧ (∀ P, add star O P O = P) := by
  constructor
  · intro P Q
    unfold add
    rw [hcomm P Q]
  · intro P
    unfold add
    rw [hcomm P O]
    exact hinvol O P

/-- [P30] Ex 1.11(b): for any `P, Q ∈ S` the equation `X + P = Q` has the unique
solution `X = P * (Q * O)`. -/
theorem statement_b (star : S → S → S)
    (hcomm : ∀ P Q, star P Q = star Q P)
    (hinvol : ∀ P Q, star P (star P Q) = Q) (O : S) (P Q : S) :
    add star O (star P (star Q O)) P = Q ∧
      ∀ X, add star O X P = Q → X = star P (star Q O) := by
  constructor
  · unfold add
    rw [hcomm (star P (star Q O)) P]
    rw [hinvol P (star Q O)]
    rw [hcomm Q O]
    exact hinvol O Q
  · intro X hX
    have h := congrArg (star O) hX
    change star O (star O (star X P)) = star O Q at h
    rw [hinvol O] at h
    have hXP : star X P = star O Q := h
    have h' := congrArg (star P) hXP
    rw [hcomm X P, hinvol P, hcomm O Q] at h'
    exact h'

/-- [P30] Ex 1.11(b), second half: with `-P := P * (O * O)`, the element `-P` is
the unique solution in `S` of `X + P = O`. -/
theorem statement_b' (star : S → S → S)
    (hcomm : ∀ P Q, star P Q = star Q P)
    (hinvol : ∀ P Q, star P (star P Q) = Q) (O : S) (P : S) :
    add star O (star P (star O O)) P = O ∧
      ∀ X, add star O X P = O → X = star P (star O O) := by
  simpa using (statement_b star hcomm hinvol O P O)

/-- [P30] Ex 1.11(c): `+` is associative (and thus `(S, +)` is a group) if and
only if `(3)`: `R * (O * (P * Q)) = P * (O * (Q * R))` for all `P, Q, R ∈ S`. -/
theorem statement_c (star : S → S → S)
    (hcomm : ∀ P Q, star P Q = star Q P)
    (hinvol : ∀ P Q, star P (star P Q) = Q) (O : S) :
    (∀ P Q R, add star O (add star O P Q) R = add star O P (add star O Q R)) ↔
      (∀ P Q R, star R (star O (star P Q)) = star P (star O (star Q R))) := by
  constructor
  · intro hassoc P Q R
    have h := hassoc P Q R
    change star O (star O (star P Q) |> fun t => star t R) =
      star O (star P (star O (star Q R))) at h
    have h' := congrArg (star O) h
    rw [hinvol O, hinvol O] at h'
    simpa only [hcomm (star O (star P Q)) R] using h'
  · intro h P Q R
    have h' := h P Q R
    have h'' : star (star O (star P Q)) R = star P (star O (star Q R)) := by
      rw [hcomm (star O (star P Q)) R]
      exact h'
    unfold add
    exact congrArg (star O) h''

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
  letI : CommGroup S := {
    mul := add star O
    one := O
    inv := fun x => star x (star O O)
    mul_assoc := hassoc
    one_mul := by
      intro x
      unfold add
      exact hinvol O x
    mul_one := by
      intro x
      change add star O x O = x
      unfold add
      rw [hcomm x O]
      exact hinvol O x
    inv_mul_cancel := by
      intro x
      exact (statement_b' star hcomm hinvol O x).1
    mul_comm := by
      intro x y
      exact (statement_a star hcomm hinvol O).1 x y
  }
  have hstar (P Q : S) : star P Q = star O (add star O P Q) := by
    unfold add
    exact (hinvol O (star P Q)).symm
  have hf (x : S) : star O x = star O O * x⁻¹ := by
    have hinner : star (star O x) x = O := by
      rw [hcomm, hcomm O x]
      exact hinvol x O
    have hsum : add star O (star O x) x = star O O := by
      unfold add
      rw [hinner]
    calc
      star O x = (star O x * x) * x⁻¹ := by simp [mul_assoc, mul_comm, mul_left_comm]
      _ = star O O * x⁻¹ := by
        rw [show star O x * x = star O O by exact hsum]
  have hstar_formula (x y : S) : star x y = star O O * (x * y)⁻¹ := by
    rw [hstar]
    exact hf (add star O x y)
  have hplus' (x y : S) : add star O' x y = x * y * O'⁻¹ := by
    unfold add
    rw [hstar_formula O' (star x y), hstar_formula x y]
    simp [mul_assoc, mul_comm, mul_left_comm] <;> rfl
  have hmap (x : S) : star O (star O' x) = O' * x := by
    rw [hstar_formula O (star O' x), hstar_formula O' x]
    simp [mul_assoc, mul_comm, mul_left_comm] <;> rfl
  constructor
  · intro P Q R
    rw [hplus' (add star O' P Q) R, hplus' P (add star O' Q R)]
    rw [hplus' P Q, hplus' Q R]
    simp [mul_assoc, mul_comm, mul_left_comm]
  constructor
  · constructor
    · intro x y h
      have h' : O' * x = O' * y := by simpa only [hmap] using h
      exact mul_left_cancel h'
    · intro y
      refine ⟨O'⁻¹ * y, ?_⟩
      change star O (star O' (O'⁻¹ * y)) = y
      rw [hmap]
      simp [mul_assoc, mul_comm, mul_left_comm]
  · intro P Q
    rw [hmap (add star O P Q), hplus' (star O (star O' P)) (star O (star O' Q))]
    rw [hmap P, hmap Q]
    change O' * (P * Q) = O' * P * (O' * Q) * O'⁻¹
    calc
      O' * (P * Q) = O' * (P * Q) * (O' * O'⁻¹) := by simp
      _ = O' * P * (O' * Q) * O'⁻¹ := by ac_rfl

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
  refine ⟨Fin 6, exampleStar6, 0, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro hassoc
    have hnot :
        add exampleStar6 (0 : Fin 6) (add exampleStar6 0 (2 : Fin 6) (2 : Fin 6)) (3 : Fin 6) ≠
          add exampleStar6 (0 : Fin 6) (2 : Fin 6)
            (add exampleStar6 0 (2 : Fin 6) (3 : Fin 6)) := by decide
    exact hnot (hassoc (2 : Fin 6) (2 : Fin 6) (3 : Fin 6))

end ST_1_ex1_11
