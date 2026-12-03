# Silverman VII reduction scope

Source: `silverman-aec-nt0195.pdf`, *The Arithmetic of Elliptic Curves*,
second edition. The page numbers below are printed numbers; the PDF indices are
zero-based.

- Printed 185 (PDF index 203) fixes a field complete for a discrete valuation,
  its valuation ring and residue field, and assumes both fields are perfect.
  It does not require a finite residue field.
- Printed 187-188 (PDF indices 205-206) defines reduction by integral
  homogeneous projective coordinates and states the exact sequence of VII.2.1.
- Printed 192 (PDF index 210) states VII.3.1: prime-to-residue-characteristic
  torsion in the reduction kernel is trivial; good reduction makes reduction
  injective on this torsion.
- VII.7.6, quoted in `NTbenchmark_medium.tex` at line 943, adds local
  compactness for projective and elliptic-point compactness, openness of the
  nonsingular-reduction subgroup, and finiteness of its quotient.

`Common/LocalField/CompleteDiscrete.lean` models the standing complete
discrete valuation assumptions without imposing local compactness or a finite
residue field. `PointReduction.lean` uses the integral minimal Weierstrass model
and proves that integral `x` forces integral `y`. For nonintegral `x`, it proves
that `v(x) < v(y)`, normalizes `[x:y:1]` to `[x/y:1:1/y]`, and proves that the
residue coordinates are `[0:1:0]`. Thus the two branches match Silverman's
homogeneous-coordinate reduction. The exact-sequence and torsion conclusions
are theorem targets, not common foundation facts.
