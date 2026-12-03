# NT-0360: all places and actual maximal abelian extensions

Source: Neukirch, Algebraic Number Theory, VI.5 Exercise 2, printed p.394
(PDF index 402 of the cached scan).
PDF SHA256: 3f1516369f11c5786275d60b9130ee29b9bb0199fb345062055d60b50a715245.
Previous PR806 head: ca1fd7ab6baf2ca40daadc011fa93f4986e554e3.

The source says every place of K. The earlier nonarchimedean-local-field
interface excluded infinite places and selected maximal abelian fields via
supplied universal properties. The repaired statement includes finite and
infinite places and uses their actual Mathlib completions.

Common.NumberField.PlaceCompletion defines Place as nonzero finite prime
ideals plus infinite places. Completion is the corresponding adic or
absolute-value completion; its field and scalar instances are selected
from the existing Mathlib instances by cases.

Common.FieldTheory.MaximalAbelianExtension defines the maximal abelian
extension contained in an ambient field as the supremum of its actual
finite-dimensional abelian Galois intermediate fields. No abelianness,
class field theory theorem, or equality is added as an axiom or hypothesis.

The ambient field is the algebraic closure of the actual completion. Both
sides of the source equation are K-intermediate fields in it; restriction
of scalars and the intermediate-field supremum express the local field
and the compositum. This represents the image of K^ab inside the chosen
ambient algebraically closed field, without an arbitrary extra embedding.

Independent source/interface review passed. Both Common modules build and
all four object/instance axiom audits report only the standard three.
Standalone Lean 4.29.1 statement compilation passes with one intended
exercise hole. Not proved or accepted into main Bench.
