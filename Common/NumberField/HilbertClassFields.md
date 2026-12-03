# NT-0361 statement foundations

Source: Neukirch, *Algebraic Number Theory*, Chapter VI, Section 6,
Exercise 1 (printed p. 404). The NTbenchmark transcription is
`https://github.com/EonMath/NTbenchmark/blob/21f1a31/NTbenchmark_hard.tex` line 583. The source asks for
`Gal(K¹/H) ≅ (ℤ/2ℤ)^(r-l)`, where `K¹` is the big Hilbert class field, `H` is
the ordinary Hilbert class field, `r` counts real places, and `2^l` is the
index of totally positive units in all units.

`HilbertClassFields.lean` defines the two fields as suprema inside
`AlgebraicClosure K`. Their finite building blocks are actual intermediate
fields satisfying `FiniteDimensional`, `IsAbelianGalois`, and Mathlib's
`Algebra.IsUnramifiedAt` at every nonzero prime of the integer ring. The
ordinary field additionally uses `InfinitePlace.IsUnramified` at every
infinite place. The relative group is the actual `AlgEquiv` automorphism
group of the big field over the ordinary field. Totally positive units are
the intersection of preimages of `Units.posSubgroup ℝ` over all real places.

The module proves only the definitional inclusion `H ≤ K¹`. It does not assume
the class field theory computation of the relative Galois group, nor the
finiteness of either supremum. Those belong to the proof of the benchmark
theorem or to prior general class field theory, not to this statement module.
