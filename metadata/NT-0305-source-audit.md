# NT-0305 source normalization audit

The scanned English edition of Neukirch, *Algebraic Number Theory*,
Chapter IV, page 288, Definition (4.6) first defines a Henselian valuation
`v : A_k -> ZHat` with `Z := v(A_k)` containing the **standard** integers
and `Z/nZ = Z/nZ` for every positive integer `n`. The preceding paragraph
says only that `d : G -> ZHat` is the initial datum; it introduces no
equivalence under changes of target coordinate. This is PDF page index 298
in `.workspace/references/source-cache/neukirch.pdf`.

Page 298, Section 5, Exercise 2 generalizes this to a Henselian
`P`-valuation `v : A_k -> Z_P` by requiring, in part (i), that
`Z := v(A_k)` contain the standard copy of `Z`, and that
`Z/nZ` be cyclic of order `n` for every `P`-supported natural number `n`.
The local source is `.workspace/references/source-cache/neukirch.pdf`, PDF page index
308. `NTbenchmark_medium.tex`, lines 298-318, transcribes the same condition.

Page 305, Section 6, Exercise 3 then quantifies over **another surjective
homomorphism** `d' : G -> Z_p`, without restricting its normalization, and
defines `v'` by composing the norm residue symbol with `d'`. It concludes
that `(d', v')` is again a `p`-class field theory. The scan is PDF page index
315, and `NTbenchmark_medium.tex`, lines 370-386, agrees.

These two printed conditions are incompatible under an unrestricted change
of coordinate. For example, set `p = 3`, take a surjection `d : G -> Z_3`,
and replace it by `d' = 2*d`. Multiplication by `2` is an automorphism of
`Z_3`, so `d'` remains surjective and has the same kernel. The infinite
norm residue symbol is unchanged, hence its composite with `d'` is
`v' = 2*v`. If the original value group is the standard `Z`, the new value
group is `2*Z`, which does not contain `1`. It still satisfies the quotient
condition modulo powers of `3`; the containment of standard `Z` is the
failure. The prior PR 752 statement (base head `25507c5`) again enforced literal
containment in `IsHenselianP`, so its conclusion was false in this case.
Commit `658826d` temporarily allowed a unit-scaled copy of the integers;
`cac2a0f` reverted that editorial change. The Lean proposition requires each standard integer as a value. Its
docstring described that literal condition. The mathematical counterexample
to the printed version is unchanged.

Two possible editorial corrections would be mathematically coherent:

1. Define Henselianity only up to a unit coordinate on `Z_p`: require some
   `u : Z_p^x` such that `u*Z` is contained in the value group, with the
   quotient and norm-image conditions transported through the same
   coordinate.
2. Restrict the allowable `d'` in Exercise 3 so its induced value group
   contains the standard `Z`, while stating the restriction explicitly.

Neither correction appears in the scanned source or the NTbenchmark TeX.
The benchmark now makes editorial choice 1 explicit: `IsHenselianP` has
one existential unit `c` controlling both the embedded integer lattice and
the quotient condition. Its norm images are measured in the actual value
group. In the counterexample `d' = 2d`, choose `c = 2`; both the lattice and
residue conditions transport together. This removes that obstruction without
assuming the desired conclusion for `d'` or trivializing the class field
symbol comparison. The theorem remains a `sorry` target, not a proof.

## Remaining mathematical validation

Finite symbol surjectivity makes the new image `W = v'(A_k)` dense in `Z_p`,
so `W` contains a unit `c` and hence `c*Z`. Density alone does not establish
the residue quotient in `IsHenselianP`: for irrational `alpha ∈ p*Z_p`, the
dense subgroup `Z + alpha*Z` contains `1` but has a two-dimensional quotient
modulo `p`. The required extra property is `W ∩ p^e Z_p = p^e W` for every
`e`, or an equivalent argument from the class-field norm axioms. Likewise,
the norm-image condition for every open subgroup with respect to `d'` still
requires proof for an unrestricted second degree map. We have not established
that the original hypotheses force either property, nor constructed a full
countermodel to the unit-corrected unrestricted statement.

## Integral-unit benchmark correction

The current benchmark requires `d' = m*d` for a positive ordinary integer
`m` prime to `p`. This is an explicit editorial restriction on the printed
quantifier, not a claimed author erratum. Such `m` is a `p`-adic unit, so
`ker d' = ker d`, all finite layers coincide, and their residue-degree
indices agree. Compatibility of the infinite symbol representative with
every finite layer, together with the old normalization, gives `v' = m*v`
on `A_k`. Multiplication by the unit `m` transports the image lattice,
residue quotient, and norm-image equation.

The positive-integer restriction also permits transport of the Frobenius
norm law. Given a new Frobenius lift `st` of degree `n*f_U`, `st^m` has old
degree `n*f_U`. If `pi` has the required new norm valuation, then `pi^m`
has the required old norm valuation. The auxiliary closed subgroup is
unchanged by replacing `st` with `st^m`: its quotient by `V ∩ ker d` is
procyclic pro-`p`, and multiplication by `m` is an automorphism. At a normal
abelian finite quotient `U/V`, the old law gives the `m`-th power of the
desired new equality. Since `U/V` is a finite `p`-group, the `m`-th power map
is injective and the equality follows. Conversely, an old positive-degree
lift has new positive degree multiplied by `m`, so any competing family
satisfying the new law also satisfies the old law. The original canonical
uniqueness hypothesis then identifies it with `Φ`.

The original `FrobeniusNormLaw` and uniqueness clause quantified over
arbitrary `V ≤ U`, while `IsSymbolFamily` only describes normal abelian
quotients. Both clauses now require normality and abelianness, as needed
for a norm residue symbol in `G(U/V)` and for the power argument. This is
an interface correction, not a change to the finite class-field target.
The theorem remains an unproved `sorry` target; its proof must formalize
the group-theoretic and valuation steps above.

## Independent review and validation (2026-10-11)

Root independently checked the power-transport argument above, including the
normal/abelian scope of the finite symbols, and compiled the revised statement
in the main environment. Only the intended target proof hole remains. The
user has authorized substantive source amendments: this deliberately restricted
rescaling theorem replaces the unrestricted printed assertion for the benchmark.
It is not an author-issued erratum. It still requires recovering the induced
valuation, transporting its Henselian quotient and norm conditions, and proving
canonical finite reciprocity unchanged at every abelian level. Remove has-defect
for this explicitly revised problem; no proved label is claimed.
