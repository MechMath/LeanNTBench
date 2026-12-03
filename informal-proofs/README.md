# NTBench informal reference proofs

English mathematical proofs for **474 problems**. Each entry links the frozen problem, its Lean reference, and the exact public declarations it covers. A problem may have several parts. The [machine-readable index](index.csv) maps the 474 IDs to all **707 declarations**, including auxiliary instances.

按下表选书，或在页面中搜索题号。点击题号可读英文证明，展开每篇末尾的 **Frozen Lean declarations** 可逐项核对原题。

- **Source-informed exposition (237)**. An original account draws on an identified written proof or exercise solution, with adjustments where the frozen declaration has different hypotheses or asks for additional conclusions.
- **Lean-based exposition (237)**. The account is based on the formal reference. This includes exercises with no located, matching written solution and cases where the Lean statement calls for a materially different argument.

These are editorial, AI-assisted expositions. Machine verification applies to the linked Lean references. Longer arguments sometimes invoke named intermediate results; the formal source gives their detailed proofs. Source citations identify the mathematical material consulted.

The statement release is [bench-proved-472-v1](../Bench). The [reference receipts](https://github.com/MechMath/LeanNTBench/blob/paper-v1.0/reproduction/paper-1202/references/summary.json) cover the 472 original references and the two later completions. All [474 Lean reference files](../solutions/) use the same filenames as their frozen statements. The [Tate–Sen entry](proofs/NT-0116.md) also links the source package for its 309 additional Lean modules.

| Source collection | Problems | Lean declarations |
|---|---:|---:|---:|
| [Apostol · Introduction to Analytic Number Theory](#book-apostol) | 69 | 99 |
| [Atiyah & Macdonald · Introduction to Commutative Algebra](#book-atiyahmacdonald) | 36 | 71 |
| [Brinon & Conrad · p-adic Hodge Theory](#book-brinonconrad) | 52 | 71 |
| [Cox · Primes of the Form x² + ny²](#book-cox) | 15 | 17 |
| [Silverman · The Arithmetic of Elliptic Curves (arithmetic selections)](#book-gtm106_arith) | 16 | 24 |
| [Silverman · The Arithmetic of Elliptic Curves (Chapter III)](#book-gtm106_ch3) | 15 | 24 |
| [Greenberg · Iwasawa Theory for Elliptic Curves](#book-greenberg) | 19 | 28 |
| [Jones & Jones · Elementary Number Theory](#book-jonesjones) | 49 | 71 |
| [Neukirch · Algebraic Number Theory (IV)](#book-neukirch_iv) | 51 | 78 |
| [Neukirch · Algebraic Number Theory (I–II)](#book-neukirch_i_ii) | 18 | 25 |
| [Neukirch · Algebraic Number Theory (V)](#book-neukirch_v) | 10 | 10 |
| [Neukirch · Algebraic Number Theory (VI)](#book-neukirch_vi) | 10 | 10 |
| [Neukirch · Algebraic Number Theory (VII)](#book-neukirch_vii) | 10 | 10 |
| [Pan & Pan · Foundations of Analytic Number Theory](#book-panpan) | 8 | 15 |
| [Rubin · Euler Systems](#book-rubin) | 9 | 9 |
| [Silverman & Tate · Rational Points on Elliptic Curves](#book-silvermantate) | 43 | 84 |
| [Murty & Esmonde · Problems in Algebraic Number Theory](#book-murty) | 44 | 61 |
| **Total** | **474** | **707** |

<a id="book-apostol"></a>

## Apostol · Introduction to Analytic Number Theory

- [NT-0001](proofs/NT-0001.md) — Two sums of integer parts
- [NT-0002](proofs/NT-0002.md) — A primitive-root criterion
- [NT-0003](proofs/NT-0003.md) — Power sums modulo a prime
- [NT-0004](proofs/NT-0004.md) — The sum of primitive roots
- [NT-0005](proofs/NT-0005.md) — The product of primitive roots
- [NT-0006](proofs/NT-0006.md) — Integral representations of Dirichlet series
- [NT-0007](proofs/NT-0007.md) — An Euler product with exponent weights
- [NT-0008](proofs/NT-0008.md) — Squarefree Euler factors
- [NT-0009](proofs/NT-0009.md) — A coprime double sum
- [NT-0010](proofs/NT-0010.md) — Two Liouville convolution series
- [NT-0011](proofs/NT-0011.md) — Partial sums on the line of real part one
- [NT-0012](proofs/NT-0012.md) — A logarithmic derivative identity
- [NT-0013](proofs/NT-0013.md) — A small-power bound for divisor sums
- [NT-0014](proofs/NT-0014.md) — Counting weighted prime powers
- [NT-0015](proofs/NT-0015.md) — Logarithmic derivatives near zeros
- [NT-0016](proofs/NT-0016.md) — Products over roots of unity
- [NT-0017](proofs/NT-0017.md) — Odd and distinct partitions
- [NT-0018](proofs/NT-0018.md) — The corrected q-binomial identity
- [NT-0019](proofs/NT-0019.md) — A logarithmic bound for reciprocal totients
- [NT-0020](proofs/NT-0020.md) — Reciprocal powers in reduced residue classes
- [NT-0021](proofs/NT-0021.md) — A weighted divisor asymptotic
- [NT-0022](proofs/NT-0022.md) — Two ways to count square divisibility
- [NT-0023](proofs/NT-0023.md) — A uniform formula for small denominators
- [NT-0024](proofs/NT-0024.md) — Divisor sums weighted by a real power
- [NT-0025](proofs/NT-0025.md) — Möbius sums with integer parts
- [NT-0026](proofs/NT-0026.md) — A constant term in a totient sum
- [NT-0027](proofs/NT-0027.md) — Weighted summatory totients
- [NT-0028](proofs/NT-0028.md) — Removing logarithmic prime weights
- [NT-0029](proofs/NT-0029.md) — A harmonic convolution asymptotic
- [NT-0030](proofs/NT-0030.md) — An affine recurrence cannot remain prime
- [NT-0031](proofs/NT-0031.md) — Counting coprime values by Möbius inversion
- [NT-0032](proofs/NT-0032.md) — A small representative of a modular multiple
- [NT-0033](proofs/NT-0033.md) — Primes that are sums of two squares
- [NT-0034](proofs/NT-0034.md) — A half-period bound for character sums
- [NT-0035](proofs/NT-0035.md) — An integral character sum modulo its conductor
- [NT-0036](proofs/NT-0036.md) — Vanishing at nonunits
- [NT-0037](proofs/NT-0037.md) — A character with a smaller period
- [NT-0038](proofs/NT-0038.md) — Prime-power polynomial values
- [NT-0039](proofs/NT-0039.md) — A weighted root-of-unity sum
- [NT-0040](proofs/NT-0040.md) — Factoring a Kloosterman sum
- [NT-0041](proofs/NT-0041.md) — Quadratic Gauss sums at prime powers
- [NT-0042](proofs/NT-0042.md) — A finite Fourier formula for the sawtooth
- [NT-0043](proofs/NT-0043.md) — Partial sums of Ramanujan sums
- [NT-0044](proofs/NT-0044.md) — Characters modulo twice an odd number
- [NT-0045](proofs/NT-0045.md) — Counting adjacent quadratic characters
- [NT-0046](proofs/NT-0046.md) — A sum of two squares modulo a prime
- [NT-0047](proofs/NT-0047.md) — A fourth moment of the Legendre symbol
- [NT-0048](proofs/NT-0048.md) — A half-interval Legendre sum
- [NT-0049](proofs/NT-0049.md) — Two descriptions of a Gauss sum
- [NT-0050](proofs/NT-0050.md) — Distinct coprime powers without a primitive root
- [NT-0051](proofs/NT-0051.md) — Recovering periodic zeta from Hurwitz zeta
- [NT-0052](proofs/NT-0052.md) — The functional equation of a periodic Dirichlet series
- [NT-0053](proofs/NT-0053.md) — A uniform logarithmic bound near one
- [NT-0054](proofs/NT-0054.md) — A vertical integral kernel
- [NT-0055](proofs/NT-0055.md) — A smoothed von Mangoldt sum
- [NT-0056](proofs/NT-0056.md) — Nonpositivity of a combination of logarithmic derivatives
- [NT-0057](proofs/NT-0057.md) — Extracting the type-four partition series
- [NT-0058](proofs/NT-0058.md) — Ramanujan’s partition identity modulo five
- [NT-0059](proofs/NT-0059.md) — A quintic specialization of the triple product
- [NT-0060](proofs/NT-0060.md) — Density of ratios of primes
- [NT-0061](proofs/NT-0061.md) — A prescribed initial decimal block
- [NT-0062](proofs/NT-0062.md) — A hyperbola decomposition of the Selberg sum
- [NT-0063](proofs/NT-0063.md) — A Tauberian conclusion from the prime number theorem
- [NT-0064](proofs/NT-0064.md) — The Mertens limit from a nonnegative sequence
- [NT-0065](proofs/NT-0065.md) — Bounds for limits of indetermination
- [NT-0066](proofs/NT-0066.md) — Reciprocals of primes in a progression
- [NT-0067](proofs/NT-0067.md) — An infinite family of mutually restricted primes
- [NT-0068](proofs/NT-0068.md) — A weighted primitive character sum
- [NT-0069](proofs/NT-0069.md) — An improved primitive character bound

<a id="book-atiyahmacdonald"></a>

## Atiyah & Macdonald · Introduction to Commutative Algebra

- [NT-0070](proofs/NT-0070.md) — Surjectivity modulo the Jacobson radical
- [NT-0071](proofs/NT-0071.md) — Flatness of the polynomial algebra
- [NT-0072](proofs/NT-0072.md) — Support and localization
- [NT-0073](proofs/NT-0073.md) — Localization at one plus an ideal
- [NT-0074](proofs/NT-0074.md) — Spectra under localization and quotient
- [NT-0075](proofs/NT-0075.md) — Restrictions on distinguished opens and stalks
- [NT-0076](proofs/NT-0076.md) — Radical ideals have no embedded components
- [NT-0077](proofs/NT-0077.md) — A primary ideal which is not a maximal-ideal power
- [NT-0078](proofs/NT-0078.md) — An embedded component in a polynomial ring
- [NT-0079](proofs/NT-0079.md) — Integral morphisms are closed on spectra
- [NT-0080](proofs/NT-0080.md) — Finite-group invariants and localization
- [NT-0081](proofs/NT-0081.md) — Transitivity on primes over an invariant prime
- [NT-0082](proofs/NT-0082.md) — Localization can destroy integrality
- [NT-0083](proofs/NT-0083.md) — A multiplicatively closed complement
- [NT-0084](proofs/NT-0084.md) — Endomorphisms and chain conditions
- [NT-0085](proofs/NT-0085.md) — Maximal finite submodules imply Noetherianity
- [NT-0086](proofs/NT-0086.md) — Cohen’s criterion for Noetherian rings
- [NT-0087](proofs/NT-0087.md) — Noetherianity descends by faithful flatness
- [NT-0088](proofs/NT-0088.md) — Nilpotent power series
- [NT-0089](proofs/NT-0089.md) — Gauss’s lemma over a Dedekind domain
- [NT-0090](proofs/NT-0090.md) — A criterion for discrete valuation rings
- [NT-0091](proofs/NT-0091.md) — A finite kernel of a split surjection
- [NT-0092](proofs/NT-0092.md) — Generating families of a free module
- [NT-0093](proofs/NT-0093.md) — Integral closure and Galois invariants
- [NT-0094](proofs/NT-0094.md) — Units and radicals in integral extensions
- [NT-0095](proofs/NT-0095.md) — Two generators for Dedekind ideals
- [NT-0096](proofs/NT-0096.md) — Compatible congruences over a Dedekind domain
- [NT-0097](proofs/NT-0097.md) — Vanishing of completion and support
- [NT-0098](proofs/NT-0098.md) — Regular elements and completion
- [NT-0099](proofs/NT-0099.md) — Closed maximal ideals in the adic topology
- [NT-0100](proofs/NT-0100.md) — Faithful flatness of adic completion
- [NT-0101](proofs/NT-0101.md) — Lifting coprime monic factors
- [NT-0102](proofs/NT-0102.md) — Finite fibers of integral closure
- [NT-0103](proofs/NT-0103.md) — Artinian rings and discrete spectra
- [NT-0104](proofs/NT-0104.md) — Artinian algebras of finite type
- [NT-0105](proofs/NT-0105.md) — Finite and discrete fibers

<a id="book-brinonconrad"></a>

## Brinon & Conrad · p-adic Hodge Theory

- [NT-0106](proofs/NT-0106.md) — Tate twists preserve de Rham admissibility
- [NT-0107](proofs/NT-0107.md) — Recovering an algebraic extension from its completion
- [NT-0108](proofs/NT-0108.md) — Stable and unstable lattices for a Frobenius module
- [NT-0109](proofs/NT-0109.md) — Frobenius on the dual of an étale module
- [NT-0110](proofs/NT-0110.md) — Independence of Hodge–Tate eigenspaces
- [NT-0111](proofs/NT-0111.md) — Kernels, images and cokernels of étale Frobenius modules
- [NT-0112](proofs/NT-0112.md) — Continuity of the induced Galois homomorphism
- [NT-0113](proofs/NT-0113.md) — Fixed points in a completed algebraic closure
- [NT-0114](proofs/NT-0114.md) — Openness and coefficient compatibility of Fontaine’s map
- [NT-0115](proofs/NT-0115.md) — Weak admissibility and duality
- [NT-0116](proofs/NT-0116.md) — Tate–Sen cohomology of one-dimensional twists
- [NT-0117](proofs/NT-0117.md) — Hodge–Tate reconstruction, tensor products and duals
- [NT-0118](proofs/NT-0118.md) — Base change of Hodge–Tate eigenspaces
- [NT-0119](proofs/NT-0119.md) — Powers of Fontaine’s kernel before and after inverting p
- [NT-0120](proofs/NT-0120.md) — Extensions and one-cocycles
- [NT-0121](proofs/NT-0121.md) — Unramified completion commutes with a totally ramified extension
- [NT-0122](proofs/NT-0122.md) — The filtration on a space of linear maps
- [NT-0123](proofs/NT-0123.md) — Subquotients over a Cohen ring
- [NT-0124](proofs/NT-0124.md) — Descent of invariant residue classes modulo powers of p
- [NT-0125](proofs/NT-0125.md) — Tensoring isoclinic slope data
- [NT-0126](proofs/NT-0126.md) — Frobenius and monodromy commute with the expected factor
- [NT-0127](proofs/NT-0127.md) — Rank-one filtered Frobenius modules
- [NT-0128](proofs/NT-0128.md) — A crystalline hyperplane and a transverse semistable class
- [NT-0129](proofs/NT-0129.md) — Lifting maps out of a strict p-ring
- [NT-0130](proofs/NT-0130.md) — Independence of the ideal in the tilt construction
- [NT-0131](proofs/NT-0131.md) — Comparison of de Rham and Hodge–Tate dimensions
- [NT-0132](proofs/NT-0132.md) — Exactness, tensors and duality for de Rham representations
- [NT-0133](proofs/NT-0133.md) — Strictness of the de Rham comparison
- [NT-0134](proofs/NT-0134.md) — Filtered Galois descent
- [NT-0135](proofs/NT-0135.md) — Hodge numbers and linear constructions
- [NT-0136](proofs/NT-0136.md) — Newton numbers from slope multiplicities
- [NT-0137](proofs/NT-0137.md) — The characteristic-p Frobenius correspondence
- [NT-0138](proofs/NT-0138.md) — Algebraic closedness of the tilt fraction field
- [NT-0139](proofs/NT-0139.md) — Admissible representations and tensor operations
- [NT-0140](proofs/NT-0140.md) — Scalar extension and induction adjunction
- [NT-0141](proofs/NT-0141.md) — A failure of multiplicative closure
- [NT-0142](proofs/NT-0142.md) — Slopes and bounded Frobenius powers
- [NT-0143](proofs/NT-0143.md) — Eigenlines in a filtered two-dimensional module
- [NT-0144](proofs/NT-0144.md) — Finite étale algebras from Galois sets
- [NT-0145](proofs/NT-0145.md) — Functoriality of relative Frobenius
- [NT-0146](proofs/NT-0146.md) — Étaleness when the order is invertible
- [NT-0147](proofs/NT-0147.md) — Nilpotence of monodromy
- [NT-0148](proofs/NT-0148.md) — The completed de Rham valuation ring
- [NT-0149](proofs/NT-0149.md) — The cyclotomic logarithm
- [NT-0150](proofs/NT-0150.md) — Integral models of unramified finite modules
- [NT-0151](proofs/NT-0151.md) — Weak admissibility in exact sequences
- [NT-0152](proofs/NT-0152.md) — Parameters of one-dimensional filtered modules
- [NT-0153](proofs/NT-0153.md) — Flatness and reduction of the crystalline ring
- [NT-0154](proofs/NT-0154.md) — Continuity detected on p-power quotients
- [NT-0155](proofs/NT-0155.md) — Fontaine descent over a Cohen ring
- [NT-0156](proofs/NT-0156.md) — Invariants of the de Rham field
- [NT-0157](proofs/NT-0157.md) — Companion, diagonal and Jordan forms

<a id="book-cox"></a>

## Cox · Primes of the Form x² + ny²

- [NT-0158](proofs/NT-0158.md) — Two squares
- [NT-0159](proofs/NT-0159.md) — The form $x^2+2y^2$
- [NT-0160](proofs/NT-0160.md) — The form $x^2+3y^2$
- [NT-0161](proofs/NT-0161.md) — Primitive representations and change of basis
- [NT-0162](proofs/NT-0162.md) — Discriminants and square roots modulo an odd integer
- [NT-0163](proofs/NT-0163.md) — A Legendre symbol and prime representation
- [NT-0164](proofs/NT-0164.md) — Reduction of positive definite forms
- [NT-0165](proofs/NT-0165.md) — Finiteness of form classes
- [NT-0166](proofs/NT-0166.md) — Two forms of discriminant $-108$
- [NT-0167](proofs/NT-0167.md) — Arbitrarily large powers of two in quadratic class numbers
- [NT-0168](proofs/NT-0168.md) — Class number one for discriminants $-4n$
- [NT-0169](proofs/NT-0169.md) — Primes represented by $x^2+5y^2$
- [NT-0170](proofs/NT-0170.md) — A cubic-residue criterion for $x^2+27y^2$
- [NT-0171](proofs/NT-0171.md) — A quartic criterion for $x^2+14y^2$
- [NT-0172](proofs/NT-0172.md) — Represented unit residues form a genus coset

<a id="book-gtm106_arith"></a>

## Silverman · The Arithmetic of Elliptic Curves (arithmetic selections)

- [NT-0173](proofs/NT-0173.md) — Cauchy--Schwarz for a quadratic degree
- [NT-0174](proofs/NT-0174.md) — Compact local points and the smooth reduction subgroup
- [NT-0175](proofs/NT-0175.md) — Descent from a finite Galois extension
- [NT-0176](proofs/NT-0176.md) — Finite generation by height descent
- [NT-0177](proofs/NT-0177.md) — The extension formula at all places
- [NT-0178](proofs/NT-0178.md) — Geometric torsion of an elliptic curve
- [NT-0179](proofs/NT-0179.md) — Hasse bound
- [NT-0180](proofs/NT-0180.md) — Frobenius and extension-field point counts
- [NT-0181](proofs/NT-0181.md) — Rationality of the elliptic-curve zeta series
- [NT-0182](proofs/NT-0182.md) — Minimal equations and invariant differentials
- [NT-0183](proofs/NT-0183.md) — Exactness of reduction
- [NT-0184](proofs/NT-0184.md) — Prime-to-characteristic torsion and reduction
- [NT-0185](proofs/NT-0185.md) — Cassels bound on torsion denominators
- [NT-0186](proofs/NT-0186.md) — Smooth, nodal and cuspidal reduction
- [NT-0187](proofs/NT-0187.md) — The Neron--Ogg--Shafarevich criterion
- [NT-0188](proofs/NT-0188.md) — Height estimates and finiteness

<a id="book-gtm106_ch3"></a>

## Silverman · The Arithmetic of Elliptic Curves (Chapter III)

- [NT-0189](proofs/NT-0189.md) — The finite kernel of an isogeny
- [NT-0190](proofs/NT-0190.md) — Multiplication and complex torsion
- [NT-0191](proofs/NT-0191.md) — A left inverse makes the Tate-module map injective
- [NT-0192](proofs/NT-0192.md) — A definite quaternion algebra does not split over the reals
- [NT-0193](proofs/NT-0193.md) — Splitting two quaternion tensor products
- [NT-0194](proofs/NT-0194.md) — Free modules of Tate-module ranks
- [NT-0195](proofs/NT-0195.md) — The concrete Weil pairing
- [NT-0196](proofs/NT-0196.md) — Fibers and translations of an isogeny
- [NT-0197](proofs/NT-0197.md) — A regular elliptic-curve map preserves addition
- [NT-0198](proofs/NT-0198.md) — Injectivity of the extended Tate-module map
- [NT-0199](proofs/NT-0199.md) — Orders with a positive involution
- [NT-0200](proofs/NT-0200.md) — Classification of elliptic endomorphism rings
- [NT-0201](proofs/NT-0201.md) — Pairings for dual isogenies
- [NT-0202](proofs/NT-0202.md) — Characteristic forced by a definite quaternion algebra
- [NT-0203](proofs/NT-0203.md) — A two-sided inverse gives the isogeny-map bijection

<a id="book-greenberg"></a>

## Greenberg · Iwasawa Theory for Elliptic Curves

- [NT-0204](proofs/NT-0204.md) — The continuous p-adic action on a primary group
- [NT-0205](proofs/NT-0205.md) — No new primary torsion in a p-adic tower
- [NT-0206](proofs/NT-0206.md) — Unramifiedness away from p in a Zp-extension
- [NT-0207](proofs/NT-0207.md) — Automorphisms of a finite sum of Prüfer groups
- [NT-0208](proofs/NT-0208.md) — Galois invariants and representation multiplicities
- [NT-0209](proofs/NT-0209.md) — Duality for primary and pro-p groups
- [NT-0210](proofs/NT-0210.md) — Cohomology of a cyclic and a procyclic group
- [NT-0211](proofs/NT-0211.md) — The local corank formula for a character
- [NT-0212](proofs/NT-0212.md) — Cyclotomic local cohomology
- [NT-0213](proofs/NT-0213.md) — Unramified elliptic cohomology at good reduction
- [NT-0214](proofs/NT-0214.md) — Equality of two local ordinary images
- [NT-0215](proofs/NT-0215.md) — Infinitely many quadratic fields increase rank
- [NT-0216](proofs/NT-0216.md) — Ranks in a multiquadratic field
- [NT-0217](proofs/NT-0217.md) — Unbounded rank in the compositum of quadratic fields
- [NT-0218](proofs/NT-0218.md) — An infinite kernel of global localization
- [NT-0219](proofs/NT-0219.md) — Recovering the Selmer group by inflation
- [NT-0220](proofs/NT-0220.md) — Vanishing of the local tensor away from p
- [NT-0221](proofs/NT-0221.md) — The maximal divisible local condition
- [NT-0222](proofs/NT-0222.md) — Rank increments in cyclic p-power layers

<a id="book-jonesjones"></a>

## Jones & Jones · Elementary Number Theory

- [NT-0223](proofs/NT-0223.md) — Primes represented by the Eisenstein norm
- [NT-0224](proofs/NT-0224.md) — Finitely many Pythagorean triples containing a fixed integer
- [NT-0225](proofs/NT-0225.md) — Descent for a Pythagorean triple with doubled hypotenuse
- [NT-0226](proofs/NT-0226.md) — Coprimality of a product and a sum of squares
- [NT-0227](proofs/NT-0227.md) — Nonnegative combinations of two coprime integers
- [NT-0228](proofs/NT-0228.md) — Counting multiples and valuations of a factorial
- [NT-0229](proofs/NT-0229.md) — Arbitrarily long strings of composite integers
- [NT-0230](proofs/NT-0230.md) — When a power plus one can be prime
- [NT-0231](proofs/NT-0231.md) — Mixed radix complete residue systems
- [NT-0232](proofs/NT-0232.md) — Every function on a prime field is polynomial
- [NT-0233](proofs/NT-0233.md) — Roots of a polynomial modulo twenty one
- [NT-0234](proofs/NT-0234.md) — Wilson’s theorem by inverse pairs
- [NT-0235](proofs/NT-0235.md) — Two prescribed ratios of the totient
- [NT-0236](proofs/NT-0236.md) — Finite fibers of Euler’s totient
- [NT-0237](proofs/NT-0237.md) — A divisibility property of Mersenne numbers
- [NT-0238](proofs/NT-0238.md) — A quadratic residue modulo three hundred eighty three
- [NT-0239](proofs/NT-0239.md) — An integral obstruction invisible to every modulus
- [NT-0240](proofs/NT-0240.md) — A square unit cannot be a primitive root
- [NT-0241](proofs/NT-0241.md) — Fermat primes and the square or generator property
- [NT-0242](proofs/NT-0242.md) — Two sums over quadratic residues
- [NT-0243](proofs/NT-0243.md) — Möbius inversion of divisor counts and divisor sums
- [NT-0244](proofs/NT-0244.md) — The identity for Dirichlet convolution
- [NT-0245](proofs/NT-0245.md) — Sum of primitive roots of unity
- [NT-0246](proofs/NT-0246.md) — Multiplicativity of square-divisor sums
- [NT-0247](proofs/NT-0247.md) — The Möbius Dirichlet series
- [NT-0248](proofs/NT-0248.md) — Dirichlet series of generalized divisor sums
- [NT-0249](proofs/NT-0249.md) — Derivative and logarithmic derivative of zeta
- [NT-0250](proofs/NT-0250.md) — A weak lower bound for the prime counting function
- [NT-0251](proofs/NT-0251.md) — Primes represented by twice a square plus a square
- [NT-0252](proofs/NT-0252.md) — Average numbers of sums of squares
- [NT-0253](proofs/NT-0253.md) — Infinite descent for a difference of fourth powers
- [NT-0254](proofs/NT-0254.md) — Consecutive nonsquarefree integers
- [NT-0255](proofs/NT-0255.md) — Roots of a prime cyclotomic polynomial
- [NT-0256](proofs/NT-0256.md) — Divisibility of a harmonic numerator
- [NT-0257](proofs/NT-0257.md) — Sum of totients over divisors
- [NT-0258](proofs/NT-0258.md) — Involutions modulo a power of two
- [NT-0259](proofs/NT-0259.md) — A primitive root modulo powers of three
- [NT-0260](proofs/NT-0260.md) — The supplementary law for minus two
- [NT-0261](proofs/NT-0261.md) — Counting squarefree divisors
- [NT-0262](proofs/NT-0262.md) — Dirichlet series of the divisor function
- [NT-0263](proofs/NT-0263.md) — Dirichlet series for sums of two squares
- [NT-0264](proofs/NT-0264.md) — A primitive root modulo powers of seven
- [NT-0265](proofs/NT-0265.md) — A Carmichael number has at least three prime factors
- [NT-0266](proofs/NT-0266.md) — When two generates a Fermat or Mersenne prime field
- [NT-0267](proofs/NT-0267.md) — Counting primitive-root lifts
- [NT-0268](proofs/NT-0268.md) — Infinitely many primes congruent to one modulo a power of two
- [NT-0269](proofs/NT-0269.md) — Subgroups of finite index in an integer lattice
- [NT-0270](proofs/NT-0270.md) — Dirichlet series of the number of prime divisors
- [NT-0271](proofs/NT-0271.md) — Dirichlet series for lattice subgroups

<a id="book-neukirch_iv"></a>

## Neukirch · Algebraic Number Theory (IV)

- [NT-0272](proofs/NT-0272.md) — Restriction for disjoint Galois extensions
- [NT-0273](proofs/NT-0273.md) — Galois group of an independent compositum
- [NT-0274](proofs/NT-0274.md) — Open normal neighbourhoods in a profinite group
- [NT-0275](proofs/NT-0275.md) — Closed quotients of profinite groups
- [NT-0276](proofs/NT-0276.md) — Universal property of topological abelianization
- [NT-0277](proofs/NT-0277.md) — Profinite exponents
- [NT-0278](proofs/NT-0278.md) — Limits of powers
- [NT-0279](proofs/NT-0279.md) — P-adic exponents in a pro-p group
- [NT-0280](proofs/NT-0280.md) — Sylow subgroups of a profinite group
- [NT-0281](proofs/NT-0281.md) — Sylow subgroups of completed integers and units
- [NT-0282](proofs/NT-0282.md) — Abelianization and inverse limits
- [NT-0283](proofs/NT-0283.md) — Additive Hilbert theorem 90
- [NT-0284](proofs/NT-0284.md) — Inflation and restriction in degree one
- [NT-0285](proofs/NT-0285.md) — Continuous cohomology from finite levels
- [NT-0286](proofs/NT-0286.md) — The six-term cohomology sequence
- [NT-0287](proofs/NT-0287.md) — Hilbert theorem 90 for infinite Galois extensions
- [NT-0288](proofs/NT-0288.md) — The canonical Kummer isomorphism
- [NT-0289](proofs/NT-0289.md) — Multiplicativity of the two-periodic Euler quotient
- [NT-0290](proofs/NT-0290.md) — Indices of composite endomorphisms
- [NT-0291](proofs/NT-0291.md) — Prime-order cyclic actions
- [NT-0292](proofs/NT-0292.md) — Herbrand quotient of number-field units
- [NT-0293](proofs/NT-0293.md) — Shapiro's lemma in degree one
- [NT-0294](proofs/NT-0294.md) — Trace-zero truncated Witt vectors
- [NT-0295](proofs/NT-0295.md) — Artin–Schreier–Witt correspondence
- [NT-0296](proofs/NT-0296.md) — Restriction of microprimes
- [NT-0297](proofs/NT-0297.md) — Sum of microprime residue degrees
- [NT-0298](proofs/NT-0298.md) — Microprimes at the separable closure
- [NT-0299](proofs/NT-0299.md) — Decomposition groups of microprimes
- [NT-0300](proofs/NT-0300.md) — Dwork's norm formula
- [NT-0301](proofs/NT-0301.md) — Reciprocity for a pro-P degree map
- [NT-0302](proofs/NT-0302.md) — Microprime reciprocity and its norm compatibility
- [NT-0303](proofs/NT-0303.md) — Norms in the maximal exponent-n extension
- [NT-0304](proofs/NT-0304.md) — The abstract Hilbert symbol
- [NT-0305](proofs/NT-0305.md) — Rescaling a p-class-field degree map
- [NT-0306](proofs/NT-0306.md) — Completed class field theory
- [NT-0307](proofs/NT-0307.md) — Transfer values are conjugation invariant
- [NT-0308](proofs/NT-0308.md) — Tautological class field theory
- [NT-0309](proofs/NT-0309.md) — Fixed-point modulations
- [NT-0310](proofs/NT-0310.md) — Extending an orbit double functor
- [NT-0311](proofs/NT-0311.md) — The profinite abelianization modulation
- [NT-0312](proofs/NT-0312.md) — The modulation of universal norms
- [NT-0313](proofs/NT-0313.md) — Completion with respect to norm subgroups
- [NT-0314](proofs/NT-0314.md) — The degree modulation
- [NT-0315](proofs/NT-0315.md) — Frobenius of a maximal unramified cover
- [NT-0316](proofs/NT-0316.md) — Henselian valuations of modulations
- [NT-0317](proofs/NT-0317.md) — Reciprocity from a henselian modulation
- [NT-0318](proofs/NT-0318.md) — Bijectivity of finite reciprocity maps
- [NT-0319](proofs/NT-0319.md) — Universal norms and completed reciprocity
- [NT-0320](proofs/NT-0320.md) — Transitive finite G-sets are coset spaces
- [NT-0321](proofs/NT-0321.md) — Galois covers and stabilizer quotients
- [NT-0322](proofs/NT-0322.md) — The abelian category of modulations

<a id="book-neukirch_i_ii"></a>

## Neukirch · Algebraic Number Theory (I–II)

- [NT-0323](proofs/NT-0323.md) — Compact valuation rings
- [NT-0324](proofs/NT-0324.md) — The decomposition field
- [NT-0325](proofs/NT-0325.md) — Prime-degree solvable splitting
- [NT-0326](proofs/NT-0326.md) — Splitting in the normal closure
- [NT-0327](proofs/NT-0327.md) — Double cosets and primes
- [NT-0328](proofs/NT-0328.md) — Continuous powers of principal units
- [NT-0329](proofs/NT-0329.md) — Infinite degree of the algebraic closure
- [NT-0331](proofs/NT-0331.md) — Simultaneous approximation
- [NT-0332](proofs/NT-0332.md) — The complex absolute value
- [NT-0333](proofs/NT-0333.md) — The valuation ring of Witt vectors
- [NT-0334](proofs/NT-0334.md) — Local unit quotients and the conductor
- [NT-0335](proofs/NT-0335.md) — The normalization exact sequence
- [NT-0336](proofs/NT-0336.md) — Preparation over the p-adic integers
- [NT-0337](proofs/NT-0337.md) — Adic inverse limits
- [NT-0338](proofs/NT-0338.md) — Lifting a coprime factorization
- [NT-0339](proofs/NT-0339.md) — Infinite separable algebraic extensions are incomplete
- [NT-0340](proofs/NT-0340.md) — Classification of local fields
- [NT-0341](proofs/NT-0341.md) — Units and class numbers of orders

<a id="book-neukirch_v"></a>

## Neukirch · Algebraic Number Theory (V)

- [NT-0342](proofs/NT-0342.md) — Quaternion splitting and the norm conic
- [NT-0343](proofs/NT-0343.md) — The Artin–Schreier–Witt kernel
- [NT-0344](proofs/NT-0344.md) — Coordinate independence of the residue
- [NT-0345](proofs/NT-0345.md) — The residue formula for the characteristic-p symbol
- [NT-0346](proofs/NT-0346.md) — The logarithm of the multiplicative formal group
- [NT-0347](proofs/NT-0347.md) — Norm compatibility of local duality
- [NT-0348](proofs/NT-0348.md) — Descent of Witt characters
- [NT-0349](proofs/NT-0349.md) — Properties of the Witt norm-residue pairing
- [NT-0350](proofs/NT-0350.md) — Division and descent for Lubin–Tate series
- [NT-0351](proofs/NT-0351.md) — Interpolation in a Lubin–Tate division tower

<a id="book-neukirch_vi"></a>

## Neukirch · Algebraic Number Theory (VI)

- [NT-0352](proofs/NT-0352.md) — A positive representative prime to a prescribed ideal
- [NT-0353](proofs/NT-0353.md) — Profinite exponentiation
- [NT-0354](proofs/NT-0354.md) — Absolute norms under base change and relative norm
- [NT-0355](proofs/NT-0355.md) — The ideal attached to an idèle norm
- [NT-0356](proofs/NT-0356.md) — Frobenius elements generate the Galois group
- [NT-0357](proofs/NT-0357.md) — The narrow Hilbert-field gap in a real quadratic field
- [NT-0358](proofs/NT-0358.md) — Unit powers and complex phases in the norm-one idèles
- [NT-0359](proofs/NT-0359.md) — Only finitely many primes remain prime in a noncyclic extension
- [NT-0360](proofs/NT-0360.md) — Global abelian extensions generate the local abelian closure
- [NT-0361](proofs/NT-0361.md) — Signatures and the gap between the two Hilbert fields

<a id="book-neukirch_vii"></a>

## Neukirch · Algebraic Number Theory (VII)

- [NT-0362](proofs/NT-0362.md) — The forward difference of Bernoulli polynomials
- [NT-0363](proofs/NT-0363.md) — A change of variables in the Mellin transform
- [NT-0364](proofs/NT-0364.md) — Generalized Bernoulli polynomial expansion
- [NT-0365](proofs/NT-0365.md) — Möbius inversion for ideals
- [NT-0366](proofs/NT-0366.md) — Bézout coefficients for ideal numbers
- [NT-0367](proofs/NT-0367.md) — Chinese remainders for ideal-number congruences
- [NT-0368](proofs/NT-0368.md) — The weight-one-half transformation of the theta series
- [NT-0369](proofs/NT-0369.md) — Factorization of Gauss sums
- [NT-0370](proofs/NT-0370.md) — Trivial infinity type and the principal congruence subgroup
- [NT-0371](proofs/NT-0371.md) — Extending compatible local characters

<a id="book-panpan"></a>

## Pan & Pan · Foundations of Analytic Number Theory

- [NT-0372](proofs/NT-0372.md) — A fractional-part formula for the circle discrepancy
- [NT-0373](proofs/NT-0373.md) — Lower bounds for quadratic Dirichlet L-values
- [NT-0374](proofs/NT-0374.md) — Cancellation for an exponential of a logarithmic power
- [NT-0375](proofs/NT-0375.md) — A bounded error in even moments to the right of one
- [NT-0376](proofs/NT-0376.md) — The polynomial main term for the generalized divisor sum
- [NT-0377](proofs/NT-0377.md) — Perron inversion and the first divisor polynomials
- [NT-0378](proofs/NT-0378.md) — The circle remainder on a diagonal octant
- [NT-0379](proofs/NT-0379.md) — Smoothing the lattice count in a three-dimensional ball

<a id="book-rubin"></a>

## Rubin · Euler Systems

- [NT-0380](proofs/NT-0380.md) — Three consequences of coefficient exact sequences
- [NT-0381](proofs/NT-0381.md) — Unramified cohomology and Frobenius coinvariants
- [NT-0382](proofs/NT-0382.md) — The finite local condition modulo a lattice
- [NT-0383](proofs/NT-0383.md) — Relaxed Selmer classes descend to the unramified-outside extension
- [NT-0384](proofs/NT-0384.md) — Prime-to-p descent of the class-group description
- [NT-0385](proofs/NT-0385.md) — Kummer theory and the unit–class-group exact sequence
- [NT-0386](proofs/NT-0386.md) — Leopoldt and finiteness of the strict Selmer group
- [NT-0387](proofs/NT-0387.md) — A non-torsion Euler-system class bounds the Selmer group
- [NT-0388](proofs/NT-0388.md) — Global duality and the localization cokernel

<a id="book-silvermantate"></a>

## Silverman & Tate · Rational Points on Elliptic Curves

- [NT-0389](proofs/NT-0389.md) — Bounded rational height
- [NT-0390](proofs/NT-0390.md) — Symmetric addition formulas and height estimates
- [NT-0391](proofs/NT-0391.md) — Canonical height as a convergent limit
- [NT-0392](proofs/NT-0392.md) — Torsion coordinates on a cubic with a rational two-torsion point
- [NT-0393](proofs/NT-0393.md) — Torsion on the curve with prime coefficient
- [NT-0394](proofs/NT-0394.md) — Torsion classification for quartic twists
- [NT-0395](proofs/NT-0395.md) — Finiteness of bounded elliptic height
- [NT-0396](proofs/NT-0396.md) — Height under fixed translation
- [NT-0397](proofs/NT-0397.md) — Quadratic growth under doubling
- [NT-0398](proofs/NT-0398.md) — Counting a projective conic
- [NT-0399](proofs/NT-0399.md) — Torsion of sixth-power-free Mordell curves
- [NT-0400](proofs/NT-0400.md) — Torsion of fourth-power-free quartic twists
- [NT-0401](proofs/NT-0401.md) — Bounding integral points on a taxicab curve
- [NT-0402](proofs/NT-0402.md) — Arbitrarily many integral representations by two cubes
- [NT-0403](proofs/NT-0403.md) — A bound for a binary cubic equation
- [NT-0404](proofs/NT-0404.md) — Counting representations by two cubes
- [NT-0405](proofs/NT-0405.md) — Odd primes represented by two cubes
- [NT-0406](proofs/NT-0406.md) — Rational approximation with controlled denominator
- [NT-0407](proofs/NT-0407.md) — Rapid denominator growth of good approximations
- [NT-0408](proofs/NT-0408.md) — A commutative matrix centralizer
- [NT-0409](proofs/NT-0409.md) — Recovering an abelian law from an involutive operation
- [NT-0410](proofs/NT-0410.md) — The ninth point of a cubic grid
- [NT-0411](proofs/NT-0411.md) — Two and three torsion on a complex cubic
- [NT-0412](proofs/NT-0412.md) — Integral doubling and discriminant divisibility
- [NT-0413](proofs/NT-0413.md) — The filtration near the point at infinity
- [NT-0414](proofs/NT-0414.md) — Torsion kernels and invariant factors
- [NT-0415](proofs/NT-0415.md) — A polynomial identity and strong Nagell–Lutz
- [NT-0416](proofs/NT-0416.md) — A cubic curve with p plus one points
- [NT-0417](proofs/NT-0417.md) — Pairing quadratic characters
- [NT-0418](proofs/NT-0418.md) — Two-isogeny bounds for the curves y squared equals x cubed plus px
- [NT-0419](proofs/NT-0419.md) — Weak Mordell–Weil over the rationals
- [NT-0420](proofs/NT-0420.md) — Reduction of rational points modulo a good prime
- [NT-0421](proofs/NT-0421.md) — Counting Fermat curves over a finite field
- [NT-0422](proofs/NT-0422.md) — A congruent-number curve of rank zero
- [NT-0423](proofs/NT-0423.md) — Rank one for three families of congruent-number curves
- [NT-0424](proofs/NT-0424.md) — Finiteness of cubic-root approximations
- [NT-0425](proofs/NT-0425.md) — Many integral points by clearing duplication denominators
- [NT-0426](proofs/NT-0426.md) — Higher-power approximation and binomial equations
- [NT-0427](proofs/NT-0427.md) — Quadratic fields inside cyclotomic fields
- [NT-0428](proofs/NT-0428.md) — Abelian division fields for the curve with complex multiplication
- [NT-0429](proofs/NT-0429.md) — Integral torsion coordinates and the discriminant
- [NT-0430](proofs/NT-0430.md) — Realizing rational torsion groups
- [NT-0431](proofs/NT-0431.md) — Gauss counting for a projective cubic

<a id="book-murty"></a>

## Murty & Esmonde · Problems in Algebraic Number Theory

- [NT-9001](proofs/NT-9001.md) — Multiplicativity of ideal counting
- [NT-9002](proofs/NT-9002.md) — A sharp character-sum bound
- [NT-9003](proofs/NT-9003.md) — The permitted zero witness
- [NT-9004](proofs/NT-9004.md) — An integer never dividing its Mersenne value
- [NT-9005](proofs/NT-9005.md) — A unique largest denominator valuation
- [NT-9006](proofs/NT-9006.md) — Schur’s theorem on prime divisors of polynomial values
- [NT-9007](proofs/NT-9007.md) — Sophie Germain’s auxiliary prime argument
- [NT-9008](proofs/NT-9008.md) — A quartic equation and Fermat’s descent
- [NT-9009](proofs/NT-9009.md) — Separating the square factor in a sum of two squares
- [NT-9010](proofs/NT-9010.md) — Units of the Eisenstein integers
- [NT-9011](proofs/NT-9011.md) — The Eisenstein residue field at one minus rho
- [NT-9012](proofs/NT-9012.md) — Three cubes of Eisenstein units modulo nine
- [NT-9013](proofs/NT-9013.md) — Solving a Mordell equation in a quadratic ring
- [NT-9014](proofs/NT-9014.md) — Bounding norm-Euclidean quadratic orders
- [NT-9015](proofs/NT-9015.md) — Counting algebraic and transcendental numbers
- [NT-9016](proofs/NT-9016.md) — Rapid binary gaps and Roth approximation
- [NT-9017](proofs/NT-9017.md) — Clearing denominators of an algebraic number
- [NT-9018](proofs/NT-9018.md) — A factorial expansion is transcendental
- [NT-9019](proofs/NT-9019.md) — Integers in the quadratic field of square root minus five
- [NT-9020](proofs/NT-9020.md) — Products of integral bases
- [NT-9021](proofs/NT-9021.md) — Discriminants modulo four
- [NT-9022](proofs/NT-9022.md) — Discriminants of coprime composita
- [NT-9023](proofs/NT-9023.md) — An integral basis for a cubic field
- [NT-9024](proofs/NT-9024.md) — Ramification in a prime power cyclotomic field
- [NT-9025](proofs/NT-9025.md) — Relative discriminants in a tower
- [NT-9026](proofs/NT-9026.md) — The different of the Eisenstein quadratic field
- [NT-9027](proofs/NT-9027.md) — A Mordell equation and the class number
- [NT-9028](proofs/NT-9028.md) — An ideal class of prescribed odd order
- [NT-9029](proofs/NT-9029.md) — The class number of the field of discriminant minus nineteen
- [NT-9030](proofs/NT-9030.md) — Linear disjointness from coprime discriminants
- [NT-9031](proofs/NT-9031.md) — The class number of the field of discriminant minus twenty
- [NT-9032](proofs/NT-9032.md) — Large orders in an imaginary quadratic class group
- [NT-9033](proofs/NT-9033.md) — Quadratic residues in congruence classes
- [NT-9034](proofs/NT-9034.md) — Odd square classes modulo four times a prime
- [NT-9035](proofs/NT-9035.md) — The class number of the field of discriminant minus eleven
- [NT-9036](proofs/NT-9036.md) — The class number of the field of discriminant minus fifteen
- [NT-9037](proofs/NT-9037.md) — The class number of the field of discriminant minus thirty one
- [NT-9038](proofs/NT-9038.md) — A polynomial criterion for a unit
- [NT-9039](proofs/NT-9039.md) — Units and Pell solutions in a real quadratic field
- [NT-9040](proofs/NT-9040.md) — Finiteness of bounded algebraic integers
- [NT-9041](proofs/NT-9041.md) — A real quadratic class of exact even order
- [NT-9042](proofs/NT-9042.md) — The first case of Fermat for a regular prime
- [NT-9043](proofs/NT-9043.md) — The cubic residue exponent in the Eisenstein integers
- [NT-9044](proofs/NT-9044.md) — Infinitely many primes with two a nonresidue
