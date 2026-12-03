# Pro-P reciprocity statement objects

Source: Neukirch, Algebraic Number Theory, IV.5 Exercise 2 (p. 298), and the Frobenius-norm construction in IV.5 Definition 5.2 / Theorem 5.6. The exercise text is also in NTbenchmark_medium.tex at commit 21f1a31.

The group is profinite and pro-P, and the action on the commutative coefficient group is continuous for its discrete topology. Fixed groups and every finite relative norm are constructed from the actual action. The Henselian valuation image conditions are those in the exercise. Indexed valuations are tied to the base valuation by v_H(a)^f_H = v_k(N_H/k(a)); none is independently selectable without this normalization. Unit cohomology vanishing is written as the two usual cyclic norm/coboundary conditions.

The target asks for the unique homomorphism on H that kills L and has the Frobenius-norm values. Since the codomain is abelian, this is equivalent to a homomorphism from (H/L)^ab. Merely asking for some homomorphism would incorrectly admit the trivial homomorphism without constructing reciprocity.

For a Frobenius lift st, its fixed field is taken inside the compositum of L with the maximal unramified extension, so the subgroup defining it is the closure of <st> together with L intersect ker(d). Its valuation normalization is v_S(pi)^f_S = d(st). For P containing all primes this is the usual prime element condition. For a proper P, a positive Frobenius degree may have a prime-to-P integer factor; the element in the norm must carry that factor. For example, for Z_2 and st=3, the closure of <3> is all Z_2, and pi must have valuation 3 rather than 1.

Only definitions and well-definedness are in Common. The existence, independence of choices, multiplicativity and uniqueness of reciprocity remain in the benchmark target. Review should inspect both the pro-P normalization and its correspondence with the book construction; compilation alone does not establish semantic equivalence.
