# NT-0063: zero leading coefficient and the source limit conclusion

Source: Apostol, Introduction to Analytic Number Theory (1976), printed
pp. 104–105, Chapter 4, standing hypotheses (51)–(52) and Exercise 28.
The primary scan is `apostol-full.pdf`, PDF indices 115–116.
NTbenchmark_hard.tex, entry 4.28, transcribes both inequalities and the
explicit conclusion alpha = beta = a.

The original Lean target used `A ~[atTop] (fun x => acoef*x)` for the final
conclusion. Mathlib's equivalence to zero means eventual equality to zero
(`isEquivalent_zero_iff_eventually_zero`). Neither the standing assumptions
nor the exercise require acoef to be nonzero.

Take a(1)=1 and a(n)=0 otherwise, acoef=0, bcoef=1. Then A(x)=1 for x>=1,
and the convolution sum is floor(x). Its error from x is bounded, hence
is o(x/log x). A(x)/x tends to zero, but A(x) is not eventually zero.
The prime-number-theorem hypothesis is unrelated to this choice of a and
does not eliminate the example. The accompanying Mathlib-only Lean file
checks nonnegativity, the convolution identity, the complete little-o
hypothesis, the failure of the old asymptotic conclusion, and the ratio limit.
It is audit evidence, not a solution of Exercise 28.

The repaired target retains both source inequalities and all hypotheses,
and states alpha=acoef, beta=acoef and Tendsto (A(x)/x) acoef. This follows
the source's explicit limit argument without adding positivity or excluding
acoef=0. For nonzero acoef it also recovers the source's subsequent shorthand
A(x)~acoef*x. The word “i.e.” in that shorthand overlooks the zero case;
we encode the immediately preceding explicit conclusion instead.

No public foundation addition is needed. The repaired statement retains
its intended proof hole and awaits review and a full proof.
