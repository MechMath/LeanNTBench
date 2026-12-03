# FLT first-case proof support

The seven upstream Lean files in this directory were copied from
`leanprover-community/flt-regular` commit `56161b6` (Lean 4.29.0), and their
internal imports were changed to `solutions.ProofSupport.FltRegular.*`.
The upstream project is distributed under Apache 2.0; see `LICENSE` here.

`ClassNumberTransport.lean` is local proof support. It transfers the class
number of an arbitrary `p`-th cyclotomic extension to the canonical
`CyclotomicField p ℚ`, then applies the upstream regular-prime definition.

Only the import closure of `FltRegular.CaseI.Statement` is included. The
second-case proof and small-prime corollaries are not needed for NT-9042.
