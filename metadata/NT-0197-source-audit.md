# NT-0197: regular maps before additivity

Source: Silverman, The Arithmetic of Elliptic Curves, second edition,
III.4, Theorem 4.8, printed p.71 (PDF index 91 in the checked original).
The preceding discussion defines isogenies as morphisms fixing the origin;
the theorem proves they preserve addition, including the constant zero map.

The old input `Isog.toHom` was already an AddMonoidHom, so the target was
its built-in map_add property. The replacement `RegularCurveMap` contains
an arbitrary function on actual geometric points and local presentations
by homogeneous polynomial forms over the base field. Each presentation
holds on a homogeneous basic-open neighborhood of its point, is nonzero
on the target cubic, and agrees as a projective point. There is no
additivity, finite-kernel, or degree hypothesis. The sole additional map
condition is that it fixes the origin, exactly as in the book.

Local homogeneous coordinate formulas describe regular maps of the smooth
projective Weierstrass cubics. This is a concrete coordinate presentation;
no formal equivalence with Mathlib scheme morphisms is claimed here.
The target is stated on all points over the actual algebraic closure.

Validation: independent Common build; strict Lean 4.29.1 compilation with
exactly one intended target hole. No completed proof is claimed.
