# Chebotarev proof support

These modules are a proof-only port of Chris Birkbeck and collaborators'
`chebotarev-density` project, development commit
`8575c9df1ae0a61120ab5c964c7911414254bec7`:

https://github.com/CBirkbeck/chebotarev-density

The upstream project is licensed under Apache License 2.0; see `LICENSE` in
this directory. This copy targets Lean 4.29.1 and the mathlib revision pinned
by LeanNTBench. It changes imports, names and proofs affected by API changes,
and locally proves upstream mathlib additions needed by the density theorem.
It is a separate Lean library used only by reference solutions. Benchmark
statements in `Bench/` do not import it.
