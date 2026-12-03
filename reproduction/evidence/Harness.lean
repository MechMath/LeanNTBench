import Lean

/- Both forms accept exactly one parsed Lean term. A proof cannot escape its
   original hole by closing parentheses or injecting a top-level command. -/
open Lean Elab Term Tactic

private def readProof (n : Nat) : TermElabM Syntax := do
  let path := s!"Proofs/{n}.lean"
  let text ← IO.FS.readFile path
  match Parser.runParserCategory (← getEnv) `term text path with
  | .error error => throwError "{error}"
  | .ok term => return term

syntax (name := ntbenchHole) "ntbench_hole" num : term

@[term_elab ntbenchHole] def elabNTBenchHole : TermElab := fun stx expectedType? => do
  let proof ← readProof (Syntax.isNatLit? stx[1]).get!
  elabTerm proof expectedType?

elab "ntbench_hole" n:num : tactic => do
  let proof : TSyntax `term := ⟨← readProof n.getNat⟩
  evalTactic (← `(tactic| exact $proof))
