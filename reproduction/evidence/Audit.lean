import Lean
import Lean.Replay
import Lean.Util.CollectAxioms

/- This process never elaborates submitted source or loads submitted executable
   extensions. It imports data with loadExts=false, then replays declarations in
   a clean kernel environment and compares the original types and definitions. -/
open Lean

private def axioms (env : Environment) (name : Name) : Array Name :=
  ((CollectAxioms.collect name).run env).run {} |>.2.axioms

private def allowedAxiom (n : Name) : Bool :=
  n == `propext || n == `Classical.choice || n == `Quot.sound

private def equivalent (env : Environment) (a b : Expr) : Bool :=
  match Kernel.isDefEq env {} a b with
  | .ok result => result
  | .error _ => false

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let opts := ({} : Options).set `maxRecDepth (10000 : Nat)
  -- Read only local declaration data, not executable extensions. Import the
  -- large shared dependency environment exactly once. Both artifacts are Main
  -- so private and automatically generated instance names remain identical.
  let (expectedData, expectedRegion) ← readModuleData "/harness/expected/Main.olean"
  let (actualData, actualRegion) ← readModuleData "/work/Main.olean"
  if expectedData.isModule || actualData.isModule then
    throw <| IO.userError "the proof-slot protocol requires a non-module root"
  unless expectedData.imports == actualData.imports do
    throw <| IO.userError "submission changed the trusted import closure"
  let base ← importModules expectedData.imports opts (loadExts := false)
  let mut originals : Std.HashMap Name ConstantInfo := {}
  for ci in expectedData.constants do
    if base.contains ci.name || originals.contains ci.name then
      throw <| IO.userError s!"duplicate original declaration: {ci.name}"
    originals := originals.insert ci.name ci
  let mut additions : Std.HashMap Name ConstantInfo := {}
  for ci in actualData.constants do
    let n := ci.name
    if base.contains n || additions.contains n then
      throw <| IO.userError s!"duplicate submission declaration: {n}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"unsafe or partial submission declaration: {n}"
    if let .axiomInfo _ := ci then
      throw <| IO.userError s!"new axiom: {n}"
    additions := additions.insert n ci
  let replayed ← base.replay additions
  let mut checked : Array Json := #[]
  for (n, ci) in originals do
      let name := n
      let some submitted := replayed.find? name
        | throw <| IO.userError s!"missing original declaration: {name}"
      unless ci.levelParams == submitted.levelParams &&
          equivalent replayed ci.type submitted.type do
        throw <| IO.userError s!"changed original type: {name}"
      -- Preserve all original data definitions that did not themselves contain
      -- a construction hole. Proof bodies may differ, but their types may not.
      if let .defnInfo original := ci then
        unless original.value.hasSorry do
          let some value := submitted.value?
            | throw <| IO.userError s!"missing definition body: {name}"
          unless equivalent replayed original.value value do
            throw <| IO.userError s!"changed original definition: {name}"
      if let .opaqueInfo original := ci then
        unless original.value.hasSorry do
          let some value := submitted.value?
            | throw <| IO.userError s!"missing opaque definition body: {name}"
          unless equivalent replayed original.value value do
            throw <| IO.userError s!"changed original opaque definition: {name}"
      checked := checked.push (toJson name.toString)
  unless !checked.isEmpty do
    throw <| IO.userError "no original declarations were audited"
  let mut used : Array Name := #[]
  for (n, _) in additions do
    for ax in axioms replayed n do
      unless allowedAxiom ax do
        throw <| IO.userError s!"forbidden transitive axiom in {n}: {ax}"
      unless used.contains ax do used := used.push ax
  IO.println <| "NTBENCH_AUDIT " ++ (Json.mkObj [
    ("passed", toJson true),
    ("kernel_replay", toJson true),
    ("checked_declarations", toJson checked),
    ("axioms", toJson (used.map Name.toString))]).compress
  Runtime.forget (expectedRegion, actualRegion)
  return 0
