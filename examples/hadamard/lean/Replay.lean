import Lean.Replay

/-!
# Optional independent kernel replay

Run `lake env lean --run Replay.lean` after `lake build`.
Load the external dependencies into a fresh environment and submit all local
mathematical declarations to the Lean kernel again, without running their tactics.
-/

open Lean

/-- Replay declarations in dependency order. In Lean 4.20 the elaborator's
lookup table can miss freshly generated constructors. For the postponed
constructor and recursor checks, read the kernel environment directly. -/
private def replayLibrary (base : Environment) (decls : Std.HashMap Name ConstantInfo) :
    IO Kernel.Environment := do
  let names := decls.fold (fun acc n _ => acc.insert n) ({} : NameSet)
  let start : Environment.Replay.State := {env := base, remaining := names}
  let (_, result) ← StateRefT'.run (s := start) do
    ReaderT.run (r := {newConstants := decls}) do
      Environment.Replay.replayConstants names
  unless result.pending.isEmpty && result.remaining.isEmpty do
    throw <| IO.userError "Kernel replay did not finish"
  let kernel := result.env.toKernelEnv
  for (n, info) in decls do
    let some checked := kernel.find? n | throw <| IO.userError s!"Missing declaration {n}"
    match info, checked with
    | .ctorInfo a, .ctorInfo b =>
      unless a == b do throw <| IO.userError s!"Constructor mismatch {n}"
    | .recInfo a, .recInfo b =>
      unless a == b do throw <| IO.userError s!"Recursor mismatch {n}"
    | .ctorInfo _, _ | .recInfo _, _ => throw <| IO.userError s!"Wrong declaration kind {n}"
    | _, _ => pure ()
  return kernel

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let root := `HadamardQuasipoly
  let mut todo := [root]
  let mut seen : NameSet := {}
  let mut external : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut proofs := 0
  let mut modules := 0
  repeat
    let mod :: rest := todo | break
    todo := rest
    if seen.contains mod then continue
    seen := seen.insert mod
    unless root.isPrefixOf mod do
      external := external.push {module := mod}
      continue
    modules := modules + 1
    let (data, _) ← readModuleData (← findOLean mod)
    for i in data.imports do
      todo := i.module :: todo
    for c in data.constants do
      if c.isUnsafe || c.isPartial then continue
      if c matches .axiomInfo _ then throw <| IO.userError s!"Local axiom {c.name}"
      if c matches .thmInfo _ then proofs := proofs + 1
      decls := decls.insert c.name c

  let target := `HadamardQuasipoly.Paper.main
  unless decls.contains target do throw <| IO.userError "Missing main theorem"
  let base ← importModules external {} (trustLevel := 0) (loadExts := false)
  for n in base.header.moduleNames do
    if root.isPrefixOf n then throw <| IO.userError s!"Unexpected project import {n}"
  let checked ← replayLibrary base decls
  unless (checked.find? target).isSome do throw <| IO.userError "Main theorem was not replayed"
  IO.println s!"Kernel replay passed for {modules} modules, including {proofs} theorems."
