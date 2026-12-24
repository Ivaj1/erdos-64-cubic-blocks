import Lean
open Lean

def project : Array Name :=
  #[`Lift, `Bands, `Packing, `Detours, `Travel, `Padding, `Reach, `Cuts, `Growth, `Scale, `Coins, `Fork, `Barrier]

def deps : Array Name :=
  #[`Std, `Mathlib.Data.Finset.Card, `Mathlib.Data.Finset.Prod,
    `Mathlib.Data.Finset.Range, `Mathlib.Analysis.SpecialFunctions.Log.Base,
    `Mathlib.Tactic.NormNum, `Mathlib.Tactic.Linarith, `Mathlib.Tactic.Ring,
    `Mathlib.Tactic.Positivity, `Mathlib.Tactic.Push]

/-- Reload an environment containing only the external dependencies, replay
each project declaration through the kernel and inspect the resulting proofs. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let start ← importModules (deps.map fun n => { module := n }) {}
  let full ← importModules #[{module := `Barrier}] {}
  let mut localDecls : Std.HashMap Name ConstantInfo := {}
  let mut theorems : Array Name := #[]
  let mut skipped := 0
  for n in project do
    if start.header.moduleNames.contains n then
      throw <| IO.userError s!"Unexpected project module in base: {n}"
    let some i := full.header.moduleNames.idxOf? n
      | throw <| IO.userError s!"Missing module: {n}"
    let decls := full.header.moduleData[i]!.constants
    for ci in decls do
      if ci.isAxiom then throw <| IO.userError s!"Local axiom: {ci.name}"
      let thm := match ci with | .thmInfo _ => true | _ => false
      if thm then theorems := theorems.push ci.name
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped + 1
        IO.println s!"Skipping compiler-generated entry: {ci.name}"
        if thm || !ci.name.toString.endsWith "._unsafe_rec" then
          throw <| IO.userError s!"Unsafe or partial declaration: {ci.name}"
      if (start.find? ci.name).isSome then
        throw <| IO.userError s!"Already present in base: {ci.name}"
      localDecls := localDecls.insert ci.name ci
  IO.println s!"Project modules: {project.size}. Local declarations: {localDecls.size}."
  IO.println s!"Theorems (including generated ones): {theorems.size}. Unsafe/partial skipped: {skipped}."
  let checked ← start.replay localDecls
  for n in theorems do
    if (checked.find? n).isNone then throw <| IO.userError s!"Unreplayed theorem: {n}"
  let audit : CollectAxioms.M Unit := theorems.forM CollectAxioms.collect
  let (_, s) := (audit.run checked).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  IO.println s!"Transitive axiom set: {s.axioms}"
  for n in s.axioms do
    unless allowed.contains n do throw <| IO.userError s!"Unexpected dependency: {n}"
  unless theorems.contains `EG.mixed_power && theorems.contains `Rail.reached_power &&
         theorems.contains `Rail.polynomial && theorems.contains `Rail.phase_bound &&
         theorems.contains `Seam.polynomial && theorems.contains `Seam.join &&
         theorems.contains `Barrier.order do
    throw <| IO.userError "Missing main statements"
  IO.println "Kernel replay and axiom audit passed."
