/-
Build tooling only. Adapted from kolodziejek/lattice-growth-lean
scripts/Audit.lean (2c1e4ccb), Apache-2.0. Here the roots come from all
KSZ sources, including modules outside the historical report.
-/
import Lean

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (exports, names) := args.partition (·.startsWith "@")
  if names.isEmpty then throw <| IO.userError "No module roots supplied"
  let roots := names.toArray.map fun n => ({ module := n.toName } : Import)
  let env ← Lean.importModules roots {} (level := .private)
  let modules := env.header.moduleNames
  for mod in roots do
    unless modules.contains mod.module do
      throw <| IO.userError s!"Cannot find {mod.module}"
  for entry in exports do
    let [owner, decl] := (entry.drop 1).toString.splitOn "="
      | throw <| IO.userError s!"Bad export record: {entry}"
    let some idx := env.getModuleIdxFor? decl.toName
      | throw <| IO.userError s!"Missing export: {decl}"
    unless modules[idx]! == owner.toName do
      throw <| IO.userError s!"{decl} is declared in {modules[idx]!}, expected {owner}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut todo : Array Name := #[]
  for (decl, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? decl | continue
    if (`KSZ).isPrefixOf modules[idx]! then todo := todo.push decl
  let count := todo.size
  if count == 0 then throw <| IO.userError "No KSZ declarations were audited"
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let decl := todo.back!
    todo := todo.pop
    if seen.contains decl then continue
    seen := seen.insert decl
    let some info := env.checked.get.find? decl
      | throw <| IO.userError s!"Cannot inspect {decl}"
    if let .axiomInfo _ := info then
      unless allowed.contains decl do
        throw <| IO.userError s!"Unapproved axiom {decl} in library closure"
    for dep in info.getUsedConstantsAsSet do
      if !seen.contains dep then todo := todo.push dep
  IO.println s!"Audited {count} KSZ declarations in the closure of {roots.size} roots and {exports.length} recorded exports."
