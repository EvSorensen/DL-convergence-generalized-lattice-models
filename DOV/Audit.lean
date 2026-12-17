/-
A standalone audit for the integration, adapted from ../scripts/Audit.lean.
The existing KSZ audit seeds declarations by module prefix, so it cannot
be used unchanged to certify declarations in the separate KSZDOV package.
-/
import Lean

open Lean

private def expected : Array (Name × Name) := #[
  (`KSZDOV.Transport, `KSZ.Work.DOV.native_unique),
  (`KSZDOV.Symmetry, `KSZ.Work.DOV.symmetries),
  (`KSZDOV.Witness, `KSZ.Work.DOV.witness),
  (`KSZDOV.Bound, `KSZ.Work.DOV.native_bound),
  (`KSZDOV.Source, `KSZ.Work.DOV.sheet_spec),
  (`KSZDOV.Source, `KSZ.Work.DOV.field_spec),
  (`KSZDOV.Source, `KSZ.Work.DOV.landscape_eq),
  (`KSZDOV.Source, `KSZ.Work.DOV.source),
  (`KSZDOV.Theorem, `KSZ.Work.DOV.theorem_1_1)
]

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← Lean.importModules #[{ module := `KSZDOV.Theorem }] {} (level := .private)
  let modules := env.header.moduleNames
  for (owner, decl) in expected do
    let some idx := env.getModuleIdxFor? decl
      | throw <| IO.userError s!"Missing export {decl}"
    unless modules[idx]! == owner do
      throw <| IO.userError s!"{decl} is declared in {modules[idx]!}, expected {owner}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut todo : Array Name := #[]
  for (decl, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? decl | continue
    if (`KSZDOV).isPrefixOf modules[idx]! then todo := todo.push decl
  let count := todo.size
  if count == 0 then throw <| IO.userError "No integration declarations found"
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
        throw <| IO.userError s!"Unapproved axiom {decl} in the integration"
    for dep in info.getUsedConstantsAsSet do
      if !seen.contains dep then todo := todo.push dep
  IO.println s!"Checked {expected.size} exports and audited {count} KSZDOV declarations transitively."
