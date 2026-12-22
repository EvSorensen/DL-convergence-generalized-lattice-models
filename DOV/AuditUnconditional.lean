/- Verify the exact exports and walk their complete declaration dependencies. -/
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
  (`KPZIdentification.Frozen.Roots.IsDLLawIffEqDovFieldLaw, `KPZIdentification.isDLLaw_iff_eq_dovFieldLaw),
  (`KPZDirectedLandscape.KPZFixedPoint.Representation.FiniteWedgeCdf,
    `KPZDirectedLandscape.KPZFixedPoint.tendsto_packedCdf_mqrCdf),
  (`KSZUnconditional.Coordinates, `KSZ.Unconditional.landscape_field),
  (`KSZUnconditional.Composition, `KSZ.Unconditional.composition),
  (`KSZUnconditional.Field, `KSZ.Unconditional.transfer_criterion),
  (`KSZUnconditional.Reference, `KSZ.Unconditional.exponential_convergence),
  (`KSZUnconditional.Reduction, `KSZ.Unconditional.reduction),
  (`KSZUnconditional.Distribution, `KSZ.Unconditional.Particles.distribution),
  (`KSZUnconditional.Identification, `KSZ.Unconditional.criterion),
  (`KSZUnconditional.Conclusion, `KSZ.Unconditional.particle_limit),
  (`KSZUnconditional.Conclusion, `KSZ.Unconditional.exponential_limit),
  (`KSZUnconditional.Conclusion, `KSZ.Unconditional.theorem_1_1)
]

private def required : Array Name := #[
  `KSZ.Work.DOV.source,
  `KPZIdentification.isDLLaw_iff_eq_dovFieldLaw,
  `KPZDirectedLandscape.KPZFixedPoint.tendsto_packedCdf_mqrCdf,
  `KSZ.Unconditional.exponential_convergence,
  `KSZ.Unconditional.reduction
]

private def audit (env : Environment) (work : Array Name) (start : NameSet) : IO NameSet := do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut todo := work
  let mut seen := start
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
  return seen

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← Lean.importModules #[{ module := `KSZUnconditional }] {} (level := .private)
  let modules := env.header.moduleNames
  for (owner, decl) in expected do
    let some idx := env.getModuleIdxFor? decl
      | throw <| IO.userError s!"Missing export {decl}"
    unless modules[idx]! == owner do
      throw <| IO.userError s!"{decl} is declared in {modules[idx]!}, expected {owner}"
  -- Check reachability from the theorem before expanding the audit to
  -- the other local declarations. Merely importing a proof is insufficient.
  let used ← audit env #[`KSZ.Unconditional.theorem_1_1] {}
  for decl in required do
    unless used.contains decl do
      throw <| IO.userError s!"Theorem 1.1 did not use {decl}"
  let mut todo : Array Name := #[]
  for (decl, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? decl | continue
    if (`KSZDOV).isPrefixOf modules[idx]! || (`KSZUnconditional).isPrefixOf modules[idx]! then
      todo := todo.push decl
  let count := todo.size
  if count == 0 then throw <| IO.userError "No integration declarations found"
  let _ ← audit env todo used
  IO.println s!"Checked {expected.size} exports and audited {count} integration declarations transitively."
