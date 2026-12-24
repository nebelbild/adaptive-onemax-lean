import Lean
import Lean.Replay

/-! Kernel replay for the OneMax library. -/

open Lean

private def isLocalModule (n : Name) := (`OneMax).isPrefixOf n

private def paperResults : Array Name := #[
  `OneMax.Local.Online.local_complexity, `OneMax.Local.Online.vanishing_tolerance,
  `OneMax.Local.Online.local_exponent,
  `OneMax.Local.Panels.unique, `OneMax.Local.Online.single_panel,
  `OneMax.Local.Panels.endpoint, `OneMax.Local.Panels.vector_law,
  `OneMax.Local.Panels.block_arrival, `OneMax.Local.Panels.coin_rate,
  `OneMax.Local.Online.Batch.one_read_threshold, `OneMax.Local.Online.Batch.one_read_exponent,
  `OneMax.Local.Online.fixed_moves, `OneMax.Local.Online.no_feedback,
  `OneMax.Paper.answer_sequences, `OneMax.Local.variable_scales,
  `OneMax.Local.order_of_birth, `OneMax.Local.Online.Plays.replay,
  `OneMax.Local.Online.exact_queries, `OneMax.Local.Zero.exact_disclosures,
  `OneMax.Local.Zero.insufficient_disclosures,
  `OneMax.Paper.first_scored_hit, `OneMax.Paper.unbiased_hit, `OneMax.Paper.first_hit_exponent,
  `OneMax.Local.binary_weighing, `OneMax.Local.identification_exponent,
  `OneMax.Local.stopping_with_error,
  `OneMax.Local.Certificate.prescribed_masks,
  `OneMax.Local.Online.correspondence, `OneMax.Local.Online.with_memory,
  `OneMax.Local.Online.stateful_rates]

private def reportAxioms (env : Environment) : IO Unit := do
  for name in paperResults do
    let some idx := env.getModuleIdxFor? name
      | throw <| IO.userError s!"Missing theorem {name}"
    unless isLocalModule env.header.moduleNames[idx.toNat]! &&
        (env.toKernelEnv.find? name).any (fun ci => ci matches .thmInfo _) do
      throw <| IO.userError s!"Expected a local theorem at {name}"
    let deps := ((CollectAxioms.collect name).run env |>.run {}).2
    IO.println s!"{name} uses {deps.axioms}"

/-- Match a compiled recursive function to its logical definition in the same module. -/
private def isCompanion (ci : ConstantInfo) (data : ModuleData) : Bool := Id.run do
  let some name := Compiler.isUnsafeRecName? ci.name | return false
  return ci.isPartial && ci.isDefinition && data.constants.any fun logical =>
    logical.name == name && logical.isDefinition && !logical.isUnsafe && !logical.isPartial &&
    logical.levelParams == ci.levelParams && logical.type == ci.type

private def checkModule (mod : Name) (data : ModuleData) : IO Unit := do
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for ci in data.constants do
    if ci.isAxiom then throw <| IO.userError s!"Unexpected local postulate {ci.name}"
    if ci.isUnsafe || ci.isPartial then
      unless isCompanion ci data do
        throw <| IO.userError s!"Unexpected executable declaration {ci.name}"
      continue
    decls := decls.insert ci.name ci
  let base ← importModules data.imports {} (trustLevel := 0)
  for (name, _) in decls do
    if (base.toKernelEnv.find? name).isSome then
      throw <| IO.userError s!"Declaration already in base environment {name}"
  let checked ← Environment.replay decls base
  let mut deps : CollectAxioms.State := {}
  for (name, _) in decls do
    unless (checked.toKernelEnv.find? name).isSome do
      throw <| IO.userError s!"Not replayed {name}"
    deps := ((CollectAxioms.collect name).run checked |>.run deps).2
  for a in deps.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throw <| IO.userError s!"Unexpected dependency {a}"
  IO.println s!"{mod} checked {decls.size} declarations, axioms {deps.axioms}"

private def sourceModules : IO NameSet := do
  let mut names : NameSet := ({} : NameSet).insert `OneMax
  for file in ← System.FilePath.walkDir "OneMax" do
    if file.extension == some "lean" then
      names := names.insert ((file.withExtension "").components.foldl Name.str Name.anonymous)
  return names

/-- Separate processes bound memory use during replay. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if let [arg] := args then
    let name := arg.toName
    unless isLocalModule name do throw <| IO.userError "Not a project module"
    let (data, _) ← readModuleData (← findOLean name)
    return ← checkModule name data
  unless args.isEmpty do throw <| IO.userError "Expected zero or one argument"
  let env ← importModules #[{ module := `OneMax }] {}
  let mut pending ← sourceModules
  let mut verified : NameSet := {}
  let mut count := 0
  let lean ← IO.appPath
  for name in env.header.moduleNames, data in env.header.moduleData do
    if isLocalModule name then
      unless pending.contains name do throw <| IO.userError s!"Unexpected module {name}"
      for imp in data.imports do
        if isLocalModule imp.module && !verified.contains imp.module then
          throw <| IO.userError s!"Unchecked dependency {imp.module}"
      let out ← IO.Process.output {
        cmd := lean.toString, args := #["-DwarningAsError=true", "--run", "Audit.lean", name.toString] }
      IO.print out.stdout
      unless out.exitCode == 0 && out.stderr.isEmpty do
        throw <| IO.userError s!"Replay failed for {name} {out.stderr}"
      count := count + (data.constants.filter fun c => !c.isPartial && !c.isUnsafe).size
      verified := verified.insert name
      pending := pending.erase name
  for name in pending do throw <| IO.userError s!"Missing import {name}"
  reportAxioms env
  IO.println s!"Kernel replay checked {count} local declarations"
