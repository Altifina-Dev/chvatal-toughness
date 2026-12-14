import Chvatal
import V49Final
import Lean.Environment
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-!
Check all project modules including the thirteen numerical parts.
The dependency traversal starts from the four numerical theorems.
-/

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let parts := #[`V49Part1,`V49Part2,`V49Part3,`V49Part4,`V49Trees,`V49Fast,`V49Ten,`V49Roots,`V49Private,`V49Switch,`V49Supply,`V49Collector,`V49Final]
  let mut modules : Nat := 0
  let mut decls : Nat := 0
  let mut theorems : Nat := 0
  let mut bodies : Nat := 0
  let mut skipped : Nat := 0
  for mod in env.header.moduleNames, md in env.header.moduleData do
    if parts.contains mod || (`Chvatal).isPrefixOf mod then
      modules := modules + 1
      for ci in md.constants do
        decls := decls + 1
        if let .axiomInfo _ := ci then
          throwError "Unexpected project axiom {ci.name}"
        for ax in ← collectAxioms ci.name do
          unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
            throwError "Unexpected axiom {ax} in {ci.name}"
        if ci.isUnsafe || ci.isPartial then
          if let .thmInfo _ := ci then throwError "Unsafe theorem entry {ci.name}"
          logInfo m!"Skipping compiler helper {ci.name}"
          skipped := skipped + 1
          continue
        if let some body := ci.value? (allowOpaque := true) then
          let .ok ty := Kernel.check env {} body | throwError "Body check failed for {ci.name}"
          unless Kernel.isDefEqGuarded env {} ty ci.type do
            throwError "Wrong body type for {ci.name}"
          bodies := bodies + 1
          if let .thmInfo _ := ci then theorems := theorems + 1
        else if let .thmInfo _ := ci then
          throwError "No proof body for {ci.name}"
  unless modules == 471 && theorems > 0 do
    throwError "Expected 471 modules and their theorems"
  logInfo m!"Audited {decls} entries in {modules} modules. Rechecked {bodies} bodies including {theorems} theorem entries. Skipped {skipped} helpers."
  let mut todo := [`Chvatal.V49.theorem_1_2, `Chvatal.V49.hamilton_connected_10_52, `Chvatal.V49.real_10_52, `Chvatal.V49.cycle_10_52]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.toKernelEnv.find? n | throwError "Unknown declaration {n}"
    if ci.isUnsafe || ci.isPartial then
      throwError "Unsafe or partial dependency {n}"
    if let .axiomInfo _ := ci then
      unless #[`propext, `Classical.choice, `Quot.sound].contains n do
        throwError "Unexpected axiom {n}"
    for dep in ci.getUsedConstantsAsSet do
      if !seen.contains dep then todo := dep :: todo
  logInfo m!"The four numerical theorems together reach {seen.toList.length} safe total declarations."

#print axioms Chvatal.V49.theorem_1_2
#print axioms Chvatal.V49.hamilton_connected_10_52
#print axioms Chvatal.V49.real_10_52
#print axioms Chvatal.V49.cycle_10_52
#print Chvatal.Tough
#print Chvatal.V49.HamiltonConnected
#print Chvatal.V49.Works
#print Chvatal.V49.Theorem_1_2
#check @Chvatal.V49.theorem_1_2
#check @Chvatal.V49.hamilton_connected_10_52
#check @Chvatal.V49.real_10_52
#check @Chvatal.V49.cycle_10_52
