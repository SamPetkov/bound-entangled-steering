import LHSBounds
import Extendibility
import LinearShrinking
import UPBFamily
import ConcreteSteeringAndFaces
import ConcreteExtendibility
import NoisyIcoBridge
import BoundEntangledSteering
import Lean.Util.FoldConsts

/-!
# Independent Kernel Constant-Closure Audit (`Closure.lean`)

Author: Samuil Petkov.
Adapted from Lucas Huff's MIT-licensed `Closure.lean` pattern (`hexagon:2612.02235v1`)
and applied across all libraries of `BoundEntangledSteering`. Traverses all types and
proof bodies directly in the kernel environment, failing closed if any unsafe constant
or any axiom outside `[propext, Classical.choice, Quot.sound]` is encountered.
-/

open Lean

set_option maxHeartbeats 400000000 in
run_cmd do
  let env ← getEnv
  let kernel := env.checked.get
  let mut roots : Array Name := #[]
  let mut todo : List Name := []
  let mods := env.header.moduleNames
  for target in [
    `LHSBounds, `Extendibility, `LinearShrinking, `UPBFamily,
    `ConcreteSteeringAndFaces, `ConcreteExtendibility, `NoisyIcoBridge
  ] do
    let mut count := 0
    for i in [:mods.size] do
      if mods[i]! == target then
        let names := env.header.moduleData[i]!.constNames
        count := count + names.size
        roots := roots ++ names
    if count == 0 then throwError "Missing module {target}"
    logInfo m!"Module {target} has {count} constants"
  for n in roots do
    todo := n :: todo
  let mut seen : NameSet := {}
  let mut axs : NameSet := {}
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some info := kernel.find? n | throwError "Missing declaration {n}"
    if info.isUnsafe then throwError "Unsafe dependency {n}"
    if let .axiomInfo _ := info then
      if !([ `propext, `Classical.choice, `Quot.sound ].contains n) then
        throwError "Unexpected axiom {n}"
      axs := axs.insert n
    for dep in info.getUsedConstantsAsSet do
      if !seen.contains dep then todo := dep :: todo
  logInfo m!"Checked {roots.size} roots and a closure of {seen.toArray.size} constants"
  logInfo m!"Transitive axioms {axs.toArray.qsort Name.lt}"
  if axs.toArray.size > 3 then throwError "Review changed axiom list"
