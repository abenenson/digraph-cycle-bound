import DigraphCycleBound.ConcentrationWitness
import DigraphCycleBound.MajorityInterval
import DigraphCycleBound.MatchingHoles
import DigraphCycleBound.Obstruction
import DigraphCycleBound.OneArcSharpness
import DigraphCycleBound.PengWuSum
import DigraphCycleBound.Tuning
import DigraphCycleBound.TwoCycles
import Lean.Elab.Command
import Lean.Util.CollectAxioms
/-! For the proof in Section 8 and Appendix H, check the axiom dependencies of all declarations
in the 55 library modules, including those outside the public interface. Read VERIFICATION.md
next for the independent checks. -/

/- This file deliberately uses ordinary imports outside the module system.
   The audit needs private declarations as well as the exported interface. -/
open Lean

run_cmd do
  let env ← getEnv
  let mut modules := 0
  let mut sawPrivate := false
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if modName.getRoot == `DigraphCycleBound then
      modules := modules + 1
      for info in data.constants do
        if modName == `DigraphCycleBound.Geometry && isPrivateName info.name &&
            (info.name matches .str _ "boxes") then
          sawPrivate := true
        for ax in ← collectAxioms info.name do
          unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
            throwError "{modName}.{info.name} depends on forbidden axiom {ax}"
  unless modules == 55 do
    throwError "expected 55 library modules, found {modules}"
  unless sawPrivate do
    throwError "private declaration Geometry.boxes missing from the audit"
