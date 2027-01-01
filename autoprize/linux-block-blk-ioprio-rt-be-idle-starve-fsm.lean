/-
  AutoPrize (autoprize.org), problem linux-block-blk-ioprio-rt-be-idle-starve-fsm
  Accepted 2026-12-31, proof id 59680, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize

theorem step_ok (s : IoPrioState) (op : IoPrioOp) (h : ValidIoPrio s) : ValidIoPrio (stepIoPrio s op) := by
  simp only [ValidIoPrio] at h
  cases op <;> (try simp only [stepIoPrio]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidIoPrio]); (repeat' apply And.intro) <;> first | omega | grind [ValidIoPrio, IoPrioClass.toNat, clsOfNat, ioprioShiftBase, ioprioValue, ioprioClass, ioprioData, hasReqId] | grind (splits := 20) [ValidIoPrio, Option.isSome, IoPrioClass.toNat, clsOfNat, ioprioShiftBase, ioprioValue, ioprioClass, ioprioData, hasReqId, cases IoPrioClass] | (simp_all; done) | ((cases hq0 : s.lastDispatched) <;> simp_all [Option.isSome] <;> grind [ValidIoPrio, IoPrioClass.toNat, clsOfNat, ioprioShiftBase, ioprioValue, ioprioClass, ioprioData, hasReqId, cases IoPrioClass]) | ((cases hq0 : s.lastDispatched) <;> grind [ValidIoPrio, Option.isSome, IoPrioClass.toNat, clsOfNat, ioprioShiftBase, ioprioValue, ioprioClass, ioprioData, hasReqId, cases IoPrioClass]) | (simp_all [Option.isSome]; grind [IoPrioClass.toNat, clsOfNat, ioprioShiftBase, ioprioValue, ioprioClass, ioprioData, hasReqId]) | grind (splits := 25) (ematch := 10) [ValidIoPrio, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, IoPrioClass.toNat, clsOfNat, ioprioShiftBase, ioprioValue, ioprioClass, ioprioData, hasReqId, cases IoPrioClass]))
theorem run_ok (ops : List IoPrioOp) : ∀ s, ValidIoPrio s → ValidIoPrio (runIoPrio s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · refine run_ok _ _ ?_
    refine ⟨?_, Nat.zero_le _, ?_, ?_, ?_, rfl⟩
    · simp only [initIoPrio]; split
      · decide
      · rename_i c; simp at c; omega
    · intro r hr; simp [initIoPrio] at hr
    · intro r hr; simp [initIoPrio] at hr
    · intro r hr; simp [initIoPrio] at hr
  · grind [ValidIoPrio, stepIoPrio, IoPrioClass.toNat, clsOfNat, ioprioShiftBase, ioprioValue, ioprioClass, ioprioData, hasReqId]
  · (simp_all [IoPrioClass.toNat, clsOfNat, ioprioShiftBase, ioprioValue, ioprioClass, ioprioData, hasReqId, initIoPrio, stepIoPrio, runIoPrio, ValidIoPrio, ioprioWitnessTrace]; done)
  · grind [ValidIoPrio, stepIoPrio, IoPrioClass.toNat, clsOfNat, ioprioShiftBase, ioprioValue, ioprioClass, ioprioData, hasReqId]
  · ((try simp only [ValidIoPrio, stepIoPrio] at *); (repeat' split) <;> grind [Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, IoPrioClass.toNat, clsOfNat, ioprioShiftBase, ioprioValue, ioprioClass, ioprioData, hasReqId, cases IoPrioClass])
  · grind [ValidIoPrio, stepIoPrio, IoPrioClass.toNat, clsOfNat, ioprioShiftBase, ioprioValue, ioprioClass, ioprioData, hasReqId]
  · (simp_all [IoPrioClass.toNat, clsOfNat, ioprioShiftBase, ioprioValue, ioprioClass, ioprioData, hasReqId, initIoPrio, stepIoPrio, runIoPrio, ValidIoPrio, ioprioWitnessTrace]; done)
  · (simp_all [IoPrioClass.toNat, clsOfNat, ioprioShiftBase, ioprioValue, ioprioClass, ioprioData, hasReqId, initIoPrio, stepIoPrio, runIoPrio, ValidIoPrio, ioprioWitnessTrace]; done)
  · (simp_all [IoPrioClass.toNat, clsOfNat, ioprioShiftBase, ioprioValue, ioprioClass, ioprioData, hasReqId, initIoPrio, stepIoPrio, runIoPrio, ValidIoPrio, ioprioWitnessTrace]; done)
  · (simp_all [IoPrioClass.toNat, clsOfNat, ioprioShiftBase, ioprioValue, ioprioClass, ioprioData, hasReqId, initIoPrio, stepIoPrio, runIoPrio, ValidIoPrio, ioprioWitnessTrace]; done)
  · (simp_all [IoPrioClass.toNat, clsOfNat, ioprioShiftBase, ioprioValue, ioprioClass, ioprioData, hasReqId, initIoPrio, stepIoPrio, runIoPrio, ValidIoPrio, ioprioWitnessTrace]; done)
  · (simp_all [IoPrioClass.toNat, clsOfNat, ioprioShiftBase, ioprioValue, ioprioClass, ioprioData, hasReqId, initIoPrio, stepIoPrio, runIoPrio, ValidIoPrio, ioprioWitnessTrace]; done)
  · (simp_all [IoPrioClass.toNat, clsOfNat, ioprioShiftBase, ioprioValue, ioprioClass, ioprioData, hasReqId, initIoPrio, stepIoPrio, runIoPrio, ValidIoPrio, ioprioWitnessTrace]; done)
  · (simp_all [IoPrioClass.toNat, clsOfNat, ioprioShiftBase, ioprioValue, ioprioClass, ioprioData, hasReqId, initIoPrio, stepIoPrio, runIoPrio, ValidIoPrio, ioprioWitnessTrace]; done)
  · (simp_all [IoPrioClass.toNat, clsOfNat, ioprioShiftBase, ioprioValue, ioprioClass, ioprioData, hasReqId, initIoPrio, stepIoPrio, runIoPrio, ValidIoPrio, ioprioWitnessTrace]; done)
  · (simp_all [IoPrioClass.toNat, clsOfNat, ioprioShiftBase, ioprioValue, ioprioClass, ioprioData, hasReqId, initIoPrio, stepIoPrio, runIoPrio, ValidIoPrio, ioprioWitnessTrace]; done)
  · (simp_all [IoPrioClass.toNat, clsOfNat, ioprioShiftBase, ioprioValue, ioprioClass, ioprioData, hasReqId, initIoPrio, stepIoPrio, runIoPrio, ValidIoPrio, ioprioWitnessTrace]; done)
  · (simp_all [IoPrioClass.toNat, clsOfNat, ioprioShiftBase, ioprioValue, ioprioClass, ioprioData, hasReqId, initIoPrio, stepIoPrio, runIoPrio, ValidIoPrio, ioprioWitnessTrace]; done)
  · (simp_all [IoPrioClass.toNat, clsOfNat, ioprioShiftBase, ioprioValue, ioprioClass, ioprioData, hasReqId, initIoPrio, stepIoPrio, runIoPrio, ValidIoPrio, ioprioWitnessTrace]; done)
  · (simp_all [IoPrioClass.toNat, clsOfNat, ioprioShiftBase, ioprioValue, ioprioClass, ioprioData, hasReqId, initIoPrio, stepIoPrio, runIoPrio, ValidIoPrio, ioprioWitnessTrace]; done)
  · (simp_all [IoPrioClass.toNat, clsOfNat, ioprioShiftBase, ioprioValue, ioprioClass, ioprioData, hasReqId, initIoPrio, stepIoPrio, runIoPrio, ValidIoPrio, ioprioWitnessTrace]; done)
  · (simp_all [IoPrioClass.toNat, clsOfNat, ioprioShiftBase, ioprioValue, ioprioClass, ioprioData, hasReqId, initIoPrio, stepIoPrio, runIoPrio, ValidIoPrio, ioprioWitnessTrace]; done)
  · (simp_all [IoPrioClass.toNat, clsOfNat, ioprioShiftBase, ioprioValue, ioprioClass, ioprioData, hasReqId, initIoPrio, stepIoPrio, runIoPrio, ValidIoPrio, ioprioWitnessTrace]; done)
  · (simp_all [IoPrioClass.toNat, clsOfNat, ioprioShiftBase, ioprioValue, ioprioClass, ioprioData, hasReqId, initIoPrio, stepIoPrio, runIoPrio, ValidIoPrio, ioprioWitnessTrace]; done)
  · (simp_all [IoPrioClass.toNat, clsOfNat, ioprioShiftBase, ioprioValue, ioprioClass, ioprioData, hasReqId, initIoPrio, stepIoPrio, runIoPrio, ValidIoPrio, ioprioWitnessTrace]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
