/-
  AutoPrize (autoprize.org), problem linux-rcu-sync-gp-state-hysteresis-safety
  Accepted 2026-12-30, proof id 59479, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : RcuSyncState) (op : RcuSyncOp) (h : ValidRcuSync s) : ValidRcuSync (stepRcuSync s op) := by
  simp only [ValidRcuSync] at h
  cases op <;> (try simp only [stepRcuSync]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRcuSync]); (repeat' apply And.intro) <;> first | omega | (simp_all; done) | grind [ValidRcuSync, rcuSyncIsIdle] | grind (splits := 20) [ValidRcuSync, Option.isSome, rcuSyncIsIdle]))
theorem run_ok (ops : List RcuSyncOp) : ∀ s, ValidRcuSync s → ValidRcuSync (runRcuSync s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRcuSync, initRcuSync, rcuSyncIsIdle]; done) | grind [ValidRcuSync, initRcuSync, rcuSyncIsIdle] | (simp [ValidRcuSync, initRcuSync, rcuSyncIsIdle]; omega))
  · grind [ValidRcuSync, stepRcuSync, rcuSyncIsIdle]
  · (simp_all [rcuSyncIsIdle, initRcuSync, stepRcuSync, runRcuSync, ValidRcuSync, rcuSyncWitnessTrace]; done)
  · (simp_all [rcuSyncIsIdle, initRcuSync, stepRcuSync, runRcuSync, ValidRcuSync, rcuSyncWitnessTrace]; done)
  · grind [ValidRcuSync, stepRcuSync, rcuSyncIsIdle]
  · grind [ValidRcuSync, stepRcuSync, rcuSyncIsIdle]
  · (simp_all [rcuSyncIsIdle, initRcuSync, stepRcuSync, runRcuSync, ValidRcuSync, rcuSyncWitnessTrace]; done)
  · (simp_all [rcuSyncIsIdle, initRcuSync, stepRcuSync, runRcuSync, ValidRcuSync, rcuSyncWitnessTrace]; done)
  · (simp_all [rcuSyncIsIdle, initRcuSync, stepRcuSync, runRcuSync, ValidRcuSync, rcuSyncWitnessTrace]; done)
  · (simp_all [rcuSyncIsIdle, initRcuSync, stepRcuSync, runRcuSync, ValidRcuSync, rcuSyncWitnessTrace]; done)
  · (simp_all [rcuSyncIsIdle, initRcuSync, stepRcuSync, runRcuSync, ValidRcuSync, rcuSyncWitnessTrace]; done)
  · (simp_all [rcuSyncIsIdle, initRcuSync, stepRcuSync, runRcuSync, ValidRcuSync, rcuSyncWitnessTrace]; done)
  · (simp_all [rcuSyncIsIdle, initRcuSync, stepRcuSync, runRcuSync, ValidRcuSync, rcuSyncWitnessTrace]; done)
  · (simp_all [rcuSyncIsIdle, initRcuSync, stepRcuSync, runRcuSync, ValidRcuSync, rcuSyncWitnessTrace]; done)
  · (simp_all [rcuSyncIsIdle, initRcuSync, stepRcuSync, runRcuSync, ValidRcuSync, rcuSyncWitnessTrace]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
