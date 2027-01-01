/-
  AutoPrize (autoprize.org), problem linux-drivers-mmc-core-claim-owner-retune-fsm
  Accepted 2026-12-30, proof id 59530, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : MmcHostState) (op : MmcOp) (h : ValidMmcHost s) : ValidMmcHost (stepMmcHost s op) := by
  simp only [ValidMmcHost] at h
  cases op <;> (try simp only [stepMmcHost]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMmcHost]); (repeat' apply And.intro) <;> first | omega | grind [ValidMmcHost] | grind (splits := 20) [ValidMmcHost, Option.isSome] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List MmcOp) : ∀ s, ValidMmcHost s → ValidMmcHost (runMmcHost s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidMmcHost (initMmcHost ) := by
  first | (simp [ValidMmcHost, initMmcHost]; done) | grind [ValidMmcHost, initMmcHost] | (simp [ValidMmcHost, initMmcHost]; omega)
theorem reach_ok  (ops : List MmcOp) : ValidMmcHost (runMmcHost (initMmcHost ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runMmcHost (initMmcHost ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMmcHost, initMmcHost]; done) | grind [ValidMmcHost, initMmcHost] | (simp [ValidMmcHost, initMmcHost]; omega))
  · grind [ValidMmcHost, stepMmcHost]
  · grind [ValidMmcHost, stepMmcHost]
  · grind [ValidMmcHost, stepMmcHost]
  · grind [ValidMmcHost, stepMmcHost]
  · grind [ValidMmcHost, stepMmcHost]
  · grind [ValidMmcHost, stepMmcHost]
  · (simp_all [initMmcHost, stepMmcHost, runMmcHost, ValidMmcHost, mmcWitnessTrace]; done)
  · (simp_all [initMmcHost, stepMmcHost, runMmcHost, ValidMmcHost, mmcWitnessTrace]; done)
  · (simp_all [initMmcHost, stepMmcHost, runMmcHost, ValidMmcHost, mmcWitnessTrace]; done)
  · (simp_all [initMmcHost, stepMmcHost, runMmcHost, ValidMmcHost, mmcWitnessTrace]; done)
  · (simp_all [initMmcHost, stepMmcHost, runMmcHost, ValidMmcHost, mmcWitnessTrace]; done)
  · (simp_all [initMmcHost, stepMmcHost, runMmcHost, ValidMmcHost, mmcWitnessTrace]; done)
  · grind [ValidMmcHost, stepMmcHost]
  · grind [ValidMmcHost, stepMmcHost]
  · grind [ValidMmcHost, stepMmcHost]
  · (simp_all [initMmcHost, stepMmcHost, runMmcHost, ValidMmcHost, mmcWitnessTrace]; done)
  · (simp_all [initMmcHost, stepMmcHost, runMmcHost, ValidMmcHost, mmcWitnessTrace]; done)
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
  · decide +kernel
