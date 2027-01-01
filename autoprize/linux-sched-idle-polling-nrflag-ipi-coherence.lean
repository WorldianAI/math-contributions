/-
  AutoPrize (autoprize.org), problem linux-sched-idle-polling-nrflag-ipi-coherence
  Accepted 2026-12-30, proof id 59577, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : IdleState) (op : IdleOp) (h : ValidIdle s) : ValidIdle (stepIdle s op) := by
  simp only [ValidIdle] at h
  cases op <;> (try simp only [stepIdle]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidIdle]); (repeat' apply And.intro) <;> first | omega | grind [ValidIdle, isDeepCstate] | grind (splits := 20) [ValidIdle, Option.isSome, isDeepCstate, cases IdlePhase] | (simp_all; done) | (simp_all [Option.isSome]; grind [isDeepCstate])))
theorem run_ok (ops : List IdleOp) : ∀ s, ValidIdle s → ValidIdle (runIdle s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidIdle (initIdle ) := by
  first | (simp [ValidIdle, initIdle, isDeepCstate]; done) | grind [ValidIdle, initIdle, isDeepCstate] | (simp [ValidIdle, initIdle, isDeepCstate]; omega)
theorem reach_ok  (ops : List IdleOp) : ValidIdle (runIdle (initIdle ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runIdle (initIdle ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidIdle, initIdle, isDeepCstate]; done) | grind [ValidIdle, initIdle, isDeepCstate] | (simp [ValidIdle, initIdle, isDeepCstate]; omega))
  · (simp_all [initIdle, isDeepCstate, stepIdle, runIdle, ValidIdle, idleWitnessTrace]; done)
  · (simp_all [initIdle, isDeepCstate, stepIdle, runIdle, ValidIdle, idleWitnessTrace]; done)
  · (simp_all [initIdle, isDeepCstate, stepIdle, runIdle, ValidIdle, idleWitnessTrace]; done)
  · (simp_all [initIdle, isDeepCstate, stepIdle, runIdle, ValidIdle, idleWitnessTrace]; done)
  · (simp_all [initIdle, isDeepCstate, stepIdle, runIdle, ValidIdle, idleWitnessTrace]; done)
  · (simp_all [initIdle, isDeepCstate, stepIdle, runIdle, ValidIdle, idleWitnessTrace]; done)
  · (simp_all [initIdle, isDeepCstate, stepIdle, runIdle, ValidIdle, idleWitnessTrace]; done)
  · (simp_all [initIdle, isDeepCstate, stepIdle, runIdle, ValidIdle, idleWitnessTrace]; done)
  · (simp_all [initIdle, isDeepCstate, stepIdle, runIdle, ValidIdle, idleWitnessTrace]; done)
  · (simp_all [initIdle, isDeepCstate, stepIdle, runIdle, ValidIdle, idleWitnessTrace]; done)
  · (simp_all [initIdle, isDeepCstate, stepIdle, runIdle, ValidIdle, idleWitnessTrace]; done)
  · (simp_all [initIdle, isDeepCstate, stepIdle, runIdle, ValidIdle, idleWitnessTrace]; done)
  · grind [ValidIdle, stepIdle, isDeepCstate]
  · grind [ValidIdle, stepIdle, isDeepCstate]
  · grind [ValidIdle, stepIdle, isDeepCstate]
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
  · decide +kernel
  · decide +kernel
