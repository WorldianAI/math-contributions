/-
  AutoPrize (autoprize.org), problem linux-security-landlock-layer-stack-mono-fsm
  Accepted 2026-12-30, proof id 59582, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : LandlockState) (op : LandlockOp) (h : ValidLandlock s) : ValidLandlock (stepLandlock s op) := by
  simp only [ValidLandlock] at h
  cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidLandlock]); (repeat' apply And.intro) <;> first | omega | grind [ValidLandlock, fullMask, interMask, layerMask, subMask, subMaskBool, evalLayers] | grind (splits := 20) [ValidLandlock, Option.isSome, fullMask, interMask, layerMask, subMask, subMaskBool, evalLayers] | (simp_all; done) | (simp_all [Option.isSome]; grind [fullMask, interMask, layerMask, subMask, subMaskBool, evalLayers])))
theorem run_ok (ops : List LandlockOp) : ∀ s, ValidLandlock s → ValidLandlock (runLandlock s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) : ValidLandlock (initLandlock cap) := by
  first | (simp [ValidLandlock, initLandlock, fullMask, interMask, layerMask, subMask, subMaskBool, evalLayers]; done) | grind [ValidLandlock, initLandlock, fullMask, interMask, layerMask, subMask, subMaskBool, evalLayers] | (simp [ValidLandlock, initLandlock, fullMask, interMask, layerMask, subMask, subMaskBool, evalLayers]; omega)
theorem reach_ok (cap : Nat) (ops : List LandlockOp) : ValidLandlock (runLandlock (initLandlock cap) ops) := run_ok ops _ (init_ok cap)
grind_pattern reach_ok => runLandlock (initLandlock cap) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidLandlock, initLandlock, fullMask, interMask, layerMask, subMask, subMaskBool, evalLayers]; done) | grind [ValidLandlock, initLandlock, fullMask, interMask, layerMask, subMask, subMaskBool, evalLayers] | (simp [ValidLandlock, initLandlock, fullMask, interMask, layerMask, subMask, subMaskBool, evalLayers]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runLandlock, fullMask, interMask, layerMask, subMask, subMaskBool, evalLayers]
       | cons op t ih =>
         simp only [runLandlock] at *
         have h1 := ih (stepLandlock s op)
         cases op <;> simp only [stepLandlock] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLandlock, fullMask, interMask, layerMask, subMask, subMaskBool, evalLayers])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runLandlock, fullMask, interMask, layerMask, subMask, subMaskBool, evalLayers]
       | cons op t ih =>
         simp only [runLandlock] at *
         have h1 := ih (stepLandlock s op)
         cases op <;> simp only [stepLandlock] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLandlock, fullMask, interMask, layerMask, subMask, subMaskBool, evalLayers])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runLandlock, fullMask, interMask, layerMask, subMask, subMaskBool, evalLayers]
       | cons op t ih =>
         simp only [runLandlock] at *
         have h1 := ih (stepLandlock s op)
         cases op <;> simp only [stepLandlock] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLandlock, fullMask, interMask, layerMask, subMask, subMaskBool, evalLayers])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runLandlock, fullMask, interMask, layerMask, subMask, subMaskBool, evalLayers]
       | cons op t ih =>
         simp only [runLandlock] at *
         have h1 := ih (stepLandlock s op)
         cases op <;> simp only [stepLandlock] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLandlock, fullMask, interMask, layerMask, subMask, subMaskBool, evalLayers])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runLandlock, fullMask, interMask, layerMask, subMask, subMaskBool, evalLayers]
       | cons op t ih =>
         simp only [runLandlock] at *
         have h1 := ih (stepLandlock s op)
         cases op <;> simp only [stepLandlock] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLandlock, fullMask, interMask, layerMask, subMask, subMaskBool, evalLayers])
  · grind [ValidLandlock, stepLandlock, fullMask, interMask, layerMask, subMask, subMaskBool, evalLayers]
  · grind [ValidLandlock, stepLandlock, fullMask, interMask, layerMask, subMask, subMaskBool, evalLayers]
  · grind [ValidLandlock, stepLandlock, fullMask, interMask, layerMask, subMask, subMaskBool, evalLayers]
  · grind [ValidLandlock, stepLandlock, fullMask, interMask, layerMask, subMask, subMaskBool, evalLayers]
  · (rename_i s x ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runLandlock, fullMask, interMask, layerMask, subMask, subMaskBool, evalLayers]
       | cons op t ih =>
         simp only [runLandlock] at *
         have h1 := ih (stepLandlock s op)
         cases op <;> simp only [stepLandlock] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLandlock, fullMask, interMask, layerMask, subMask, subMaskBool, evalLayers])
  · (simp_all [fullMask, interMask, layerMask, subMask, subMaskBool, evalLayers, initLandlock, stepLandlock, runLandlock, ValidLandlock, landlockWitnessTrace]; done)
  · (simp_all [fullMask, interMask, layerMask, subMask, subMaskBool, evalLayers, initLandlock, stepLandlock, runLandlock, ValidLandlock, landlockWitnessTrace]; done)
  · (simp_all [fullMask, interMask, layerMask, subMask, subMaskBool, evalLayers, initLandlock, stepLandlock, runLandlock, ValidLandlock, landlockWitnessTrace]; done)
  · (simp_all [fullMask, interMask, layerMask, subMask, subMaskBool, evalLayers, initLandlock, stepLandlock, runLandlock, ValidLandlock, landlockWitnessTrace]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
