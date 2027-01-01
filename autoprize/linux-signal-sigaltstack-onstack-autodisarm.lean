/-
  AutoPrize (autoprize.org), problem linux-signal-sigaltstack-onstack-autodisarm
  Accepted 2026-12-30, proof id 59584, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : SigStkState) (op : SigStkOp) (h : ValidSigStk s) : ValidSigStk (stepSigStk s op) := by
  simp only [ValidSigStk] at h
  cases op <;> (try simp only [stepSigStk]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSigStk]); (repeat' apply And.intro) <;> first | omega | grind [ValidSigStk, MINSIGSTKSZ, inRange, FramesOnAltOk, disarmedAlt, ValidAlt] | grind (splits := 20) [ValidSigStk, Option.isSome, MINSIGSTKSZ, inRange, FramesOnAltOk, disarmedAlt, ValidAlt] | (simp_all; done) | (simp_all [Option.isSome]; grind [MINSIGSTKSZ, inRange, FramesOnAltOk, disarmedAlt, ValidAlt])))
theorem run_ok (ops : List SigStkOp) : ∀ s, ValidSigStk s → ValidSigStk (runSigStk s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (initSp : Nat) : ValidSigStk (initSigStk initSp) := by
  first | (simp [ValidSigStk, initSigStk, MINSIGSTKSZ, inRange, FramesOnAltOk, disarmedAlt, ValidAlt]; done) | grind [ValidSigStk, initSigStk, MINSIGSTKSZ, inRange, FramesOnAltOk, disarmedAlt, ValidAlt] | (simp [ValidSigStk, initSigStk, MINSIGSTKSZ, inRange, FramesOnAltOk, disarmedAlt, ValidAlt]; omega)
theorem reach_ok (initSp : Nat) (ops : List SigStkOp) : ValidSigStk (runSigStk (initSigStk initSp) ops) := run_ok ops _ (init_ok initSp)
grind_pattern reach_ok => runSigStk (initSigStk initSp) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSigStk, initSigStk, MINSIGSTKSZ, inRange, FramesOnAltOk, disarmedAlt, ValidAlt]; done) | grind [ValidSigStk, initSigStk, MINSIGSTKSZ, inRange, FramesOnAltOk, disarmedAlt, ValidAlt] | (simp [ValidSigStk, initSigStk, MINSIGSTKSZ, inRange, FramesOnAltOk, disarmedAlt, ValidAlt]; omega))
  · (simp_all [MINSIGSTKSZ, inRange, FramesOnAltOk, disarmedAlt, initSigStk, stepSigStk, runSigStk, ValidAlt, ValidSigStk, sigStkWitnessTrace]; done)
  · (simp_all [MINSIGSTKSZ, inRange, FramesOnAltOk, disarmedAlt, initSigStk, stepSigStk, runSigStk, ValidAlt, ValidSigStk, sigStkWitnessTrace]; done)
  · (simp_all [MINSIGSTKSZ, inRange, FramesOnAltOk, disarmedAlt, initSigStk, stepSigStk, runSigStk, ValidAlt, ValidSigStk, sigStkWitnessTrace]; done)
  · (simp_all [MINSIGSTKSZ, inRange, FramesOnAltOk, disarmedAlt, initSigStk, stepSigStk, runSigStk, ValidAlt, ValidSigStk, sigStkWitnessTrace]; done)
  · grind [ValidSigStk, stepSigStk, MINSIGSTKSZ, inRange, FramesOnAltOk, disarmedAlt, ValidAlt]
  · grind [ValidSigStk, stepSigStk, MINSIGSTKSZ, inRange, FramesOnAltOk, disarmedAlt, ValidAlt]
  · grind [ValidSigStk, stepSigStk, MINSIGSTKSZ, inRange, FramesOnAltOk, disarmedAlt, ValidAlt]
  · grind [ValidSigStk, stepSigStk, MINSIGSTKSZ, inRange, FramesOnAltOk, disarmedAlt, ValidAlt]
  · grind [ValidSigStk, stepSigStk, MINSIGSTKSZ, inRange, FramesOnAltOk, disarmedAlt, ValidAlt]
  · grind [ValidSigStk, stepSigStk, MINSIGSTKSZ, inRange, FramesOnAltOk, disarmedAlt, ValidAlt]
  · grind [ValidSigStk, stepSigStk, MINSIGSTKSZ, inRange, FramesOnAltOk, disarmedAlt, ValidAlt]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSigStk]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [MINSIGSTKSZ, inRange, FramesOnAltOk, disarmedAlt, ValidAlt])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSigStk]) <;> (repeat' split) <;> first | rfl | grind [MINSIGSTKSZ, inRange, FramesOnAltOk, disarmedAlt, ValidAlt]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSigStk]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [MINSIGSTKSZ, inRange, FramesOnAltOk, disarmedAlt, ValidAlt])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSigStk]) <;> (repeat' split) <;> first | rfl | grind [MINSIGSTKSZ, inRange, FramesOnAltOk, disarmedAlt, ValidAlt]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSigStk]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [MINSIGSTKSZ, inRange, FramesOnAltOk, disarmedAlt, ValidAlt])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSigStk]) <;> (repeat' split) <;> first | rfl | grind [MINSIGSTKSZ, inRange, FramesOnAltOk, disarmedAlt, ValidAlt]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSigStk]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [MINSIGSTKSZ, inRange, FramesOnAltOk, disarmedAlt, ValidAlt])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSigStk]) <;> (repeat' split) <;> first | rfl | grind [MINSIGSTKSZ, inRange, FramesOnAltOk, disarmedAlt, ValidAlt]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
