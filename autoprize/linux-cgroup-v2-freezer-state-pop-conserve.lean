/-
  AutoPrize (autoprize.org), problem linux-cgroup-v2-freezer-state-pop-conserve
  Accepted 2026-12-30, proof id 59518, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : CgrpFreezerState) (op : CgrpFreezerOp) (h : ValidCgrpFreezer s) : ValidCgrpFreezer (stepCgrpFreezer s op) := by
  simp only [ValidCgrpFreezer] at h
  cases op <;> (try simp only [stepCgrpFreezer]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidCgrpFreezer]); (repeat' apply And.intro) <;> first | omega | grind [ValidCgrpFreezer, isFreezing, recomputeFrozen] | grind (splits := 20) [ValidCgrpFreezer, Option.isSome, isFreezing, recomputeFrozen] | (simp_all; done) | (simp_all [Option.isSome]; grind [isFreezing, recomputeFrozen])))
theorem run_ok (ops : List CgrpFreezerOp) : ∀ s, ValidCgrpFreezer s → ValidCgrpFreezer (runCgrpFreezer s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidCgrpFreezer (initCgrpFreezer ) := by
  first | (simp [ValidCgrpFreezer, initCgrpFreezer, isFreezing, recomputeFrozen]; done) | grind [ValidCgrpFreezer, initCgrpFreezer, isFreezing, recomputeFrozen] | (simp [ValidCgrpFreezer, initCgrpFreezer, isFreezing, recomputeFrozen]; omega)
theorem reach_ok  (ops : List CgrpFreezerOp) : ValidCgrpFreezer (runCgrpFreezer (initCgrpFreezer ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runCgrpFreezer (initCgrpFreezer ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidCgrpFreezer, initCgrpFreezer, isFreezing, recomputeFrozen]; done) | grind [ValidCgrpFreezer, initCgrpFreezer, isFreezing, recomputeFrozen] | (simp [ValidCgrpFreezer, initCgrpFreezer, isFreezing, recomputeFrozen]; omega))
  · (simp_all [initCgrpFreezer, isFreezing, recomputeFrozen, stepCgrpFreezer, runCgrpFreezer, ValidCgrpFreezer, cgrpFreezerWitnessTrace]; done)
  · grind [ValidCgrpFreezer, stepCgrpFreezer, isFreezing, recomputeFrozen]
  · grind [ValidCgrpFreezer, stepCgrpFreezer, isFreezing, recomputeFrozen]
  · (simp_all [initCgrpFreezer, isFreezing, recomputeFrozen, stepCgrpFreezer, runCgrpFreezer, ValidCgrpFreezer, cgrpFreezerWitnessTrace]; done)
  · (simp_all [initCgrpFreezer, isFreezing, recomputeFrozen, stepCgrpFreezer, runCgrpFreezer, ValidCgrpFreezer, cgrpFreezerWitnessTrace]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCgrpFreezer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isFreezing, recomputeFrozen])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCgrpFreezer]) <;> (repeat' split) <;> first | rfl | grind [isFreezing, recomputeFrozen]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCgrpFreezer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isFreezing, recomputeFrozen])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCgrpFreezer]) <;> (repeat' split) <;> first | rfl | grind [isFreezing, recomputeFrozen]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCgrpFreezer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isFreezing, recomputeFrozen])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCgrpFreezer]) <;> (repeat' split) <;> first | rfl | grind [isFreezing, recomputeFrozen]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCgrpFreezer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isFreezing, recomputeFrozen])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCgrpFreezer]) <;> (repeat' split) <;> first | rfl | grind [isFreezing, recomputeFrozen]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCgrpFreezer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isFreezing, recomputeFrozen])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCgrpFreezer]) <;> (repeat' split) <;> first | rfl | grind [isFreezing, recomputeFrozen]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCgrpFreezer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isFreezing, recomputeFrozen])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCgrpFreezer]) <;> (repeat' split) <;> first | rfl | grind [isFreezing, recomputeFrozen]))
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
