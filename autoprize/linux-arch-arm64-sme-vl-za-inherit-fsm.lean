/-
  AutoPrize (autoprize.org), problem linux-arch-arm64-sme-vl-za-inherit-fsm
  Accepted 2026-12-30, proof id 59452, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : SmeState) (op : SmeOp) (h : ValidSme s) : ValidSme (stepSme s op) := by
  simp only [ValidSme] at h
  cases op <;> (try simp only [stepSme]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSme]); (repeat' apply And.intro) <;> first | omega | (simp_all; done) | grind [ValidSme, isValidVl, align16Floor] | grind (splits := 20) [ValidSme, Option.isSome, isValidVl, align16Floor]))
theorem run_ok (ops : List SmeOp) : ∀ s, ValidSme s → ValidSme (runSme s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSme, initSme, isValidVl, align16Floor]; done) | grind [ValidSme, initSme, isValidVl, align16Floor] | (simp [ValidSme, initSme, isValidVl, align16Floor]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSme]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isValidVl, align16Floor])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSme]) <;> (repeat' split) <;> first | rfl | grind [isValidVl, align16Floor]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSme]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isValidVl, align16Floor])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSme]) <;> (repeat' split) <;> first | rfl | grind [isValidVl, align16Floor]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSme]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isValidVl, align16Floor])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSme]) <;> (repeat' split) <;> first | rfl | grind [isValidVl, align16Floor]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSme]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isValidVl, align16Floor])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSme]) <;> (repeat' split) <;> first | rfl | grind [isValidVl, align16Floor]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSme]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isValidVl, align16Floor])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSme]) <;> (repeat' split) <;> first | rfl | grind [isValidVl, align16Floor]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSme]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isValidVl, align16Floor])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSme]) <;> (repeat' split) <;> first | rfl | grind [isValidVl, align16Floor]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSme]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isValidVl, align16Floor])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSme]) <;> (repeat' split) <;> first | rfl | grind [isValidVl, align16Floor]))
  · grind [ValidSme, stepSme, isValidVl, align16Floor]
  · grind [ValidSme, stepSme, isValidVl, align16Floor]
  · grind [ValidSme, stepSme, isValidVl, align16Floor]
  · grind [ValidSme, stepSme, isValidVl, align16Floor]
  · rfl
  · rfl
  · rfl
  · rfl
  · (simp_all [isValidVl, align16Floor, initSme, stepSme, runSme, ValidSme, smeWitnessTrace]; done)
  · (simp_all [isValidVl, align16Floor, initSme, stepSme, runSme, ValidSme, smeWitnessTrace]; done)
  · (simp_all [isValidVl, align16Floor, initSme, stepSme, runSme, ValidSme, smeWitnessTrace]; done)
  · (simp_all [isValidVl, align16Floor, initSme, stepSme, runSme, ValidSme, smeWitnessTrace]; done)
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
