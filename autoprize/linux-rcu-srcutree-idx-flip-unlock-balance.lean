/-
  AutoPrize (autoprize.org), problem linux-rcu-srcutree-idx-flip-unlock-balance
  Accepted 2026-12-30, proof id 59464, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : SrcuTreeState) (op : SrcuTreeOp) (h : ValidSrcuTree s) : ValidSrcuTree (stepSrcuTree s op) := by
  simp only [ValidSrcuTree] at h
  cases op <;> (try simp only [stepSrcuTree]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSrcuTree]); (repeat' apply And.intro) <;> first | omega | (simp_all; done) | grind [ValidSrcuTree, inactiveReaders] | grind (splits := 20) [ValidSrcuTree, Option.isSome, inactiveReaders]))
theorem run_ok (ops : List SrcuTreeOp) : ∀ s, ValidSrcuTree s → ValidSrcuTree (runSrcuTree s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSrcuTree, initSrcuTree, inactiveReaders]; done) | grind [ValidSrcuTree, initSrcuTree, inactiveReaders] | (simp [ValidSrcuTree, initSrcuTree, inactiveReaders]; omega))
  · (simp_all [initSrcuTree, inactiveReaders, stepSrcuTree, runSrcuTree, ValidSrcuTree, srcuTreeWitnessTrace]; done)
  · (simp_all [initSrcuTree, inactiveReaders, stepSrcuTree, runSrcuTree, ValidSrcuTree, srcuTreeWitnessTrace]; done)
  · (simp_all [initSrcuTree, inactiveReaders, stepSrcuTree, runSrcuTree, ValidSrcuTree, srcuTreeWitnessTrace]; done)
  · (simp_all [initSrcuTree, inactiveReaders, stepSrcuTree, runSrcuTree, ValidSrcuTree, srcuTreeWitnessTrace]; done)
  · grind [ValidSrcuTree, stepSrcuTree, inactiveReaders]
  · grind [ValidSrcuTree, stepSrcuTree, inactiveReaders]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSrcuTree]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [inactiveReaders])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSrcuTree]) <;> (repeat' split) <;> first | rfl | grind [inactiveReaders]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSrcuTree]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [inactiveReaders])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSrcuTree]) <;> (repeat' split) <;> first | rfl | grind [inactiveReaders]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSrcuTree]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [inactiveReaders])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSrcuTree]) <;> (repeat' split) <;> first | rfl | grind [inactiveReaders]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSrcuTree]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [inactiveReaders])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSrcuTree]) <;> (repeat' split) <;> first | rfl | grind [inactiveReaders]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSrcuTree]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [inactiveReaders])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSrcuTree]) <;> (repeat' split) <;> first | rfl | grind [inactiveReaders]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSrcuTree]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [inactiveReaders])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSrcuTree]) <;> (repeat' split) <;> first | rfl | grind [inactiveReaders]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSrcuTree]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [inactiveReaders])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSrcuTree]) <;> (repeat' split) <;> first | rfl | grind [inactiveReaders]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSrcuTree]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [inactiveReaders])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSrcuTree]) <;> (repeat' split) <;> first | rfl | grind [inactiveReaders]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSrcuTree]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [inactiveReaders])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSrcuTree]) <;> (repeat' split) <;> first | rfl | grind [inactiveReaders]))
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
