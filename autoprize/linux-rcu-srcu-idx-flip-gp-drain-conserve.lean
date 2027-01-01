/-
  AutoPrize (autoprize.org), problem linux-rcu-srcu-idx-flip-gp-drain-conserve
  Accepted 2026-12-30, proof id 59569, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : SrcuState) (op : SrcuOp) (h : ValidSrcu s) : ValidSrcu (stepSrcu s op) := by
  simp only [ValidSrcu] at h
  cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSrcu]); (repeat' apply And.intro) <;> first | omega | grind [ValidSrcu, drainingReaders] | grind (splits := 20) [ValidSrcu, Option.isSome, drainingReaders] | (simp_all; done) | (simp_all [Option.isSome]; grind [drainingReaders])))
theorem run_ok (ops : List SrcuOp) : ∀ s, ValidSrcu s → ValidSrcu (runSrcu s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidSrcu (initSrcu ) := by
  first | (simp [ValidSrcu, initSrcu, drainingReaders]; done) | grind [ValidSrcu, initSrcu, drainingReaders] | (simp [ValidSrcu, initSrcu, drainingReaders]; omega)
theorem reach_ok  (ops : List SrcuOp) : ValidSrcu (runSrcu (initSrcu ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runSrcu (initSrcu ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSrcu, initSrcu, drainingReaders]; done) | grind [ValidSrcu, initSrcu, drainingReaders] | (simp [ValidSrcu, initSrcu, drainingReaders]; omega))
  · grind [ValidSrcu, stepSrcu, drainingReaders]
  · grind [ValidSrcu, stepSrcu, drainingReaders]
  · grind [ValidSrcu, stepSrcu, drainingReaders]
  · grind [ValidSrcu, stepSrcu, drainingReaders]
  · (simp_all [initSrcu, drainingReaders, stepSrcu, runSrcu, ValidSrcu, srcuWitnessTrace]; done)
  · (simp_all [initSrcu, drainingReaders, stepSrcu, runSrcu, ValidSrcu, srcuWitnessTrace]; done)
  · (simp_all [initSrcu, drainingReaders, stepSrcu, runSrcu, ValidSrcu, srcuWitnessTrace]; done)
  · (simp_all [initSrcu, drainingReaders, stepSrcu, runSrcu, ValidSrcu, srcuWitnessTrace]; done)
  · (simp_all [initSrcu, drainingReaders, stepSrcu, runSrcu, ValidSrcu, srcuWitnessTrace]; done)
  · grind [ValidSrcu, stepSrcu, drainingReaders]
  · (simp_all [initSrcu, drainingReaders, stepSrcu, runSrcu, ValidSrcu, srcuWitnessTrace]; done)
  · (simp_all [initSrcu, drainingReaders, stepSrcu, runSrcu, ValidSrcu, srcuWitnessTrace]; done)
  · (simp_all [initSrcu, drainingReaders, stepSrcu, runSrcu, ValidSrcu, srcuWitnessTrace]; done)
  · (simp_all [initSrcu, drainingReaders, stepSrcu, runSrcu, ValidSrcu, srcuWitnessTrace]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [drainingReaders])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | rfl | grind [drainingReaders]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [drainingReaders])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | rfl | grind [drainingReaders]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [drainingReaders])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | rfl | grind [drainingReaders]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [drainingReaders])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | rfl | grind [drainingReaders]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [drainingReaders])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | rfl | grind [drainingReaders]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [drainingReaders])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | rfl | grind [drainingReaders]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [drainingReaders])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | rfl | grind [drainingReaders]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [drainingReaders])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | rfl | grind [drainingReaders]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [drainingReaders])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | rfl | grind [drainingReaders]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [drainingReaders])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | rfl | grind [drainingReaders]))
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
