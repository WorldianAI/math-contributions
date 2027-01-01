/-
  AutoPrize (autoprize.org), problem linux-arch-x86-tsc-sync-warp-latch-fsm
  Accepted 2026-12-30, proof id 59483, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : TscSyncState) (op : TscSyncOp) (h : ValidTscSync s) : ValidTscSync (stepTscSync s op) := by
  simp only [ValidTscSync] at h
  cases op <;> (try simp only [stepTscSync]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidTscSync]); (repeat' apply And.intro) <;> first | omega | grind [ValidTscSync] | grind (splits := 20) [ValidTscSync, Option.isSome] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List TscSyncOp) : ∀ s, ValidTscSync s → ValidTscSync (runTscSync s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (n : Nat) : ValidTscSync (initTscSync n) := by
  first | (simp [ValidTscSync, initTscSync]; done) | grind [ValidTscSync, initTscSync] | (simp [ValidTscSync, initTscSync]; omega)
theorem reach_ok (n : Nat) (ops : List TscSyncOp) : ValidTscSync (runTscSync (initTscSync n) ops) := run_ok ops _ (init_ok n)
grind_pattern reach_ok => runTscSync (initTscSync n) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTscSync, initTscSync]; done) | grind [ValidTscSync, initTscSync] | (simp [ValidTscSync, initTscSync]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTscSync]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTscSync]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | (simp_all [runTscSync]; done)
       | cons op t ih =>
         simp only [runTscSync] at *
         apply ih <;> (cases op <;> (try simp only [stepTscSync]) <;> (repeat' split) <;> first | assumption | omega | (simp_all; done) | grind [ValidTscSync, Option.isSome]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTscSync]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTscSync]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTscSync]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTscSync]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTscSync]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTscSync]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTscSync]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTscSync]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTscSync]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTscSync]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTscSync]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTscSync]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTscSync]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTscSync]) <;> (repeat' split) <;> first | rfl | grind []))
  · (simp_all [initTscSync, stepTscSync, runTscSync, ValidTscSync, tscSyncWitnessTrace]; done)
  · (simp_all [initTscSync, stepTscSync, runTscSync, ValidTscSync, tscSyncWitnessTrace]; done)
  · (simp_all [initTscSync, stepTscSync, runTscSync, ValidTscSync, tscSyncWitnessTrace]; done)
  · grind [ValidTscSync, stepTscSync]
  · (simp_all [initTscSync, stepTscSync, runTscSync, ValidTscSync, tscSyncWitnessTrace]; done)
  · (simp_all [initTscSync, stepTscSync, runTscSync, ValidTscSync, tscSyncWitnessTrace]; done)
  · (simp_all [initTscSync, stepTscSync, runTscSync, ValidTscSync, tscSyncWitnessTrace]; done)
  · grind [ValidTscSync, stepTscSync]
  · grind [ValidTscSync, stepTscSync]
  · grind [ValidTscSync, stepTscSync]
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
