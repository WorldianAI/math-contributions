/-
  AutoPrize (autoprize.org), problem linux-drivers-mei-client-flowctrl-fsm
  Accepted 2026-12-30, proof id 59492, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : MeiClState) (op : MeiClOp) (h : ValidMeiCl s) : ValidMeiCl (stepMeiCl s op) := by
  simp only [ValidMeiCl] at h
  cases op <;> (try simp only [stepMeiCl]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMeiCl]); (repeat' apply And.intro) <;> first | omega | grind [ValidMeiCl, isSessionActive] | grind (splits := 20) [ValidMeiCl, Option.isSome, isSessionActive, cases MeiClPhase] | (simp_all; done) | (simp_all [Option.isSome]; grind [isSessionActive])))
theorem run_ok (ops : List MeiClOp) : ∀ s, ValidMeiCl s → ValidMeiCl (runMeiCl s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) : ValidMeiCl (initMeiCl cap) := by
  first | (simp [ValidMeiCl, initMeiCl, isSessionActive]; done) | grind [ValidMeiCl, initMeiCl, isSessionActive] | (simp [ValidMeiCl, initMeiCl, isSessionActive]; omega)
theorem reach_ok (cap : Nat) (ops : List MeiClOp) : ValidMeiCl (runMeiCl (initMeiCl cap) ops) := run_ok ops _ (init_ok cap)
grind_pattern reach_ok => runMeiCl (initMeiCl cap) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMeiCl, initMeiCl, isSessionActive]; done) | grind [ValidMeiCl, initMeiCl, isSessionActive] | (simp [ValidMeiCl, initMeiCl, isSessionActive]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMeiCl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isSessionActive])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMeiCl]) <;> (repeat' split) <;> first | rfl | grind [isSessionActive]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMeiCl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isSessionActive])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMeiCl]) <;> (repeat' split) <;> first | rfl | grind [isSessionActive]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMeiCl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isSessionActive])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMeiCl]) <;> (repeat' split) <;> first | rfl | grind [isSessionActive]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMeiCl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isSessionActive])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMeiCl]) <;> (repeat' split) <;> first | rfl | grind [isSessionActive]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMeiCl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isSessionActive])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMeiCl]) <;> (repeat' split) <;> first | rfl | grind [isSessionActive]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMeiCl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isSessionActive])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMeiCl]) <;> (repeat' split) <;> first | rfl | grind [isSessionActive]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMeiCl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isSessionActive])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMeiCl]) <;> (repeat' split) <;> first | rfl | grind [isSessionActive]))
  · (simp_all [initMeiCl, stepMeiCl, runMeiCl, isSessionActive, ValidMeiCl, meiClWitnessTrace]; done)
  · (simp_all [initMeiCl, stepMeiCl, runMeiCl, isSessionActive, ValidMeiCl, meiClWitnessTrace]; done)
  · (simp_all [initMeiCl, stepMeiCl, runMeiCl, isSessionActive, ValidMeiCl, meiClWitnessTrace]; done)
  · (simp_all [initMeiCl, stepMeiCl, runMeiCl, isSessionActive, ValidMeiCl, meiClWitnessTrace]; done)
  · (simp_all [initMeiCl, stepMeiCl, runMeiCl, isSessionActive, ValidMeiCl, meiClWitnessTrace]; done)
  · grind [ValidMeiCl, stepMeiCl, isSessionActive]
  · grind [ValidMeiCl, stepMeiCl, isSessionActive]
  · grind [ValidMeiCl, stepMeiCl, isSessionActive]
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
