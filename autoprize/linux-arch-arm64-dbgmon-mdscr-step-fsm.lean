/-
  AutoPrize (autoprize.org), problem linux-arch-arm64-dbgmon-mdscr-step-fsm
  Accepted 2026-12-30, proof id 59513, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : Arm64DbgMonState) (op : Arm64DbgMonOp) (h : ValidArm64DbgMon s) : ValidArm64DbgMon (stepArm64DbgMon s op) := by
  simp only [ValidArm64DbgMon] at h
  cases op <;> (try simp only [stepArm64DbgMon]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidArm64DbgMon]); (repeat' apply And.intro) <;> first | omega | grind [ValidArm64DbgMon] | grind (splits := 20) [ValidArm64DbgMon, Option.isSome, cases StepMode] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List Arm64DbgMonOp) : ∀ s, ValidArm64DbgMon s → ValidArm64DbgMon (runArm64DbgMon s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (mr : Nat) : ValidArm64DbgMon (initArm64DbgMon mr) := by
  first | (simp [ValidArm64DbgMon, initArm64DbgMon]; done) | grind [ValidArm64DbgMon, initArm64DbgMon] | (simp [ValidArm64DbgMon, initArm64DbgMon]; omega)
theorem reach_ok (mr : Nat) (ops : List Arm64DbgMonOp) : ValidArm64DbgMon (runArm64DbgMon (initArm64DbgMon mr) ops) := run_ok ops _ (init_ok mr)
grind_pattern reach_ok => runArm64DbgMon (initArm64DbgMon mr) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidArm64DbgMon, initArm64DbgMon]; done) | grind [ValidArm64DbgMon, initArm64DbgMon] | (simp [ValidArm64DbgMon, initArm64DbgMon]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepArm64DbgMon]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepArm64DbgMon]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepArm64DbgMon]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepArm64DbgMon]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepArm64DbgMon]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepArm64DbgMon]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepArm64DbgMon]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepArm64DbgMon]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepArm64DbgMon]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepArm64DbgMon]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepArm64DbgMon]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepArm64DbgMon]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepArm64DbgMon]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepArm64DbgMon]) <;> (repeat' split) <;> first | rfl | grind []))
  · (simp_all [initArm64DbgMon, stepArm64DbgMon, runArm64DbgMon, ValidArm64DbgMon, dbgMonWitnessTrace]; done)
  · (simp_all [initArm64DbgMon, stepArm64DbgMon, runArm64DbgMon, ValidArm64DbgMon, dbgMonWitnessTrace]; done)
  · grind [ValidArm64DbgMon, stepArm64DbgMon]
  · grind [ValidArm64DbgMon, stepArm64DbgMon]
  · grind [ValidArm64DbgMon, stepArm64DbgMon]
  · grind [ValidArm64DbgMon, stepArm64DbgMon]
  · (simp_all [initArm64DbgMon, stepArm64DbgMon, runArm64DbgMon, ValidArm64DbgMon, dbgMonWitnessTrace]; done)
  · (simp_all [initArm64DbgMon, stepArm64DbgMon, runArm64DbgMon, ValidArm64DbgMon, dbgMonWitnessTrace]; done)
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
