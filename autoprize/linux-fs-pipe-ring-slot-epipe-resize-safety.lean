/-
  AutoPrize (autoprize.org), problem linux-fs-pipe-ring-slot-epipe-resize-safety
  Accepted 2026-12-31, proof id 59915, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : PipeState) (op : PipeOp) (h : ValidPipe s) : ValidPipe (stepPipe s op) := by
  simp only [ValidPipe] at h
  cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidPipe]); (repeat' apply And.intro) <;> first | omega | grind [ValidPipe, pipeOccupancy] | grind (splits := 20) [ValidPipe, Option.isSome, pipeOccupancy] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidPipe, pipeOccupancy]) | ((skip) <;> grind [ValidPipe, Option.isSome, pipeOccupancy]) | (simp_all [Option.isSome]; grind [pipeOccupancy]) | grind (splits := 25) (ematch := 10) [ValidPipe, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, pipeOccupancy]))
theorem run_ok (ops : List PipeOp) : ∀ s, ValidPipe s → ValidPipe (runPipe s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPipe, initPipe, pipeOccupancy]; done) | grind [ValidPipe, initPipe, pipeOccupancy] | (simp [ValidPipe, initPipe, pipeOccupancy]; omega))
  · grind [ValidPipe, stepPipe, pipeOccupancy]
  · grind [ValidPipe, stepPipe, pipeOccupancy]
  · grind [ValidPipe, stepPipe, pipeOccupancy]
  · grind [ValidPipe, stepPipe, pipeOccupancy]
  · grind [ValidPipe, stepPipe, pipeOccupancy]
  · grind [ValidPipe, stepPipe, pipeOccupancy]
  · (simp_all [pipeOccupancy, initPipe, stepPipe, runPipe, ValidPipe, pipeWitnessTrace]; done)
  · (simp_all [pipeOccupancy, initPipe, stepPipe, runPipe, ValidPipe, pipeWitnessTrace]; done)
  · grind [ValidPipe, stepPipe, pipeOccupancy]
  · grind [ValidPipe, stepPipe, pipeOccupancy]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [pipeOccupancy])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | rfl | grind [pipeOccupancy]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [pipeOccupancy])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | rfl | grind [pipeOccupancy]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [pipeOccupancy])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | rfl | grind [pipeOccupancy]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [pipeOccupancy])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | rfl | grind [pipeOccupancy]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [pipeOccupancy])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | rfl | grind [pipeOccupancy]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [pipeOccupancy])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | rfl | grind [pipeOccupancy]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [pipeOccupancy])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | rfl | grind [pipeOccupancy]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [pipeOccupancy])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | rfl | grind [pipeOccupancy]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [pipeOccupancy])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | rfl | grind [pipeOccupancy]))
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
