/-
  AutoPrize (autoprize.org), problem linux-rcu-tree-stall-jiffies-qs-mask-sound
  Accepted 2026-12-31, proof id 59920, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : StallState) (op : StallOp) (h : ValidStall s) : ValidStall (stepStall s op) := by
  simp only [ValidStall] at h
  cases op <;> (try simp only [stepStall]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidStall]); (repeat' apply And.intro) <;> first | omega | grind [ValidStall, maskSubset, maskClear] | grind (splits := 20) [ValidStall, Option.isSome, maskSubset, maskClear] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidStall, maskSubset, maskClear]) | ((skip) <;> grind [ValidStall, Option.isSome, maskSubset, maskClear]) | (simp_all [Option.isSome]; grind [maskSubset, maskClear]) | grind (splits := 25) (ematch := 10) [ValidStall, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, maskSubset, maskClear]))
theorem run_ok (ops : List StallOp) : ∀ s, ValidStall s → ValidStall (runStall s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidStall, initStall, maskSubset, maskClear]; done) | grind [ValidStall, initStall, maskSubset, maskClear] | (simp [ValidStall, initStall, maskSubset, maskClear]; omega))
  · grind [ValidStall, stepStall, maskSubset, maskClear]
  · (simp_all [maskSubset, maskClear, initStall, stepStall, runStall, ValidStall, stallWitnessTrace]; done)
  · (simp_all [maskSubset, maskClear, initStall, stepStall, runStall, ValidStall, stallWitnessTrace]; done)
  · grind [ValidStall, stepStall, maskSubset, maskClear]
  · grind [ValidStall, stepStall, maskSubset, maskClear]
  · (simp_all [maskSubset, maskClear, initStall, stepStall, runStall, ValidStall, stallWitnessTrace]; done)
  · (simp_all [maskSubset, maskClear, initStall, stepStall, runStall, ValidStall, stallWitnessTrace]; done)
  · grind [ValidStall, stepStall, maskSubset, maskClear]
  · grind [ValidStall, stepStall, maskSubset, maskClear]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepStall]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maskSubset, maskClear])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepStall]) <;> (repeat' split) <;> first | rfl | grind [maskSubset, maskClear]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepStall]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maskSubset, maskClear])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepStall]) <;> (repeat' split) <;> first | rfl | grind [maskSubset, maskClear]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepStall]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maskSubset, maskClear])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepStall]) <;> (repeat' split) <;> first | rfl | grind [maskSubset, maskClear]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepStall]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maskSubset, maskClear])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepStall]) <;> (repeat' split) <;> first | rfl | grind [maskSubset, maskClear]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
