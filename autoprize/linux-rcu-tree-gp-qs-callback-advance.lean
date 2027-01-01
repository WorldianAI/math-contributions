/-
  AutoPrize (autoprize.org), problem linux-rcu-tree-gp-qs-callback-advance
  Accepted 2026-12-31, proof id 59677, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize

theorem step_ok (s : RcuState) (op : RcuOp) (h : ValidRcu s) : ValidRcu (stepRcu s op) := by
  simp only [ValidRcu] at h
  cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRcu]); (repeat' apply And.intro) <;> first | omega | grind [ValidRcu, getCpu, setCpu, allTrue, allFalse] | grind (splits := 20) [ValidRcu, Option.isSome, getCpu, setCpu, allTrue, allFalse, cases CpuId] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidRcu, getCpu, setCpu, allTrue, allFalse, cases CpuId]) | ((skip) <;> grind [ValidRcu, Option.isSome, getCpu, setCpu, allTrue, allFalse, cases CpuId]) | (simp_all [Option.isSome]; grind [getCpu, setCpu, allTrue, allFalse]) | grind (splits := 25) (ematch := 10) [ValidRcu, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, getCpu, setCpu, allTrue, allFalse, cases CpuId]))
theorem run_ok (ops : List RcuOp) : ∀ s, ValidRcu s → ValidRcu (runRcu s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · refine run_ok _ _ ⟨rfl, rfl, ?_, ?_, ?_⟩
    · intro _ c; cases c <;> rfl
    · intro h; cases h
    · intro _; rfl
  · grind [ValidRcu, stepRcu, getCpu, setCpu, allTrue, allFalse]
  · grind [ValidRcu, stepRcu, getCpu, setCpu, allTrue, allFalse]
  · ((try simp only [ValidRcu, stepRcu] at *); (repeat' split) <;> grind [Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, getCpu, setCpu, allTrue, allFalse, cases CpuId])
  · (simp_all [getCpu, setCpu, allTrue, allFalse, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace]; done)
  · (simp_all [getCpu, setCpu, allTrue, allFalse, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getCpu, setCpu, allTrue, allFalse])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | rfl | grind [getCpu, setCpu, allTrue, allFalse]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getCpu, setCpu, allTrue, allFalse])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | rfl | grind [getCpu, setCpu, allTrue, allFalse]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getCpu, setCpu, allTrue, allFalse])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | rfl | grind [getCpu, setCpu, allTrue, allFalse]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getCpu, setCpu, allTrue, allFalse])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | rfl | grind [getCpu, setCpu, allTrue, allFalse]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getCpu, setCpu, allTrue, allFalse])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | rfl | grind [getCpu, setCpu, allTrue, allFalse]))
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
