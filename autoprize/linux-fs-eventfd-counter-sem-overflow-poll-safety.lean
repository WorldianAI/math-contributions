/-
  AutoPrize (autoprize.org), problem linux-fs-eventfd-counter-sem-overflow-poll-safety
  Accepted 2026-12-31, proof id 59914, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : EventfdState) (op : EventfdOp) (h : ValidEventfd s) : ValidEventfd (stepEventfd s op) := by
  simp only [ValidEventfd] at h
  cases op <;> (try simp only [stepEventfd]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidEventfd]); (repeat' apply And.intro) <;> first | omega | grind [ValidEventfd, pollInReady, pollOutReady] | grind (splits := 20) [ValidEventfd, Option.isSome, pollInReady, pollOutReady] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidEventfd, pollInReady, pollOutReady]) | ((skip) <;> grind [ValidEventfd, Option.isSome, pollInReady, pollOutReady]) | (simp_all [Option.isSome]; grind [pollInReady, pollOutReady]) | grind (splits := 25) (ematch := 10) [ValidEventfd, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, pollInReady, pollOutReady]))
theorem run_ok (ops : List EventfdOp) : ∀ s, ValidEventfd s → ValidEventfd (runEventfd s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidEventfd, initEventfd, pollInReady, pollOutReady]; done) | grind [ValidEventfd, initEventfd, pollInReady, pollOutReady] | (simp [ValidEventfd, initEventfd, pollInReady, pollOutReady]; omega))
  · grind [ValidEventfd, stepEventfd, pollInReady, pollOutReady]
  · grind [ValidEventfd, stepEventfd, pollInReady, pollOutReady]
  · (simp_all [pollInReady, pollOutReady, initEventfd, stepEventfd, runEventfd, ValidEventfd, efdNormalTrace, efdSemTrace]; done)
  · (simp_all [pollInReady, pollOutReady, initEventfd, stepEventfd, runEventfd, ValidEventfd, efdNormalTrace, efdSemTrace]; done)
  · grind [ValidEventfd, stepEventfd, pollInReady, pollOutReady]
  · grind [ValidEventfd, stepEventfd, pollInReady, pollOutReady]
  · grind [ValidEventfd, stepEventfd, pollInReady, pollOutReady]
  · grind [ValidEventfd, stepEventfd, pollInReady, pollOutReady]
  · grind [ValidEventfd, stepEventfd, pollInReady, pollOutReady]
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runEventfd, pollInReady, pollOutReady]
       | cons op t ih =>
         simp only [runEventfd] at *
         have h1 := ih (stepEventfd s op)
         cases op <;> simp only [stepEventfd] at * <;> (repeat' split at *) <;> first | omega | grind [ValidEventfd, pollInReady, pollOutReady])
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runEventfd, pollInReady, pollOutReady]
       | cons op t ih =>
         simp only [runEventfd] at *
         have h1 := ih (stepEventfd s op)
         cases op <;> simp only [stepEventfd] at * <;> (repeat' split at *) <;> first | omega | grind [ValidEventfd, pollInReady, pollOutReady])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEventfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [pollInReady, pollOutReady])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEventfd]) <;> (repeat' split) <;> first | rfl | grind [pollInReady, pollOutReady]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEventfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [pollInReady, pollOutReady])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEventfd]) <;> (repeat' split) <;> first | rfl | grind [pollInReady, pollOutReady]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEventfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [pollInReady, pollOutReady])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEventfd]) <;> (repeat' split) <;> first | rfl | grind [pollInReady, pollOutReady]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEventfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [pollInReady, pollOutReady])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEventfd]) <;> (repeat' split) <;> first | rfl | grind [pollInReady, pollOutReady]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEventfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [pollInReady, pollOutReady])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEventfd]) <;> (repeat' split) <;> first | rfl | grind [pollInReady, pollOutReady]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEventfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [pollInReady, pollOutReady])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEventfd]) <;> (repeat' split) <;> first | rfl | grind [pollInReady, pollOutReady]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEventfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [pollInReady, pollOutReady])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEventfd]) <;> (repeat' split) <;> first | rfl | grind [pollInReady, pollOutReady]))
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
