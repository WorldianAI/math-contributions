/-
  AutoPrize (autoprize.org), problem linux-bpf-verifier-subprog-stack-fsm
  Accepted 2026-12-30, proof id 59449, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasNat_iff (k : Nat) (l : List Nat) : hasNat k l = true ↔ k ∈ l := by
  induction l <;> grind [hasNat]
theorem totalStack_append (l m : List StackFrame) : totalStack (l ++ m) = totalStack l + totalStack m := by
  induction l <;> grind [totalStack]
theorem step_ok (s : CallStackState) (op : CallOp) (h : ValidCallStack s) : ValidCallStack (stepCall s op) := by
  simp only [ValidCallStack] at h
  cases op <;> (try simp only [stepCall]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidCallStack]); (repeat' apply And.intro) <;> first | omega | (simp_all; done) | grind [ValidCallStack, hasNat, noDupNat, frameIds, totalStack, hasNat_iff, totalStack_append] | grind (splits := 20) [ValidCallStack, Option.isSome, hasNat, noDupNat, frameIds, totalStack, hasNat_iff, totalStack_append]))
theorem run_ok (ops : List CallOp) : ∀ s, ValidCallStack s → ValidCallStack (runCall s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidCallStack, initCallStack, hasNat, noDupNat, frameIds, totalStack, hasNat_iff, totalStack_append]; done) | grind [ValidCallStack, initCallStack, hasNat, noDupNat, frameIds, totalStack, hasNat_iff, totalStack_append] | (simp [ValidCallStack, initCallStack, hasNat, noDupNat, frameIds, totalStack, hasNat_iff, totalStack_append]; omega))
  · grind [ValidCallStack, stepCall, hasNat, noDupNat, frameIds, totalStack, hasNat_iff, totalStack_append]
  · grind [ValidCallStack, stepCall, hasNat, noDupNat, frameIds, totalStack, hasNat_iff, totalStack_append]
  · grind [ValidCallStack, stepCall, hasNat, noDupNat, frameIds, totalStack, hasNat_iff, totalStack_append]
  · grind [ValidCallStack, stepCall, hasNat, noDupNat, frameIds, totalStack, hasNat_iff, totalStack_append]
  · grind [ValidCallStack, stepCall, hasNat, noDupNat, frameIds, totalStack, hasNat_iff, totalStack_append]
  · grind [ValidCallStack, stepCall, hasNat, noDupNat, frameIds, totalStack, hasNat_iff, totalStack_append]
  · grind [ValidCallStack, stepCall, hasNat, noDupNat, frameIds, totalStack, hasNat_iff, totalStack_append]
  · grind [ValidCallStack, stepCall, hasNat, noDupNat, frameIds, totalStack, hasNat_iff, totalStack_append]
  · grind [ValidCallStack, stepCall, hasNat, noDupNat, frameIds, totalStack, hasNat_iff, totalStack_append]
  · grind [ValidCallStack, stepCall, hasNat, noDupNat, frameIds, totalStack, hasNat_iff, totalStack_append]
  · grind [ValidCallStack, stepCall, hasNat, noDupNat, frameIds, totalStack, hasNat_iff, totalStack_append]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCall]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, frameIds, totalStack, hasNat_iff, totalStack_append])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCall]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, frameIds, totalStack, hasNat_iff, totalStack_append]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCall]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, frameIds, totalStack, hasNat_iff, totalStack_append])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCall]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, frameIds, totalStack, hasNat_iff, totalStack_append]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCall]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, frameIds, totalStack, hasNat_iff, totalStack_append])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCall]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, frameIds, totalStack, hasNat_iff, totalStack_append]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCall]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, frameIds, totalStack, hasNat_iff, totalStack_append])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCall]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, frameIds, totalStack, hasNat_iff, totalStack_append]))
  · (with_reducible apply run_ok; first | (simp [ValidCallStack, initCallStack, hasNat, noDupNat, frameIds, totalStack, hasNat_iff, totalStack_append]; done) | grind [ValidCallStack, initCallStack, hasNat, noDupNat, frameIds, totalStack, hasNat_iff, totalStack_append] | (simp [ValidCallStack, initCallStack, hasNat, noDupNat, frameIds, totalStack, hasNat_iff, totalStack_append]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
