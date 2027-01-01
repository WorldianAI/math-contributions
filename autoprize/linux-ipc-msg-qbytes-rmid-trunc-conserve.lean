/-
  AutoPrize (autoprize.org), problem linux-ipc-msg-qbytes-rmid-trunc-conserve
  Accepted 2026-12-30, proof id 59532, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumBytes_append (l m : List Nat) : sumBytes (l ++ m) = sumBytes l + sumBytes m := by
  induction l <;> first | grind [sumBytes] | grind (splits := 20) [sumBytes, Option.isSome]
theorem sumBytes_app_add  (l m : List Nat) : sumBytes  (l ++ m) = sumBytes  l + sumBytes  m := by
  induction l <;> first | grind [sumBytes] | grind (splits := 20) [sumBytes, Option.isSome]
theorem step_ok (s : MsgqState) (op : MsgqOp) (h : ValidMsgq s) : ValidMsgq (stepMsgq s op) := by
  simp only [ValidMsgq] at h
  cases op <;> (try simp only [stepMsgq]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMsgq]); (repeat' apply And.intro) <;> first | omega | grind [ValidMsgq, sumBytes, sumBytes_append, sumBytes_app_add] | grind (splits := 20) [ValidMsgq, Option.isSome, sumBytes, sumBytes_append, sumBytes_app_add] | (simp_all; done) | (simp_all [Option.isSome]; grind [sumBytes, sumBytes_append, sumBytes_app_add])))
theorem run_ok (ops : List MsgqOp) : ∀ s, ValidMsgq s → ValidMsgq (runMsgq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidMsgq (initMsgq ) := by
  first | (simp [ValidMsgq, initMsgq, sumBytes, sumBytes_append, sumBytes_app_add]; done) | grind [ValidMsgq, initMsgq, sumBytes, sumBytes_append, sumBytes_app_add] | (simp [ValidMsgq, initMsgq, sumBytes, sumBytes_append, sumBytes_app_add]; omega)
theorem reach_ok  (ops : List MsgqOp) : ValidMsgq (runMsgq (initMsgq ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runMsgq (initMsgq ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMsgq, initMsgq, sumBytes, sumBytes_append, sumBytes_app_add]; done) | grind [ValidMsgq, initMsgq, sumBytes, sumBytes_append, sumBytes_app_add] | (simp [ValidMsgq, initMsgq, sumBytes, sumBytes_append, sumBytes_app_add]; omega))
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runMsgq, sumBytes, sumBytes_append, sumBytes_app_add]
       | cons op t ih =>
         simp only [runMsgq] at *
         have h1 := ih (stepMsgq s op)
         cases op <;> simp only [stepMsgq] at * <;> (repeat' split at *) <;> first | omega | grind [ValidMsgq, sumBytes, sumBytes_append, sumBytes_app_add])
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runMsgq, sumBytes, sumBytes_append, sumBytes_app_add]
       | cons op t ih =>
         simp only [runMsgq] at *
         have h1 := ih (stepMsgq s op)
         cases op <;> simp only [stepMsgq] at * <;> (repeat' split at *) <;> first | omega | grind [ValidMsgq, sumBytes, sumBytes_append, sumBytes_app_add])
  · grind [ValidMsgq, stepMsgq, sumBytes, sumBytes_append, sumBytes_app_add]
  · grind [ValidMsgq, stepMsgq, sumBytes, sumBytes_append, sumBytes_app_add]
  · grind [ValidMsgq, stepMsgq, sumBytes, sumBytes_append, sumBytes_app_add]
  · grind [ValidMsgq, stepMsgq, sumBytes, sumBytes_append, sumBytes_app_add]
  · grind [ValidMsgq, stepMsgq, sumBytes, sumBytes_append, sumBytes_app_add]
  · grind [ValidMsgq, stepMsgq, sumBytes, sumBytes_append, sumBytes_app_add]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumBytes, sumBytes_append, sumBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgq]) <;> (repeat' split) <;> first | rfl | grind [sumBytes, sumBytes_append, sumBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumBytes, sumBytes_append, sumBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgq]) <;> (repeat' split) <;> first | rfl | grind [sumBytes, sumBytes_append, sumBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumBytes, sumBytes_append, sumBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgq]) <;> (repeat' split) <;> first | rfl | grind [sumBytes, sumBytes_append, sumBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumBytes, sumBytes_append, sumBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgq]) <;> (repeat' split) <;> first | rfl | grind [sumBytes, sumBytes_append, sumBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumBytes, sumBytes_append, sumBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgq]) <;> (repeat' split) <;> first | rfl | grind [sumBytes, sumBytes_append, sumBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumBytes, sumBytes_append, sumBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgq]) <;> (repeat' split) <;> first | rfl | grind [sumBytes, sumBytes_append, sumBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumBytes, sumBytes_append, sumBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgq]) <;> (repeat' split) <;> first | rfl | grind [sumBytes, sumBytes_append, sumBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumBytes, sumBytes_append, sumBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgq]) <;> (repeat' split) <;> first | rfl | grind [sumBytes, sumBytes_append, sumBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumBytes, sumBytes_append, sumBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgq]) <;> (repeat' split) <;> first | rfl | grind [sumBytes, sumBytes_append, sumBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumBytes, sumBytes_append, sumBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgq]) <;> (repeat' split) <;> first | rfl | grind [sumBytes, sumBytes_append, sumBytes_app_add]))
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
