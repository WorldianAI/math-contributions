/-
  AutoPrize (autoprize.org), problem linux-bpf-verifier-log-mode-fsm
  Accepted 2026-12-30, proof id 59486, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : BpfLogState) (op : BpfLogOp) (h : ValidBpfLog s) : ValidBpfLog (stepBpfLog s op) := by
  simp only [ValidBpfLog] at h
  cases op <;> (try simp only [stepBpfLog]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidBpfLog]); (repeat' apply And.intro) <;> first | omega | grind [ValidBpfLog] | grind (splits := 20) [ValidBpfLog, Option.isSome] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List BpfLogOp) : ∀ s, ValidBpfLog s → ValidBpfLog (runBpfLog s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (capIn : Nat) (fixedIn : Bool) : ValidBpfLog (initBpfLog capIn fixedIn) := by
  first | (simp [ValidBpfLog, initBpfLog]; done) | grind [ValidBpfLog, initBpfLog] | (simp [ValidBpfLog, initBpfLog]; omega)
theorem reach_ok (capIn : Nat) (fixedIn : Bool) (ops : List BpfLogOp) : ValidBpfLog (runBpfLog (initBpfLog capIn fixedIn) ops) := run_ok ops _ (init_ok capIn fixedIn)
grind_pattern reach_ok => runBpfLog (initBpfLog capIn fixedIn) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidBpfLog, initBpfLog]; done) | grind [ValidBpfLog, initBpfLog] | (simp [ValidBpfLog, initBpfLog]; omega))
  · grind [ValidBpfLog, stepBpfLog]
  · (simp_all [initBpfLog, stepBpfLog, runBpfLog, ValidBpfLog, bpfLogWitnessOps]; done)
  · grind [ValidBpfLog, stepBpfLog]
  · (simp_all [initBpfLog, stepBpfLog, runBpfLog, ValidBpfLog, bpfLogWitnessOps]; done)
  · grind [ValidBpfLog, stepBpfLog]
  · grind [ValidBpfLog, stepBpfLog, List.take_of_length_le, List.drop_eq_nil_of_le, List.length_take, List.length_drop]
  · grind [ValidBpfLog, stepBpfLog]
  · ((try simp only [stepBpfLog]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidBpfLog, stepBpfLog])
  · grind [ValidBpfLog, stepBpfLog]
  · (simp_all [initBpfLog, stepBpfLog, runBpfLog, ValidBpfLog, bpfLogWitnessOps]; done)
  · grind [ValidBpfLog, stepBpfLog, List.take_of_length_le, List.drop_eq_nil_of_le, List.length_take, List.length_drop]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfLog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfLog]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfLog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfLog]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfLog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfLog]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfLog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfLog]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfLog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfLog]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfLog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfLog]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runBpfLog]
       | cons op t ih =>
         simp only [runBpfLog] at *
         have h1 := ih (stepBpfLog s op)
         cases op <;> simp only [stepBpfLog] at * <;> (repeat' split at *) <;> first | omega | grind [ValidBpfLog])
  · (with_reducible apply run_ok; first | (simp [ValidBpfLog, initBpfLog]; done) | grind [ValidBpfLog, initBpfLog] | (simp [ValidBpfLog, initBpfLog]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
