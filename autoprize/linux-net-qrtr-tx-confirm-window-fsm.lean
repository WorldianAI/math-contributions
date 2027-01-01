/-
  AutoPrize (autoprize.org), problem linux-net-qrtr-tx-confirm-window-fsm
  Accepted 2026-12-31, proof id 59665, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem fz1 (s : QrtrFlowState) (op : QrtrFlowOp) (h : s.alive = false) : (fun s : QrtrFlowState => s.alive = false) (stepQrtrFlow s op) := by
  cases op <;> simp only [stepQrtrFlow] <;> (repeat' split) <;> first | exact h | (simp_all; done) | (rename_i xx _; cases xx <;> simp_all [qrtrFlowHigh, qrtrFlowLow, initQrtrFlow, stepQrtrFlow, runQrtrFlow, ValidQrtrFlow, qrtrWitnessOps]; done) | grind [qrtrFlowHigh, qrtrFlowLow, initQrtrFlow, stepQrtrFlow, runQrtrFlow, ValidQrtrFlow, qrtrWitnessOps]
theorem fzr (ops : List QrtrFlowOp) : ∀ s : QrtrFlowState, (s.alive = false) → (fun s : QrtrFlowState => s.alive = false) (runQrtrFlow s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (fz1 s a h)
--nohint fz1
--nohint fzr

theorem step_ok (s : QrtrFlowState) (op : QrtrFlowOp) (h : ValidQrtrFlow s) : ValidQrtrFlow (stepQrtrFlow s op) := by
  simp only [ValidQrtrFlow] at h
  cases op <;> (try simp only [stepQrtrFlow]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidQrtrFlow]); (repeat' apply And.intro) <;> first | omega | grind [ValidQrtrFlow, qrtrFlowHigh, qrtrFlowLow] | grind (splits := 20) [ValidQrtrFlow, Option.isSome, qrtrFlowHigh, qrtrFlowLow] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidQrtrFlow, qrtrFlowHigh, qrtrFlowLow]) | ((skip) <;> grind [ValidQrtrFlow, Option.isSome, qrtrFlowHigh, qrtrFlowLow]) | (simp_all [Option.isSome]; grind [qrtrFlowHigh, qrtrFlowLow]) | grind (splits := 25) (ematch := 10) [ValidQrtrFlow, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, qrtrFlowHigh, qrtrFlowLow]))
theorem run_ok (ops : List QrtrFlowOp) : ∀ s, ValidQrtrFlow s → ValidQrtrFlow (runQrtrFlow s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidQrtrFlow (initQrtrFlow ) := by
  first | (simp [ValidQrtrFlow, initQrtrFlow, qrtrFlowHigh, qrtrFlowLow]; done) | grind [ValidQrtrFlow, initQrtrFlow, qrtrFlowHigh, qrtrFlowLow] | (simp [ValidQrtrFlow, initQrtrFlow, qrtrFlowHigh, qrtrFlowLow]; omega)
theorem reach_ok  (ops : List QrtrFlowOp) : ValidQrtrFlow (runQrtrFlow (initQrtrFlow ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runQrtrFlow (initQrtrFlow ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidQrtrFlow, initQrtrFlow, qrtrFlowHigh, qrtrFlowLow]; done) | grind [ValidQrtrFlow, initQrtrFlow, qrtrFlowHigh, qrtrFlowLow] | (simp [ValidQrtrFlow, initQrtrFlow, qrtrFlowHigh, qrtrFlowLow]; omega))
  · (simp_all [qrtrFlowHigh, qrtrFlowLow, initQrtrFlow, stepQrtrFlow, runQrtrFlow, ValidQrtrFlow, qrtrWitnessOps]; done)
  · (simp_all [qrtrFlowHigh, qrtrFlowLow, initQrtrFlow, stepQrtrFlow, runQrtrFlow, ValidQrtrFlow, qrtrWitnessOps]; done)
  · (simp_all [qrtrFlowHigh, qrtrFlowLow, initQrtrFlow, stepQrtrFlow, runQrtrFlow, ValidQrtrFlow, qrtrWitnessOps]; done)
  · (simp_all [qrtrFlowHigh, qrtrFlowLow, initQrtrFlow, stepQrtrFlow, runQrtrFlow, ValidQrtrFlow, qrtrWitnessOps]; done)
  · (simp_all [qrtrFlowHigh, qrtrFlowLow, initQrtrFlow, stepQrtrFlow, runQrtrFlow, ValidQrtrFlow, qrtrWitnessOps]; done)
  · (simp_all [qrtrFlowHigh, qrtrFlowLow, initQrtrFlow, stepQrtrFlow, runQrtrFlow, ValidQrtrFlow, qrtrWitnessOps]; done)
  · (simp_all [qrtrFlowHigh, qrtrFlowLow, initQrtrFlow, stepQrtrFlow, runQrtrFlow, ValidQrtrFlow, qrtrWitnessOps]; done)
  · (simp_all [qrtrFlowHigh, qrtrFlowLow, initQrtrFlow, stepQrtrFlow, runQrtrFlow, ValidQrtrFlow, qrtrWitnessOps]; done)
  · (simp_all [qrtrFlowHigh, qrtrFlowLow, initQrtrFlow, stepQrtrFlow, runQrtrFlow, ValidQrtrFlow, qrtrWitnessOps]; done)
  · (simp_all [qrtrFlowHigh, qrtrFlowLow, initQrtrFlow, stepQrtrFlow, runQrtrFlow, ValidQrtrFlow, qrtrWitnessOps]; done)
  · (simp_all [qrtrFlowHigh, qrtrFlowLow, initQrtrFlow, stepQrtrFlow, runQrtrFlow, ValidQrtrFlow, qrtrWitnessOps]; done)
  · grind [ValidQrtrFlow, stepQrtrFlow, qrtrFlowHigh, qrtrFlowLow]
  · grind [ValidQrtrFlow, stepQrtrFlow, qrtrFlowHigh, qrtrFlowLow]
  · grind [ValidQrtrFlow, stepQrtrFlow, qrtrFlowHigh, qrtrFlowLow]
  · grind [ValidQrtrFlow, stepQrtrFlow, qrtrFlowHigh, qrtrFlowLow]
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runQrtrFlow, qrtrFlowHigh, qrtrFlowLow]
       | cons op t ih =>
         simp only [runQrtrFlow] at *
         have h1 := ih (stepQrtrFlow s op)
         cases op <;> simp only [stepQrtrFlow] at * <;> (repeat' split at *) <;> first | omega | grind [ValidQrtrFlow, qrtrFlowHigh, qrtrFlowLow])
  · rename_i s ops hv hp
    have h1 := fzr ops s hp
    have h2 := run_ok ops s hv
    grind [ValidQrtrFlow]
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runQrtrFlow, qrtrFlowHigh, qrtrFlowLow]
       | cons op t ih =>
         simp only [runQrtrFlow] at *
         have h1 := ih (stepQrtrFlow s op)
         cases op <;> simp only [stepQrtrFlow] at * <;> (repeat' split at *) <;> first | omega | grind [ValidQrtrFlow, qrtrFlowHigh, qrtrFlowLow])
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runQrtrFlow, qrtrFlowHigh, qrtrFlowLow]
       | cons op t ih =>
         simp only [runQrtrFlow] at *
         have h1 := ih (stepQrtrFlow s op)
         cases op <;> simp only [stepQrtrFlow] at * <;> (repeat' split at *) <;> first | omega | grind [ValidQrtrFlow, qrtrFlowHigh, qrtrFlowLow])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQrtrFlow]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [qrtrFlowHigh, qrtrFlowLow])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQrtrFlow]) <;> (repeat' split) <;> first | rfl | grind [qrtrFlowHigh, qrtrFlowLow]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQrtrFlow]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [qrtrFlowHigh, qrtrFlowLow])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQrtrFlow]) <;> (repeat' split) <;> first | rfl | grind [qrtrFlowHigh, qrtrFlowLow]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQrtrFlow]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [qrtrFlowHigh, qrtrFlowLow])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQrtrFlow]) <;> (repeat' split) <;> first | rfl | grind [qrtrFlowHigh, qrtrFlowLow]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQrtrFlow]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [qrtrFlowHigh, qrtrFlowLow])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQrtrFlow]) <;> (repeat' split) <;> first | rfl | grind [qrtrFlowHigh, qrtrFlowLow]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQrtrFlow]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [qrtrFlowHigh, qrtrFlowLow])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQrtrFlow]) <;> (repeat' split) <;> first | rfl | grind [qrtrFlowHigh, qrtrFlowLow]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQrtrFlow]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [qrtrFlowHigh, qrtrFlowLow])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQrtrFlow]) <;> (repeat' split) <;> first | rfl | grind [qrtrFlowHigh, qrtrFlowLow]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQrtrFlow]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [qrtrFlowHigh, qrtrFlowLow])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQrtrFlow]) <;> (repeat' split) <;> first | rfl | grind [qrtrFlowHigh, qrtrFlowLow]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQrtrFlow]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [qrtrFlowHigh, qrtrFlowLow])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQrtrFlow]) <;> (repeat' split) <;> first | rfl | grind [qrtrFlowHigh, qrtrFlowLow]))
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
