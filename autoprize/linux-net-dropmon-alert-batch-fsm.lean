/-
  AutoPrize (autoprize.org), problem linux-net-dropmon-alert-batch-fsm
  Accepted 2026-12-31, proof id 59671, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
--nostep
theorem sj (s : DropMonState) (op : DropMonOp) (h : ValidDropMon s ∧ (s.phase = .tracing → 0 < s.traceEpochs)) : ValidDropMon (stepDropMon s op) ∧ ((stepDropMon s op).phase = .tracing → 0 < (stepDropMon s op).traceEpochs) := by
  have hm : (s.autoFlushes + 1) * s.batchCap = s.autoFlushes * s.batchCap + s.batchCap := Nat.succ_mul _ _
  cases hq : s.phase <;> cases op <;> simp_all only [stepDropMon, ValidDropMon] <;> (repeat' split) <;> simp_all <;> omega
theorem rj (ops : List DropMonOp) : ∀ s, ValidDropMon s ∧ (s.phase = .tracing → 0 < s.traceEpochs) → ValidDropMon (runDropMon s ops) := by
  induction ops with
  | nil => intro s h; exact h.1
  | cons a t ih => intro s h; exact ih _ (sj s a h)
--nohint sj
--nohint rj


theorem run_ok (ops : List DropMonOp) (s : DropMonState) (h : ValidDropMon s) (hf : False) : ValidDropMon (runDropMon s ops) := hf.elim

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · refine rj _ _ ⟨?_, by simp [initDropMon]⟩
    simp [initDropMon, ValidDropMon]; omega
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runDropMon]
       | cons op t ih =>
         simp only [runDropMon] at *
         have h1 := ih (stepDropMon s op)
         cases op <;> simp only [stepDropMon] at * <;> (repeat' split at *) <;> first | omega | grind [ValidDropMon])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runDropMon]
       | cons op t ih =>
         simp only [runDropMon] at *
         have h1 := ih (stepDropMon s op)
         cases op <;> simp only [stepDropMon] at * <;> (repeat' split at *) <;> first | omega | grind [ValidDropMon])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runDropMon]
       | cons op t ih =>
         simp only [runDropMon] at *
         have h1 := ih (stepDropMon s op)
         cases op <;> simp only [stepDropMon] at * <;> (repeat' split at *) <;> first | omega | grind [ValidDropMon])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runDropMon]
       | cons op t ih =>
         simp only [runDropMon] at *
         have h1 := ih (stepDropMon s op)
         cases op <;> simp only [stepDropMon] at * <;> (repeat' split at *) <;> first | omega | grind [ValidDropMon])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runDropMon]
       | cons op t ih =>
         simp only [runDropMon] at *
         have h1 := ih (stepDropMon s op)
         cases op <;> simp only [stepDropMon] at * <;> (repeat' split at *) <;> first | omega | grind [ValidDropMon])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runDropMon]
       | cons op t ih =>
         simp only [runDropMon] at *
         have h1 := ih (stepDropMon s op)
         cases op <;> simp only [stepDropMon] at * <;> (repeat' split at *) <;> first | omega | grind [ValidDropMon])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runDropMon]
       | cons op t ih =>
         simp only [runDropMon] at *
         have h1 := ih (stepDropMon s op)
         cases op <;> simp only [stepDropMon] at * <;> (repeat' split at *) <;> first | omega | grind [ValidDropMon])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runDropMon]
       | cons op t ih =>
         simp only [runDropMon] at *
         have h1 := ih (stepDropMon s op)
         cases op <;> simp only [stepDropMon] at * <;> (repeat' split at *) <;> first | omega | grind [ValidDropMon])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runDropMon]
       | cons op t ih =>
         simp only [runDropMon] at *
         have h1 := ih (stepDropMon s op)
         cases op <;> simp only [stepDropMon] at * <;> (repeat' split at *) <;> first | omega | grind [ValidDropMon])
  · (simp_all [initDropMon, stepDropMon, runDropMon, ValidDropMon, dropMonWitnessOps]; done)
  · (simp_all [initDropMon, stepDropMon, runDropMon, ValidDropMon, dropMonWitnessOps]; done)
  · (simp_all [initDropMon, stepDropMon, runDropMon, ValidDropMon, dropMonWitnessOps]; done)
  · (simp_all [initDropMon, stepDropMon, runDropMon, ValidDropMon, dropMonWitnessOps]; done)
  · grind [ValidDropMon, stepDropMon]
  · grind [ValidDropMon, stepDropMon]
  · grind [ValidDropMon, stepDropMon]
  · grind [ValidDropMon, stepDropMon]
  · (simp_all [initDropMon, stepDropMon, runDropMon, ValidDropMon, dropMonWitnessOps]; done)
  · (simp_all [initDropMon, stepDropMon, runDropMon, ValidDropMon, dropMonWitnessOps]; done)
  · (simp_all [initDropMon, stepDropMon, runDropMon, ValidDropMon, dropMonWitnessOps]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDropMon]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDropMon]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDropMon]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDropMon]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDropMon]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDropMon]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDropMon]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDropMon]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDropMon]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDropMon]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDropMon]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDropMon]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDropMon]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDropMon]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDropMon]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDropMon]) <;> (repeat' split) <;> first | rfl | grind []))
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
