/-
  AutoPrize (autoprize.org), problem linux-trace-ringbuf-overwrite-reset-conserve
  Accepted 2026-12-30, proof id 59588, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : TraceRbState) (op : TraceRbOp) (h : ValidTraceRb s) : ValidTraceRb (stepTraceRb s op) := by
  simp only [ValidTraceRb] at h
  cases op <;> (try simp only [stepTraceRb]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidTraceRb]); (repeat' apply And.intro) <;> first | omega | grind [ValidTraceRb] | grind (splits := 20) [ValidTraceRb, Option.isSome] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List TraceRbOp) : ∀ s, ValidTraceRb s → ValidTraceRb (runTraceRb s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidTraceRb (initTraceRb ) := by
  first | (simp [ValidTraceRb, initTraceRb]; done) | grind [ValidTraceRb, initTraceRb] | (simp [ValidTraceRb, initTraceRb]; omega)
theorem reach_ok  (ops : List TraceRbOp) : ValidTraceRb (runTraceRb (initTraceRb ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runTraceRb (initTraceRb ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTraceRb, initTraceRb]; done) | grind [ValidTraceRb, initTraceRb] | (simp [ValidTraceRb, initTraceRb]; omega))
  · (simp_all [initTraceRb, stepTraceRb, runTraceRb, ValidTraceRb, traceRbWitnessTrace]; done)
  · (simp_all [initTraceRb, stepTraceRb, runTraceRb, ValidTraceRb, traceRbWitnessTrace]; done)
  · (simp_all [initTraceRb, stepTraceRb, runTraceRb, ValidTraceRb, traceRbWitnessTrace]; done)
  · (simp_all [initTraceRb, stepTraceRb, runTraceRb, ValidTraceRb, traceRbWitnessTrace]; done)
  · (simp_all [initTraceRb, stepTraceRb, runTraceRb, ValidTraceRb, traceRbWitnessTrace]; done)
  · grind [ValidTraceRb, stepTraceRb]
  · grind [ValidTraceRb, stepTraceRb]
  · grind [ValidTraceRb, stepTraceRb]
  · grind [ValidTraceRb, stepTraceRb]
  · grind [ValidTraceRb, stepTraceRb]
  · grind [ValidTraceRb, stepTraceRb]
  · grind [ValidTraceRb, stepTraceRb]
  · grind [ValidTraceRb, stepTraceRb]
  · rfl
  · rfl
  · rfl
  · rfl
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTraceRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTraceRb]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTraceRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTraceRb]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTraceRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTraceRb]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTraceRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTraceRb]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTraceRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTraceRb]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTraceRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTraceRb]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTraceRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTraceRb]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTraceRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTraceRb]) <;> (repeat' split) <;> first | rfl | grind []))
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
