/-
  AutoPrize (autoprize.org), problem linux-fs-aio-ring-ctx-submit-complete-destroy-safety
  Accepted 2026-12-30, proof id 59489, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem dead_mono (ops : List AioCtxOp) : ∀ s, s.dead = true → (runAioCtx s ops).reqsActive ≤ s.reqsActive := by
  induction ops with
  | nil => intro s h; exact Nat.le_refl _
  | cons a t ih =>
    intro s h
    refine Nat.le_trans (ih _ ?_) ?_ <;> cases a <;> simp only [stepAioCtx] <;> (repeat' split) <;> first | assumption | exact Nat.le_refl _ | exact Nat.sub_le _ _ | simp_all
--nohint dead_mono

theorem step_ok (s : AioCtxState) (op : AioCtxOp) (h : ValidAioCtx s) : ValidAioCtx (stepAioCtx s op) := by
  simp only [ValidAioCtx] at h
  cases op <;> (try simp only [stepAioCtx]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidAioCtx]); (repeat' apply And.intro) <;> first | omega | grind [ValidAioCtx] | grind (splits := 20) [ValidAioCtx, Option.isSome] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List AioCtxOp) : ∀ s, ValidAioCtx s → ValidAioCtx (runAioCtx s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidAioCtx (initAioCtx ) := by
  first | (simp [ValidAioCtx, initAioCtx]; done) | grind [ValidAioCtx, initAioCtx] | (simp [ValidAioCtx, initAioCtx]; omega)
theorem reach_ok  (ops : List AioCtxOp) : ValidAioCtx (runAioCtx (initAioCtx ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runAioCtx (initAioCtx ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidAioCtx, initAioCtx]; done) | grind [ValidAioCtx, initAioCtx] | (simp [ValidAioCtx, initAioCtx]; omega))
  · (simp_all [initAioCtx, stepAioCtx, runAioCtx, ValidAioCtx, aioCtxWitnessTrace]; done)
  · (simp_all [initAioCtx, stepAioCtx, runAioCtx, ValidAioCtx, aioCtxWitnessTrace]; done)
  · (simp_all [initAioCtx, stepAioCtx, runAioCtx, ValidAioCtx, aioCtxWitnessTrace]; done)
  · grind [ValidAioCtx, stepAioCtx]
  · grind [ValidAioCtx, stepAioCtx]
  · grind [ValidAioCtx, stepAioCtx]
  · grind [ValidAioCtx, stepAioCtx]
  · grind [ValidAioCtx, stepAioCtx]
  · rfl
  · grind [ValidAioCtx, stepAioCtx]
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runAioCtx]
       | cons op t ih =>
         simp only [runAioCtx] at *
         have h1 := ih (stepAioCtx s op)
         cases op <;> simp only [stepAioCtx] at * <;> (repeat' split at *) <;> first | omega | grind [ValidAioCtx])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runAioCtx]
       | cons op t ih =>
         simp only [runAioCtx] at *
         have h1 := ih (stepAioCtx s op)
         cases op <;> simp only [stepAioCtx] at * <;> (repeat' split at *) <;> first | omega | grind [ValidAioCtx])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAioCtx]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAioCtx]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAioCtx]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAioCtx]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAioCtx]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAioCtx]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAioCtx]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAioCtx]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAioCtx]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAioCtx]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAioCtx]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAioCtx]) <;> (repeat' split) <;> first | rfl | grind []))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
