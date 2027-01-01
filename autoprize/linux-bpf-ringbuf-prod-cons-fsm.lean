/-
  AutoPrize (autoprize.org), problem linux-bpf-ringbuf-prod-cons-fsm
  Accepted 2026-12-30, proof id 59517, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : RingBufState) (op : RingBufOp) (h : ValidRingBuf s) : ValidRingBuf (stepRingBuf s op) := by
  simp only [ValidRingBuf] at h
  cases op <;> (try simp only [stepRingBuf]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRingBuf]); (repeat' apply And.intro) <;> first | omega | grind [ValidRingBuf] | grind (splits := 20) [ValidRingBuf, Option.isSome, cases RingBufPhase] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List RingBufOp) : ∀ s, ValidRingBuf s → ValidRingBuf (runRingBuf s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (rsz : Nat) : ValidRingBuf (initRingBuf rsz) := by
  first | (simp [ValidRingBuf, initRingBuf]; done) | grind [ValidRingBuf, initRingBuf] | (simp [ValidRingBuf, initRingBuf]; omega)
theorem reach_ok (rsz : Nat) (ops : List RingBufOp) : ValidRingBuf (runRingBuf (initRingBuf rsz) ops) := run_ok ops _ (init_ok rsz)
grind_pattern reach_ok => runRingBuf (initRingBuf rsz) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRingBuf, initRingBuf]; done) | grind [ValidRingBuf, initRingBuf] | (simp [ValidRingBuf, initRingBuf]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runRingBuf]
       | cons op t ih =>
         simp only [runRingBuf] at *
         have h1 := ih (stepRingBuf s op)
         cases op <;> simp only [stepRingBuf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRingBuf])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runRingBuf]
       | cons op t ih =>
         simp only [runRingBuf] at *
         have h1 := ih (stepRingBuf s op)
         cases op <;> simp only [stepRingBuf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRingBuf])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runRingBuf]
       | cons op t ih =>
         simp only [runRingBuf] at *
         have h1 := ih (stepRingBuf s op)
         cases op <;> simp only [stepRingBuf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRingBuf])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runRingBuf]
       | cons op t ih =>
         simp only [runRingBuf] at *
         have h1 := ih (stepRingBuf s op)
         cases op <;> simp only [stepRingBuf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRingBuf])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runRingBuf]
       | cons op t ih =>
         simp only [runRingBuf] at *
         have h1 := ih (stepRingBuf s op)
         cases op <;> simp only [stepRingBuf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRingBuf])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runRingBuf]
       | cons op t ih =>
         simp only [runRingBuf] at *
         have h1 := ih (stepRingBuf s op)
         cases op <;> simp only [stepRingBuf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRingBuf])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runRingBuf]
       | cons op t ih =>
         simp only [runRingBuf] at *
         have h1 := ih (stepRingBuf s op)
         cases op <;> simp only [stepRingBuf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRingBuf])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runRingBuf]
       | cons op t ih =>
         simp only [runRingBuf] at *
         have h1 := ih (stepRingBuf s op)
         cases op <;> simp only [stepRingBuf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRingBuf])
  · (simp_all [initRingBuf, stepRingBuf, runRingBuf, ValidRingBuf, ringBufWitnessOps]; done)
  · (simp_all [initRingBuf, stepRingBuf, runRingBuf, ValidRingBuf, ringBufWitnessOps]; done)
  · (simp_all [initRingBuf, stepRingBuf, runRingBuf, ValidRingBuf, ringBufWitnessOps]; done)
  · grind [ValidRingBuf, stepRingBuf]
  · grind [ValidRingBuf, stepRingBuf]
  · grind [ValidRingBuf, stepRingBuf]
  · grind [ValidRingBuf, stepRingBuf]
  · grind [ValidRingBuf, stepRingBuf]
  · grind [ValidRingBuf, stepRingBuf]
  · grind [ValidRingBuf, stepRingBuf]
  · grind [ValidRingBuf, stepRingBuf]
  · grind [ValidRingBuf, stepRingBuf]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRingBuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRingBuf]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRingBuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRingBuf]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRingBuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRingBuf]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRingBuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRingBuf]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRingBuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRingBuf]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRingBuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRingBuf]) <;> (repeat' split) <;> first | rfl | grind []))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
