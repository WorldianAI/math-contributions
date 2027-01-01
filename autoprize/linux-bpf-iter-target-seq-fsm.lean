/-
  AutoPrize (autoprize.org), problem linux-bpf-iter-target-seq-fsm
  Accepted 2026-12-30, proof id 59561, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : BpfIterState) (op : BpfIterOp) (h : ValidBpfIter s) : ValidBpfIter (stepBpfIter s op) := by
  simp only [ValidBpfIter] at h
  cases op <;> (try simp only [stepBpfIter]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidBpfIter]); (repeat' apply And.intro) <;> first | omega | grind [ValidBpfIter] | grind (splits := 20) [ValidBpfIter, Option.isSome, cases BpfIterPhase] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List BpfIterOp) : ∀ s, ValidBpfIter s → ValidBpfIter (runBpfIter s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (lcap scap : Nat) : ValidBpfIter (initBpfIter lcap scap) := by
  first | (simp [ValidBpfIter, initBpfIter]; done) | grind [ValidBpfIter, initBpfIter] | (simp [ValidBpfIter, initBpfIter]; omega)
theorem reach_ok (lcap scap : Nat) (ops : List BpfIterOp) : ValidBpfIter (runBpfIter (initBpfIter lcap scap) ops) := run_ok ops _ (init_ok lcap scap)
grind_pattern reach_ok => runBpfIter (initBpfIter lcap scap) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidBpfIter, initBpfIter]; done) | grind [ValidBpfIter, initBpfIter] | (simp [ValidBpfIter, initBpfIter]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runBpfIter]
       | cons op t ih =>
         simp only [runBpfIter] at *
         have h1 := ih (stepBpfIter s op)
         cases op <;> simp only [stepBpfIter] at * <;> (repeat' split at *) <;> first | omega | grind [ValidBpfIter])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runBpfIter]
       | cons op t ih =>
         simp only [runBpfIter] at *
         have h1 := ih (stepBpfIter s op)
         cases op <;> simp only [stepBpfIter] at * <;> (repeat' split at *) <;> first | omega | grind [ValidBpfIter])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runBpfIter]
       | cons op t ih =>
         simp only [runBpfIter] at *
         have h1 := ih (stepBpfIter s op)
         cases op <;> simp only [stepBpfIter] at * <;> (repeat' split at *) <;> first | omega | grind [ValidBpfIter])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runBpfIter]
       | cons op t ih =>
         simp only [runBpfIter] at *
         have h1 := ih (stepBpfIter s op)
         cases op <;> simp only [stepBpfIter] at * <;> (repeat' split at *) <;> first | omega | grind [ValidBpfIter])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runBpfIter]
       | cons op t ih =>
         simp only [runBpfIter] at *
         have h1 := ih (stepBpfIter s op)
         cases op <;> simp only [stepBpfIter] at * <;> (repeat' split at *) <;> first | omega | grind [ValidBpfIter])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runBpfIter]
       | cons op t ih =>
         simp only [runBpfIter] at *
         have h1 := ih (stepBpfIter s op)
         cases op <;> simp only [stepBpfIter] at * <;> (repeat' split at *) <;> first | omega | grind [ValidBpfIter])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runBpfIter]
       | cons op t ih =>
         simp only [runBpfIter] at *
         have h1 := ih (stepBpfIter s op)
         cases op <;> simp only [stepBpfIter] at * <;> (repeat' split at *) <;> first | omega | grind [ValidBpfIter])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runBpfIter]
       | cons op t ih =>
         simp only [runBpfIter] at *
         have h1 := ih (stepBpfIter s op)
         cases op <;> simp only [stepBpfIter] at * <;> (repeat' split at *) <;> first | omega | grind [ValidBpfIter])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runBpfIter]
       | cons op t ih =>
         simp only [runBpfIter] at *
         have h1 := ih (stepBpfIter s op)
         cases op <;> simp only [stepBpfIter] at * <;> (repeat' split at *) <;> first | omega | grind [ValidBpfIter])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runBpfIter]
       | cons op t ih =>
         simp only [runBpfIter] at *
         have h1 := ih (stepBpfIter s op)
         cases op <;> simp only [stepBpfIter] at * <;> (repeat' split at *) <;> first | omega | grind [ValidBpfIter])
  · (simp_all [initBpfIter, stepBpfIter, runBpfIter, ValidBpfIter, bpfIterWitnessOps]; done)
  · (simp_all [initBpfIter, stepBpfIter, runBpfIter, ValidBpfIter, bpfIterWitnessOps]; done)
  · (simp_all [initBpfIter, stepBpfIter, runBpfIter, ValidBpfIter, bpfIterWitnessOps]; done)
  · (simp_all [initBpfIter, stepBpfIter, runBpfIter, ValidBpfIter, bpfIterWitnessOps]; done)
  · (simp_all [initBpfIter, stepBpfIter, runBpfIter, ValidBpfIter, bpfIterWitnessOps]; done)
  · (simp_all [initBpfIter, stepBpfIter, runBpfIter, ValidBpfIter, bpfIterWitnessOps]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfIter]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfIter]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfIter]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfIter]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfIter]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfIter]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfIter]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfIter]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfIter]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfIter]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfIter]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfIter]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfIter]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfIter]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfIter]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfIter]) <;> (repeat' split) <;> first | rfl | grind []))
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
