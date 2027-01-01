/-
  AutoPrize (autoprize.org), problem linux-bpf-cpumap-kthread-q-fsm
  Accepted 2026-12-30, proof id 59506, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : CpuMapState) (op : CpuMapOp) (h : ValidCpuMap s) : ValidCpuMap (stepCpuMap s op) := by
  simp only [ValidCpuMap] at h
  cases op <;> (try simp only [stepCpuMap]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidCpuMap]); (repeat' apply And.intro) <;> first | omega | grind [ValidCpuMap] | grind (splits := 20) [ValidCpuMap, Option.isSome, cases CpuMapPhase] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List CpuMapOp) : ∀ s, ValidCpuMap s → ValidCpuMap (runCpuMap s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (qcap : Nat) : ValidCpuMap (initCpuMap qcap) := by
  first | (simp [ValidCpuMap, initCpuMap]; done) | grind [ValidCpuMap, initCpuMap] | (simp [ValidCpuMap, initCpuMap]; omega)
theorem reach_ok (qcap : Nat) (ops : List CpuMapOp) : ValidCpuMap (runCpuMap (initCpuMap qcap) ops) := run_ok ops _ (init_ok qcap)
grind_pattern reach_ok => runCpuMap (initCpuMap qcap) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidCpuMap, initCpuMap]; done) | grind [ValidCpuMap, initCpuMap] | (simp [ValidCpuMap, initCpuMap]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runCpuMap]
       | cons op t ih =>
         simp only [runCpuMap] at *
         have h1 := ih (stepCpuMap s op)
         cases op <;> simp only [stepCpuMap] at * <;> (repeat' split at *) <;> first | omega | grind [ValidCpuMap])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runCpuMap]
       | cons op t ih =>
         simp only [runCpuMap] at *
         have h1 := ih (stepCpuMap s op)
         cases op <;> simp only [stepCpuMap] at * <;> (repeat' split at *) <;> first | omega | grind [ValidCpuMap])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runCpuMap]
       | cons op t ih =>
         simp only [runCpuMap] at *
         have h1 := ih (stepCpuMap s op)
         cases op <;> simp only [stepCpuMap] at * <;> (repeat' split at *) <;> first | omega | grind [ValidCpuMap])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runCpuMap]
       | cons op t ih =>
         simp only [runCpuMap] at *
         have h1 := ih (stepCpuMap s op)
         cases op <;> simp only [stepCpuMap] at * <;> (repeat' split at *) <;> first | omega | grind [ValidCpuMap])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runCpuMap]
       | cons op t ih =>
         simp only [runCpuMap] at *
         have h1 := ih (stepCpuMap s op)
         cases op <;> simp only [stepCpuMap] at * <;> (repeat' split at *) <;> first | omega | grind [ValidCpuMap])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runCpuMap]
       | cons op t ih =>
         simp only [runCpuMap] at *
         have h1 := ih (stepCpuMap s op)
         cases op <;> simp only [stepCpuMap] at * <;> (repeat' split at *) <;> first | omega | grind [ValidCpuMap])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runCpuMap]
       | cons op t ih =>
         simp only [runCpuMap] at *
         have h1 := ih (stepCpuMap s op)
         cases op <;> simp only [stepCpuMap] at * <;> (repeat' split at *) <;> first | omega | grind [ValidCpuMap])
  · grind [ValidCpuMap, stepCpuMap]
  · grind [ValidCpuMap, stepCpuMap]
  · grind [ValidCpuMap, stepCpuMap]
  · (simp_all [initCpuMap, stepCpuMap, runCpuMap, ValidCpuMap, cpuMapWitnessOps]; done)
  · (simp_all [initCpuMap, stepCpuMap, runCpuMap, ValidCpuMap, cpuMapWitnessOps]; done)
  · (simp_all [initCpuMap, stepCpuMap, runCpuMap, ValidCpuMap, cpuMapWitnessOps]; done)
  · (simp_all [initCpuMap, stepCpuMap, runCpuMap, ValidCpuMap, cpuMapWitnessOps]; done)
  · (simp_all [initCpuMap, stepCpuMap, runCpuMap, ValidCpuMap, cpuMapWitnessOps]; done)
  · (simp_all [initCpuMap, stepCpuMap, runCpuMap, ValidCpuMap, cpuMapWitnessOps]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCpuMap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCpuMap]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCpuMap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCpuMap]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCpuMap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCpuMap]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCpuMap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCpuMap]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCpuMap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCpuMap]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCpuMap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCpuMap]) <;> (repeat' split) <;> first | rfl | grind []))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
