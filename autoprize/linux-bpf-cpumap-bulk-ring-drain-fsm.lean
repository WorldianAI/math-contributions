/-
  AutoPrize (autoprize.org), problem linux-bpf-cpumap-bulk-ring-drain-fsm
  Accepted 2026-12-30, proof id 59606, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
--auto

theorem step_ok (s : CpuMapState) (op : CpuMapOp) (h : ValidCpuMap s) : ValidCpuMap (stepCpuMap s op) := by
  simp only [ValidCpuMap] at h
  cases op <;> (try simp only [stepCpuMap]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidCpuMap]); (repeat' apply And.intro) <;> first | omega | grind [ValidCpuMap, cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing] | grind (splits := 20) [ValidCpuMap, Option.isSome, cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidCpuMap, cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing]) | ((skip) <;> grind [ValidCpuMap, Option.isSome, cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing]) | (simp_all [Option.isSome]; grind [cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing]) | grind (splits := 25) (ematch := 10) [ValidCpuMap, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing]))
theorem run_ok (ops : List CpuMapOp) : ∀ s, ValidCpuMap s → ValidCpuMap (runCpuMap s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (q : Nat) : ValidCpuMap (initCpuMap q) := by
  first | (simp [ValidCpuMap, initCpuMap, cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing]; done) | grind [ValidCpuMap, initCpuMap, cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing] | (simp [ValidCpuMap, initCpuMap, cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing]; omega)
theorem reach_ok (q : Nat) (ops : List CpuMapOp) : ValidCpuMap (runCpuMap (initCpuMap q) ops) := run_ok ops _ (init_ok q)
grind_pattern reach_ok => runCpuMap (initCpuMap q) ops

theorem az10s (sz : CpuMapState) (op : CpuMapOp) (hv : ValidCpuMap sz) (h : (sz.online = false)) : (((stepCpuMap sz op).online = false)) ∧ ((stepCpuMap sz op).bq = []) := by
  cases op <;> simp only [stepCpuMap, ValidCpuMap] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [cpuMapBulkSize, cpuMapMaxQsize, initCpuMap, flushIntoRing, stepCpuMap, runCpuMap, ValidCpuMap, cpumapWitnessOps] | (rename_i xx _; cases xx <;> simp_all [cpuMapBulkSize, cpuMapMaxQsize, initCpuMap, flushIntoRing, stepCpuMap, runCpuMap, ValidCpuMap, cpumapWitnessOps]; done) | (rename_i xx _ _; cases xx <;> simp_all [cpuMapBulkSize, cpuMapMaxQsize, initCpuMap, flushIntoRing, stepCpuMap, runCpuMap, ValidCpuMap, cpumapWitnessOps]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [cpuMapBulkSize, cpuMapMaxQsize, initCpuMap, flushIntoRing, stepCpuMap, runCpuMap, ValidCpuMap, cpumapWitnessOps]; done)
theorem az10 (opsz : List CpuMapOp) : ∀ sz : CpuMapState, ValidCpuMap sz → ((sz.online = false)) → (runCpuMap sz opsz).bq = [] := by
  induction opsz with
  | nil => intro sz hv h; simp only [runCpuMap, ValidCpuMap] at *; first | (simp_all; done) | omega | grind
  | cons op opsz ih =>
    intro sz hv h
    have h1 := az10s  sz op hv h
    have h2 := ih (stepCpuMap sz op) (step_ok _ _ hv) h1.1
    have h3 := h1.2
    simp only [runCpuMap] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az10s
--nohint az10
theorem az11s (sz : CpuMapState) (op : CpuMapOp) (hv : ValidCpuMap sz) (h : (sz.online = false)) : (((stepCpuMap sz op).online = false)) ∧ ((stepCpuMap sz op).ring = []) := by
  cases op <;> simp only [stepCpuMap, ValidCpuMap] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [cpuMapBulkSize, cpuMapMaxQsize, initCpuMap, flushIntoRing, stepCpuMap, runCpuMap, ValidCpuMap, cpumapWitnessOps] | (rename_i xx _; cases xx <;> simp_all [cpuMapBulkSize, cpuMapMaxQsize, initCpuMap, flushIntoRing, stepCpuMap, runCpuMap, ValidCpuMap, cpumapWitnessOps]; done) | (rename_i xx _ _; cases xx <;> simp_all [cpuMapBulkSize, cpuMapMaxQsize, initCpuMap, flushIntoRing, stepCpuMap, runCpuMap, ValidCpuMap, cpumapWitnessOps]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [cpuMapBulkSize, cpuMapMaxQsize, initCpuMap, flushIntoRing, stepCpuMap, runCpuMap, ValidCpuMap, cpumapWitnessOps]; done)
theorem az11 (opsz : List CpuMapOp) : ∀ sz : CpuMapState, ValidCpuMap sz → ((sz.online = false)) → (runCpuMap sz opsz).ring = [] := by
  induction opsz with
  | nil => intro sz hv h; simp only [runCpuMap, ValidCpuMap] at *; first | (simp_all; done) | omega | grind
  | cons op opsz ih =>
    intro sz hv h
    have h1 := az11s  sz op hv h
    have h2 := ih (stepCpuMap sz op) (step_ok _ _ hv) h1.1
    have h3 := h1.2
    simp only [runCpuMap] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az11s
--nohint az11

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidCpuMap, initCpuMap, cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing]; done) | grind [ValidCpuMap, initCpuMap, cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing] | (simp [ValidCpuMap, initCpuMap, cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing]; omega))
  · (simp_all [cpuMapBulkSize, cpuMapMaxQsize, initCpuMap, flushIntoRing, stepCpuMap, runCpuMap, ValidCpuMap, cpumapWitnessOps]; done)
  · (simp_all [cpuMapBulkSize, cpuMapMaxQsize, initCpuMap, flushIntoRing, stepCpuMap, runCpuMap, ValidCpuMap, cpumapWitnessOps]; done)
  · (simp_all [cpuMapBulkSize, cpuMapMaxQsize, initCpuMap, flushIntoRing, stepCpuMap, runCpuMap, ValidCpuMap, cpumapWitnessOps]; done)
  · (simp_all [cpuMapBulkSize, cpuMapMaxQsize, initCpuMap, flushIntoRing, stepCpuMap, runCpuMap, ValidCpuMap, cpumapWitnessOps]; done)
  · (simp_all [cpuMapBulkSize, cpuMapMaxQsize, initCpuMap, flushIntoRing, stepCpuMap, runCpuMap, ValidCpuMap, cpumapWitnessOps]; done)
  · ((try simp only [stepCpuMap]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidCpuMap, stepCpuMap, cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing])
  · grind [ValidCpuMap, stepCpuMap, cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing]
  · grind [ValidCpuMap, stepCpuMap, cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing]
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runCpuMap, cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing]
       | cons op t ih =>
         simp only [runCpuMap] at *
         have h1 := ih (stepCpuMap s op)
         cases op <;> simp only [stepCpuMap] at * <;> (repeat' split at *) <;> first | omega | grind [ValidCpuMap, cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing])
  · apply az10 <;> first | assumption | trivial | (simp_all; done) | grind
  · apply az11 <;> first | assumption | trivial | (simp_all; done) | grind
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runCpuMap, cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing]
       | cons op t ih =>
         simp only [runCpuMap] at *
         have h1 := ih (stepCpuMap s op)
         cases op <;> simp only [stepCpuMap] at * <;> (repeat' split at *) <;> first | omega | grind [ValidCpuMap, cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing])
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runCpuMap, cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing]
       | cons op t ih =>
         simp only [runCpuMap] at *
         have h1 := ih (stepCpuMap s op)
         cases op <;> simp only [stepCpuMap] at * <;> (repeat' split at *) <;> first | omega | grind [ValidCpuMap, cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCpuMap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCpuMap]) <;> (repeat' split) <;> first | rfl | grind [cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCpuMap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCpuMap]) <;> (repeat' split) <;> first | rfl | grind [cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCpuMap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCpuMap]) <;> (repeat' split) <;> first | rfl | grind [cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCpuMap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCpuMap]) <;> (repeat' split) <;> first | rfl | grind [cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCpuMap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCpuMap]) <;> (repeat' split) <;> first | rfl | grind [cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCpuMap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCpuMap]) <;> (repeat' split) <;> first | rfl | grind [cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCpuMap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCpuMap]) <;> (repeat' split) <;> first | rfl | grind [cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCpuMap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCpuMap]) <;> (repeat' split) <;> first | rfl | grind [cpuMapBulkSize, cpuMapMaxQsize, flushIntoRing]))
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
