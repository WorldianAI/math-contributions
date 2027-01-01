/-
  AutoPrize (autoprize.org), problem linux-drivers-drm-sched-credit-tdr-fsm
  Accepted 2026-12-30, proof id 59511, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem AllJobsPosCredits_mem (l : List GpuJob) (e : GpuJob) (h : AllJobsPosCredits l) (hm : e ∈ l) : 0 < e.credits := by
  induction l <;> first | grind [AllJobsPosCredits] | grind (splits := 20) [AllJobsPosCredits, Option.isSome]
theorem sumCredits_append (l m : List GpuJob) : sumCredits (l ++ m) = sumCredits l + sumCredits m := by
  induction l <;> first | grind [sumCredits] | grind (splits := 20) [sumCredits, Option.isSome]
theorem AllJobsPosCredits_append (l m : List GpuJob) : AllJobsPosCredits (l ++ m) ↔ AllJobsPosCredits l ∧ AllJobsPosCredits m := by
  induction l <;> first | grind [AllJobsPosCredits] | grind (splits := 20) [AllJobsPosCredits, Option.isSome]
theorem AllJobsPosCredits_cat (l m : List GpuJob) : AllJobsPosCredits (l ++ m) ↔ AllJobsPosCredits l ∧ AllJobsPosCredits m := by
  induction l <;> first | grind [AllJobsPosCredits] | grind (splits := 20) [AllJobsPosCredits, Option.isSome]
theorem AllJobsBelowNext_cat (k : Nat) (l m : List GpuJob) : AllJobsBelowNext k (l ++ m) ↔ AllJobsBelowNext k l ∧ AllJobsBelowNext k m := by
  induction l <;> first | grind [AllJobsBelowNext] | grind (splits := 20) [AllJobsBelowNext, Option.isSome]
theorem AllJobsBelowNext_mono (k j : Nat) (l : List GpuJob) (h : AllJobsBelowNext k l) (hj : k ≤ j) : AllJobsBelowNext j l := by
  induction l <;> first | grind [AllJobsBelowNext] | grind (splits := 20) [AllJobsBelowNext, Option.isSome]
theorem AllJobsBelowNext_lt_jobId (k : Nat) (l : List GpuJob) (e : GpuJob) (h : AllJobsBelowNext k l) (hm : e ∈ l) : e.jobId < k := by
  induction l <;> first | grind [AllJobsBelowNext] | grind (splits := 20) [AllJobsBelowNext, Option.isSome]
theorem sumCredits_app_add  (l m : List GpuJob) : sumCredits  (l ++ m) = sumCredits  l + sumCredits  m := by
  induction l <;> first | grind [sumCredits] | grind (splits := 20) [sumCredits, Option.isSome]
theorem step_ok (s : DrmSchedState) (op : DrmSchedOp) (h : ValidDrmSched s) : ValidDrmSched (stepDrmSched s op) := by
  simp only [ValidDrmSched] at h
  cases op <;> (try simp only [stepDrmSched]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidDrmSched]); (repeat' apply And.intro) <;> first | omega | grind [ValidDrmSched, sumCredits, AllJobsPosCredits, AllJobsBelowNext, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add] | grind (splits := 20) [ValidDrmSched, Option.isSome, sumCredits, AllJobsPosCredits, AllJobsBelowNext, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add] | (simp_all; done) | (simp_all [Option.isSome]; grind [sumCredits, AllJobsPosCredits, AllJobsBelowNext, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add])))
theorem run_ok (ops : List DrmSchedOp) : ∀ s, ValidDrmSched s → ValidDrmSched (runDrmSched s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cl : Nat) : ValidDrmSched (initDrmSched cl) := by
  first | (simp [ValidDrmSched, initDrmSched, sumCredits, AllJobsPosCredits, AllJobsBelowNext, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add]; done) | grind [ValidDrmSched, initDrmSched, sumCredits, AllJobsPosCredits, AllJobsBelowNext, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add] | (simp [ValidDrmSched, initDrmSched, sumCredits, AllJobsPosCredits, AllJobsBelowNext, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add]; omega)
theorem reach_ok (cl : Nat) (ops : List DrmSchedOp) : ValidDrmSched (runDrmSched (initDrmSched cl) ops) := run_ok ops _ (init_ok cl)
grind_pattern reach_ok => runDrmSched (initDrmSched cl) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDrmSched, initDrmSched, sumCredits, AllJobsPosCredits, AllJobsBelowNext, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add]; done) | grind [ValidDrmSched, initDrmSched, sumCredits, AllJobsPosCredits, AllJobsBelowNext, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add] | (simp [ValidDrmSched, initDrmSched, sumCredits, AllJobsPosCredits, AllJobsBelowNext, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDrmSched]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumCredits, AllJobsPosCredits, AllJobsBelowNext, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDrmSched]) <;> (repeat' split) <;> first | rfl | grind [sumCredits, AllJobsPosCredits, AllJobsBelowNext, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDrmSched]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumCredits, AllJobsPosCredits, AllJobsBelowNext, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDrmSched]) <;> (repeat' split) <;> first | rfl | grind [sumCredits, AllJobsPosCredits, AllJobsBelowNext, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDrmSched]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumCredits, AllJobsPosCredits, AllJobsBelowNext, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDrmSched]) <;> (repeat' split) <;> first | rfl | grind [sumCredits, AllJobsPosCredits, AllJobsBelowNext, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDrmSched]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumCredits, AllJobsPosCredits, AllJobsBelowNext, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDrmSched]) <;> (repeat' split) <;> first | rfl | grind [sumCredits, AllJobsPosCredits, AllJobsBelowNext, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDrmSched]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumCredits, AllJobsPosCredits, AllJobsBelowNext, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDrmSched]) <;> (repeat' split) <;> first | rfl | grind [sumCredits, AllJobsPosCredits, AllJobsBelowNext, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDrmSched]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumCredits, AllJobsPosCredits, AllJobsBelowNext, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDrmSched]) <;> (repeat' split) <;> first | rfl | grind [sumCredits, AllJobsPosCredits, AllJobsBelowNext, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDrmSched]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumCredits, AllJobsPosCredits, AllJobsBelowNext, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDrmSched]) <;> (repeat' split) <;> first | rfl | grind [sumCredits, AllJobsPosCredits, AllJobsBelowNext, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDrmSched]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumCredits, AllJobsPosCredits, AllJobsBelowNext, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDrmSched]) <;> (repeat' split) <;> first | rfl | grind [sumCredits, AllJobsPosCredits, AllJobsBelowNext, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add]))
  · (simp_all [sumCredits, AllJobsPosCredits, AllJobsBelowNext, initDrmSched, stepDrmSched, runDrmSched, ValidDrmSched, drmSchedWitnessTrace, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add]; done)
  · (simp_all [sumCredits, AllJobsPosCredits, AllJobsBelowNext, initDrmSched, stepDrmSched, runDrmSched, ValidDrmSched, drmSchedWitnessTrace, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add]; done)
  · (simp_all [sumCredits, AllJobsPosCredits, AllJobsBelowNext, initDrmSched, stepDrmSched, runDrmSched, ValidDrmSched, drmSchedWitnessTrace, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add]; done)
  · grind [ValidDrmSched, stepDrmSched, sumCredits, AllJobsPosCredits, AllJobsBelowNext, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add]
  · grind [ValidDrmSched, stepDrmSched, sumCredits, AllJobsPosCredits, AllJobsBelowNext, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add]
  · grind [ValidDrmSched, stepDrmSched, sumCredits, AllJobsPosCredits, AllJobsBelowNext, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add]
  · (simp_all [sumCredits, AllJobsPosCredits, AllJobsBelowNext, initDrmSched, stepDrmSched, runDrmSched, ValidDrmSched, drmSchedWitnessTrace, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add]; done)
  · (simp_all [sumCredits, AllJobsPosCredits, AllJobsBelowNext, initDrmSched, stepDrmSched, runDrmSched, ValidDrmSched, drmSchedWitnessTrace, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add]; done)
  · (simp_all [sumCredits, AllJobsPosCredits, AllJobsBelowNext, initDrmSched, stepDrmSched, runDrmSched, ValidDrmSched, drmSchedWitnessTrace, AllJobsPosCredits_mem, sumCredits_append, AllJobsPosCredits_append, AllJobsPosCredits_cat, AllJobsBelowNext_cat, AllJobsBelowNext_mono, AllJobsBelowNext_lt_jobId, sumCredits_app_add]; done)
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
