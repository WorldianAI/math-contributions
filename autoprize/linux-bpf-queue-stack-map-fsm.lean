/-
  AutoPrize (autoprize.org), problem linux-bpf-queue-stack-map-fsm
  Accepted 2026-12-31, proof id 59655, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem pl (l : List Nat) (x : Nat) : popLastNat (l ++ [x]) = some (x, l) := by
  induction l with
  | nil => rfl
  | cons a t ih => cases t with
                   | nil => rfl
                   | cons b t => simp only [List.cons_append, popLastNat] at ih ⊢; rw [ih]
theorem pe (l : List Nat) (x : Nat) (r : List Nat) (h : popLastNat l = some (x, r)) : l.length = r.length + 1 := by
  rcases List.eq_nil_or_concat l with e | ⟨r2, y, e⟩
  · subst e; simp [popLastNat] at h
  · subst e; simp only [List.concat_eq_append, pl] at h; simp at h; simp [h.2]
theorem mn (s : QsState) (op : QsOp) : s.pushed ≤ (stepQs s op).pushed ∧ s.popped ≤ (stepQs s op).popped ∧ s.overwritten ≤ (stepQs s op).overwritten ∧ s.fullRejects ≤ (stepQs s op).fullRejects := by
  cases op <;> simp only [stepQs] <;> (repeat' split) <;> simp
theorem mr (ops : List QsOp) : ∀ s, s.pushed ≤ (runQs s ops).pushed ∧ s.popped ≤ (runQs s ops).popped ∧ s.overwritten ≤ (runQs s ops).overwritten ∧ s.fullRejects ≤ (runQs s ops).fullRejects := by
  induction ops with
  | nil => intro s; simp [runQs]
  | cons a t ih => intro s; have := ih (stepQs s a); have := mn s a; simp only [runQs]; omega
--nohint mn
--nohint mr

theorem step_ok (s : QsState) (op : QsOp) (h : ValidQs s) : ValidQs (stepQs s op) := by
  simp only [ValidQs] at h
  cases op <;> (try simp only [stepQs]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidQs]); (repeat' apply And.intro) <;> first | omega | grind [ValidQs, popLastNat, peekElem, pl, pe] | grind (splits := 20) [ValidQs, Option.isSome, popLastNat, peekElem, pl, pe, cases QsMode] | (simp_all; done) | ((cases hq0 : s.mode <;> cases hq1 : s.lastOut) <;> simp_all [Option.isSome] <;> grind [ValidQs, popLastNat, peekElem, pl, pe, cases QsMode]) | ((cases hq0 : s.mode <;> cases hq1 : s.lastOut) <;> grind [ValidQs, Option.isSome, popLastNat, peekElem, pl, pe, cases QsMode]) | (simp_all [Option.isSome]; grind [popLastNat, peekElem, pl, pe]) | grind (splits := 25) (ematch := 10) [ValidQs, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, popLastNat, peekElem, pl, pe, cases QsMode]))
theorem run_ok (ops : List QsOp) : ∀ s, ValidQs s → ValidQs (runQs s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (mode : QsMode) (capIn : Nat) : ValidQs (initQs mode capIn) := by
  first | (simp [ValidQs, initQs, popLastNat, peekElem, pl, pe]; done) | grind [ValidQs, initQs, popLastNat, peekElem, pl, pe] | (simp [ValidQs, initQs, popLastNat, peekElem, pl, pe]; omega)
theorem reach_ok (mode : QsMode) (capIn : Nat) (ops : List QsOp) : ValidQs (runQs (initQs mode capIn) ops) := run_ok ops _ (init_ok mode capIn)
grind_pattern reach_ok => runQs (initQs mode capIn) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidQs, initQs, popLastNat, peekElem, pl, pe]; done) | grind [ValidQs, initQs, popLastNat, peekElem, pl, pe] | (simp [ValidQs, initQs, popLastNat, peekElem, pl, pe]; omega))
  · (simp_all [popLastNat, peekElem, initQs, stepQs, runQs, ValidQs, qsWitnessOps, pl, pe]; done)
  · (simp_all [popLastNat, peekElem, initQs, stepQs, runQs, ValidQs, qsWitnessOps, pl, pe]; done)
  · (simp_all [popLastNat, peekElem, initQs, stepQs, runQs, ValidQs, qsWitnessOps, pl, pe]; done)
  · (simp_all [popLastNat, peekElem, initQs, stepQs, runQs, ValidQs, qsWitnessOps, pl, pe]; done)
  · (simp_all [popLastNat, peekElem, initQs, stepQs, runQs, ValidQs, qsWitnessOps, pl, pe]; done)
  · (simp_all [popLastNat, peekElem, initQs, stepQs, runQs, ValidQs, qsWitnessOps, pl, pe]; done)
  · (simp_all [popLastNat, peekElem, initQs, stepQs, runQs, ValidQs, qsWitnessOps, pl, pe]; done)
  · (simp_all [popLastNat, peekElem, initQs, stepQs, runQs, ValidQs, qsWitnessOps, pl, pe]; done)
  · (simp_all [popLastNat, peekElem, initQs, stepQs, runQs, ValidQs, qsWitnessOps, pl, pe]; done)
  · (simp_all [popLastNat, peekElem, initQs, stepQs, runQs, ValidQs, qsWitnessOps, pl, pe]; done)
  · (simp_all [popLastNat, peekElem, initQs, stepQs, runQs, ValidQs, qsWitnessOps, pl, pe]; done)
  · (simp_all [popLastNat, peekElem, initQs, stepQs, runQs, ValidQs, qsWitnessOps, pl, pe]; done)
  · (simp_all [popLastNat, peekElem, initQs, stepQs, runQs, ValidQs, qsWitnessOps, pl, pe]; done)
  · (simp_all [popLastNat, peekElem, initQs, stepQs, runQs, ValidQs, qsWitnessOps, pl, pe]; done)
  · (simp_all [popLastNat, peekElem, initQs, stepQs, runQs, ValidQs, qsWitnessOps, pl, pe]; done)
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runQs, popLastNat, peekElem, pl, pe]
       | cons op t ih =>
         simp only [runQs] at *
         have h1 := ih (stepQs s op)
         cases op <;> simp only [stepQs] at * <;> (repeat' split at *) <;> first | omega | grind [ValidQs, popLastNat, peekElem, pl, pe])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runQs, popLastNat, peekElem, pl, pe]
       | cons op t ih =>
         simp only [runQs] at *
         have h1 := ih (stepQs s op)
         cases op <;> simp only [stepQs] at * <;> (repeat' split at *) <;> first | omega | grind [ValidQs, popLastNat, peekElem, pl, pe])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runQs, popLastNat, peekElem, pl, pe]
       | cons op t ih =>
         simp only [runQs] at *
         have h1 := ih (stepQs s op)
         cases op <;> simp only [stepQs] at * <;> (repeat' split at *) <;> first | omega | grind [ValidQs, popLastNat, peekElem, pl, pe])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runQs, popLastNat, peekElem, pl, pe]
       | cons op t ih =>
         simp only [runQs] at *
         have h1 := ih (stepQs s op)
         cases op <;> simp only [stepQs] at * <;> (repeat' split at *) <;> first | omega | grind [ValidQs, popLastNat, peekElem, pl, pe])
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
