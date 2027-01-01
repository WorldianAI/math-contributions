/-
  AutoPrize (autoprize.org), problem linux-bpf-devmap-bulk-queue-flush-fsm
  Accepted 2026-12-30, proof id 59607, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem lossless (ops : List DevmapBqOp) : ∀ s, s.q.length ≤ bulkSize → AllLossless ops → (runDevmapBq s ops).dropped = s.dropped ∧ (runDevmapBq s ops).txLog ++ (runDevmapBq s ops).q = s.txLog ++ s.q ++ tracePkts ops := by
  induction ops with
  | nil => intro s _ _; simp [runDevmapBq, tracePkts]
  | cons a t ih =>
    intro s hq h
    cases a with
    | devTeardown => exact h.elim
    | enqueue p b =>
      have hb : s.q.length ≤ b := Nat.le_trans hq h.1
      have := ih (stepDevmapBq s (.enqueue p b)) (by simp only [stepDevmapBq]; split <;> simp [bulkSize] at * <;> omega) h.2
      simp only [runDevmapBq, tracePkts]
      rw [this.1, this.2]
      simp only [stepDevmapBq]; split <;> simp [List.take_of_length_le hb]
    | xmitAll b =>
      have hb : s.q.length ≤ b := Nat.le_trans hq h.1
      have := ih (stepDevmapBq s (.xmitAll b)) (by simp only [stepDevmapBq]; split <;> simp [bulkSize] at * <;> omega) h.2
      simp only [runDevmapBq, tracePkts]
      rw [this.1, this.2]
      simp only [stepDevmapBq]; split
      · simp
      · simp [List.take_of_length_le hb]
--nohint lossless

theorem step_ok (s : DevmapBqState) (op : DevmapBqOp) (h : ValidDevmapBq s) : ValidDevmapBq (stepDevmapBq s op) := by
  simp only [ValidDevmapBq] at h
  cases op <;> (try simp only [stepDevmapBq]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidDevmapBq]); (repeat' apply And.intro) <;> first | omega | grind [ValidDevmapBq, bulkSize, tracePkts, AllLossless] | grind (splits := 20) [ValidDevmapBq, Option.isSome, bulkSize, tracePkts, AllLossless] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidDevmapBq, bulkSize, tracePkts, AllLossless]) | ((skip) <;> grind [ValidDevmapBq, Option.isSome, bulkSize, tracePkts, AllLossless]) | (simp_all [Option.isSome]; grind [bulkSize, tracePkts, AllLossless]) | grind (splits := 25) (ematch := 10) [ValidDevmapBq, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, bulkSize, tracePkts, AllLossless]))
theorem run_ok (ops : List DevmapBqOp) : ∀ s, ValidDevmapBq s → ValidDevmapBq (runDevmapBq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidDevmapBq (initDevmapBq ) := by
  first | (simp [ValidDevmapBq, initDevmapBq, bulkSize, tracePkts, AllLossless]; done) | grind [ValidDevmapBq, initDevmapBq, bulkSize, tracePkts, AllLossless] | (simp [ValidDevmapBq, initDevmapBq, bulkSize, tracePkts, AllLossless]; omega)
theorem reach_ok  (ops : List DevmapBqOp) : ValidDevmapBq (runDevmapBq (initDevmapBq ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runDevmapBq (initDevmapBq ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDevmapBq, initDevmapBq, bulkSize, tracePkts, AllLossless]; done) | grind [ValidDevmapBq, initDevmapBq, bulkSize, tracePkts, AllLossless] | (simp [ValidDevmapBq, initDevmapBq, bulkSize, tracePkts, AllLossless]; omega))
  · exact (lossless _ _ (by decide) ‹_›).1
  · exact (lossless _ _ (by decide) ‹_›).2
  · (simp_all [bulkSize, initDevmapBq, stepDevmapBq, runDevmapBq, tracePkts, AllLossless, ValidDevmapBq, devmapWitnessOps]; done)
  · (simp_all [bulkSize, initDevmapBq, stepDevmapBq, runDevmapBq, tracePkts, AllLossless, ValidDevmapBq, devmapWitnessOps]; done)
  · (simp_all [bulkSize, initDevmapBq, stepDevmapBq, runDevmapBq, tracePkts, AllLossless, ValidDevmapBq, devmapWitnessOps]; done)
  · (simp_all [bulkSize, initDevmapBq, stepDevmapBq, runDevmapBq, tracePkts, AllLossless, ValidDevmapBq, devmapWitnessOps]; done)
  · (simp_all [bulkSize, initDevmapBq, stepDevmapBq, runDevmapBq, tracePkts, AllLossless, ValidDevmapBq, devmapWitnessOps]; done)
  · (simp_all [bulkSize, initDevmapBq, stepDevmapBq, runDevmapBq, tracePkts, AllLossless, ValidDevmapBq, devmapWitnessOps]; done)
  · (simp_all [bulkSize, initDevmapBq, stepDevmapBq, runDevmapBq, tracePkts, AllLossless, ValidDevmapBq, devmapWitnessOps]; done)
  · (simp_all [bulkSize, initDevmapBq, stepDevmapBq, runDevmapBq, tracePkts, AllLossless, ValidDevmapBq, devmapWitnessOps]; done)
  · (simp_all [bulkSize, initDevmapBq, stepDevmapBq, runDevmapBq, tracePkts, AllLossless, ValidDevmapBq, devmapWitnessOps]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDevmapBq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [bulkSize, tracePkts, AllLossless])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDevmapBq]) <;> (repeat' split) <;> first | rfl | grind [bulkSize, tracePkts, AllLossless]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDevmapBq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [bulkSize, tracePkts, AllLossless])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDevmapBq]) <;> (repeat' split) <;> first | rfl | grind [bulkSize, tracePkts, AllLossless]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDevmapBq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [bulkSize, tracePkts, AllLossless])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDevmapBq]) <;> (repeat' split) <;> first | rfl | grind [bulkSize, tracePkts, AllLossless]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDevmapBq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [bulkSize, tracePkts, AllLossless])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDevmapBq]) <;> (repeat' split) <;> first | rfl | grind [bulkSize, tracePkts, AllLossless]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDevmapBq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [bulkSize, tracePkts, AllLossless])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDevmapBq]) <;> (repeat' split) <;> first | rfl | grind [bulkSize, tracePkts, AllLossless]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDevmapBq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [bulkSize, tracePkts, AllLossless])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDevmapBq]) <;> (repeat' split) <;> first | rfl | grind [bulkSize, tracePkts, AllLossless]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
