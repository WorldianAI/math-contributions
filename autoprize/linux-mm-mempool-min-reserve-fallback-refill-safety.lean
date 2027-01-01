/-
  AutoPrize (autoprize.org), problem linux-mm-mempool-min-reserve-fallback-refill-safety
  Accepted 2026-12-31, proof id 59693, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
--auto

theorem step_ok (s : MempoolState) (op : MempoolOp) (h : ValidMempool s) : ValidMempool (stepMempool s op) := by
  simp only [ValidMempool] at h
  cases op <;> (try simp only [stepMempool]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMempool]); (repeat' apply And.intro) <;> first | omega | grind [ValidMempool] | grind (splits := 20) [ValidMempool, Option.isSome] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidMempool]) | ((skip) <;> grind [ValidMempool, Option.isSome]) | (simp_all [Option.isSome]; grind []) | grind (splits := 25) (ematch := 10) [ValidMempool, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome]))
theorem run_ok (ops : List MempoolOp) : ∀ s, ValidMempool s → ValidMempool (runMempool s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidMempool (initMempool ) := by
  first | (simp [ValidMempool, initMempool]; done) | grind [ValidMempool, initMempool] | (simp [ValidMempool, initMempool]; omega)
theorem reach_ok  (ops : List MempoolOp) : ValidMempool (runMempool (initMempool ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runMempool (initMempool ) ops

theorem az18s (sz : MempoolState) (op : MempoolOp) (h : True) : (True) ∧ (sz.totalCapacity = (stepMempool sz op).totalCapacity) := by
  cases op <;> simp only [stepMempool] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [initMempool, stepMempool, runMempool, ValidMempool, mempoolWitnessTrace] | (rename_i xx _; cases xx <;> simp_all [initMempool, stepMempool, runMempool, ValidMempool, mempoolWitnessTrace]; done) | (rename_i xx _ _; cases xx <;> simp_all [initMempool, stepMempool, runMempool, ValidMempool, mempoolWitnessTrace]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [initMempool, stepMempool, runMempool, ValidMempool, mempoolWitnessTrace]; done)
theorem az18 (opsz : List MempoolOp) : ∀ sz : MempoolState, (True) → sz.totalCapacity = (runMempool sz opsz).totalCapacity := by
  induction opsz with
  | nil => intro sz h; simp only [runMempool] at * <;> first | (simp_all; done) | omega | grind | grind [initMempool, stepMempool, runMempool, ValidMempool, mempoolWitnessTrace]
  | cons op opsz ih =>
    intro sz h
    have h1 := az18s  sz op h
    have h2 := ih (stepMempool sz op) h1.1
    have h3 := h1.2
    simp only [runMempool] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az18s
--nohint az18

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMempool, initMempool]; done) | grind [ValidMempool, initMempool] | (simp [ValidMempool, initMempool]; omega))
  · (simp_all [initMempool, stepMempool, runMempool, ValidMempool, mempoolWitnessTrace]; done)
  · (simp_all [initMempool, stepMempool, runMempool, ValidMempool, mempoolWitnessTrace]; done)
  · (simp_all [initMempool, stepMempool, runMempool, ValidMempool, mempoolWitnessTrace]; done)
  · (simp_all [initMempool, stepMempool, runMempool, ValidMempool, mempoolWitnessTrace]; done)
  · (simp_all [initMempool, stepMempool, runMempool, ValidMempool, mempoolWitnessTrace]; done)
  · (simp_all [initMempool, stepMempool, runMempool, ValidMempool, mempoolWitnessTrace]; done)
  · (simp_all [initMempool, stepMempool, runMempool, ValidMempool, mempoolWitnessTrace]; done)
  · (simp_all [initMempool, stepMempool, runMempool, ValidMempool, mempoolWitnessTrace]; done)
  · (simp_all [initMempool, stepMempool, runMempool, ValidMempool, mempoolWitnessTrace]; done)
  · grind [ValidMempool, stepMempool]
  · grind [ValidMempool, stepMempool]
  · grind [ValidMempool, stepMempool]
  · grind [ValidMempool, stepMempool]
  · grind [ValidMempool, stepMempool]
  · grind [ValidMempool, stepMempool]
  · grind [ValidMempool, stepMempool]
  · grind [ValidMempool, stepMempool]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | assumption | grind [runMempool]
       | cons op t ih =>
         simp only [runMempool] at *
         have h1 := ih (stepMempool s op)
         cases op <;> simp only [stepMempool] at * <;> (repeat' split at *) <;> first | omega | grind [ValidMempool])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMempool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMempool]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMempool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMempool]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMempool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMempool]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMempool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMempool]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMempool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMempool]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMempool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMempool]) <;> (repeat' split) <;> first | rfl | grind []))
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
