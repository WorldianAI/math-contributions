/-
  AutoPrize (autoprize.org), problem linux-trace-ring-buffer-overwrite-commit
  Accepted 2026-12-31, proof id 59815, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem StrictlyIncSeq_so (a : TraceEvent) (l : List TraceEvent) : StrictlyIncSeq (a :: l) ↔ (∀ x ∈ l, a.seq < x.seq) ∧ StrictlyIncSeq l := by
  induction l generalizing a <;> first | grind [StrictlyIncSeq] | grind (splits := 20) [StrictlyIncSeq, Option.isSome]
theorem StrictlyIncSeq_st (a : TraceEvent) (l : List TraceEvent) (h : StrictlyIncSeq (a :: l)) : StrictlyIncSeq l := by
  induction l <;> first | grind [StrictlyIncSeq] | grind (splits := 20) [StrictlyIncSeq, Option.isSome]
theorem StrictlyIncSeq_sa (b : TraceEvent) (l : List TraceEvent) (h : StrictlyIncSeq l) (h2 : ∀ x ∈ l, x.seq < b.seq) : StrictlyIncSeq (l ++ [b]) := by
  induction l <;> first | grind [StrictlyIncSeq, StrictlyIncSeq_so] | grind (splits := 20) [StrictlyIncSeq, StrictlyIncSeq_so, Option.isSome]
--w90
theorem ts (a : TraceEvent) (l : List TraceEvent) (h : StrictlyIncSeq (a :: l)) : StrictlyIncSeq l := by
  cases l with
  | nil => trivial
  | cons b t => exact h.2
theorem sa (l : List TraceEvent) (e : TraceEvent) (h : StrictlyIncSeq l) (h2 : ∀ x ∈ l, x.seq < e.seq) : StrictlyIncSeq (l ++ [e]) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => exact ⟨h2 a (by simp), trivial⟩
    | cons b r => exact ⟨h.1, ih h.2 (fun x hx => h2 x (by simp [hx]))⟩

theorem step_ok (s : RbState) (op : RbOp) (h : ValidRb s) : ValidRb (stepRb s op) := by
  simp only [ValidRb] at h
  cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRb]); (repeat' apply And.intro) <;> first | omega | grind [ValidRb, StrictlyIncSeq, optCount, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa] | grind (splits := 20) [ValidRb, Option.isSome, StrictlyIncSeq, optCount, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa] | (simp_all; done) | ((cases hq0 : s.reserved) <;> simp_all [Option.isSome] <;> grind [ValidRb, StrictlyIncSeq, optCount, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]) | ((cases hq0 : s.reserved) <;> grind [ValidRb, Option.isSome, StrictlyIncSeq, optCount, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]) | (simp_all [Option.isSome]; grind [StrictlyIncSeq, optCount, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]) | grind (splits := 25) (ematch := 10) [ValidRb, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, StrictlyIncSeq, optCount, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]))
theorem run_ok (ops : List RbOp) : ∀ s, ValidRb s → ValidRb (runRb s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidRb (initRb ) := by
  first | (simp [ValidRb, initRb, StrictlyIncSeq, optCount, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]; done) | grind [ValidRb, initRb, StrictlyIncSeq, optCount, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa] | (simp [ValidRb, initRb, StrictlyIncSeq, optCount, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]; omega)
theorem reach_ok  (ops : List RbOp) : ValidRb (runRb (initRb ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runRb (initRb ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRb, initRb, StrictlyIncSeq, optCount, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]; done) | grind [ValidRb, initRb, StrictlyIncSeq, optCount, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa] | (simp [ValidRb, initRb, StrictlyIncSeq, optCount, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]; omega))
  · grind [ValidRb, stepRb, StrictlyIncSeq, optCount, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]
  · (simp_all [StrictlyIncSeq, optCount, initRb, stepRb, runRb, ValidRb, rbWitnessTrace, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]; done)
  · (simp_all [StrictlyIncSeq, optCount, initRb, stepRb, runRb, ValidRb, rbWitnessTrace, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]; done)
  · (simp_all [StrictlyIncSeq, optCount, initRb, stepRb, runRb, ValidRb, rbWitnessTrace, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]; done)
  · (simp_all [StrictlyIncSeq, optCount, initRb, stepRb, runRb, ValidRb, rbWitnessTrace, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]; done)
  · (simp_all [StrictlyIncSeq, optCount, initRb, stepRb, runRb, ValidRb, rbWitnessTrace, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]; done)
  · (simp_all [StrictlyIncSeq, optCount, initRb, stepRb, runRb, ValidRb, rbWitnessTrace, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]; done)
  · (simp_all [StrictlyIncSeq, optCount, initRb, stepRb, runRb, ValidRb, rbWitnessTrace, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]; done)
  · (simp_all [StrictlyIncSeq, optCount, initRb, stepRb, runRb, ValidRb, rbWitnessTrace, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]; done)
  · (simp_all [StrictlyIncSeq, optCount, initRb, stepRb, runRb, ValidRb, rbWitnessTrace, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [StrictlyIncSeq, optCount, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [StrictlyIncSeq, optCount, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [StrictlyIncSeq, optCount, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [StrictlyIncSeq, optCount, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [StrictlyIncSeq, optCount, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [StrictlyIncSeq, optCount, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [StrictlyIncSeq, optCount, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [StrictlyIncSeq, optCount, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [StrictlyIncSeq, optCount, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [StrictlyIncSeq, optCount, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]))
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
