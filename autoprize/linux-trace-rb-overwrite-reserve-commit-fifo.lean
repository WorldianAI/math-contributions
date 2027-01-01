/-
  AutoPrize (autoprize.org), problem linux-trace-rb-overwrite-reserve-commit-fifo
  Accepted 2026-12-31, proof id 59814, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem StrictlyIncSeq_so (a : TraceEv) (l : List TraceEv) : StrictlyIncSeq (a :: l) ↔ (∀ x ∈ l, a.seq < x.seq) ∧ StrictlyIncSeq l := by
  induction l generalizing a <;> first | grind [StrictlyIncSeq] | grind (splits := 20) [StrictlyIncSeq, Option.isSome]
theorem StrictlyIncSeq_st (a : TraceEv) (l : List TraceEv) (h : StrictlyIncSeq (a :: l)) : StrictlyIncSeq l := by
  induction l <;> first | grind [StrictlyIncSeq] | grind (splits := 20) [StrictlyIncSeq, Option.isSome]
theorem StrictlyIncSeq_sa (b : TraceEv) (l : List TraceEv) (h : StrictlyIncSeq l) (h2 : ∀ x ∈ l, x.seq < b.seq) : StrictlyIncSeq (l ++ [b]) := by
  induction l <;> first | grind [StrictlyIncSeq, StrictlyIncSeq_so] | grind (splits := 20) [StrictlyIncSeq, StrictlyIncSeq_so, Option.isSome]
--w90
theorem ts (a : TraceEv) (l : List TraceEv) (h : StrictlyIncSeq (a :: l)) : StrictlyIncSeq l := by
  cases l with
  | nil => trivial
  | cons b t => exact h.2
theorem sa (l : List TraceEv) (e : TraceEv) (h : StrictlyIncSeq l) (h2 : ∀ x ∈ l, x.seq < e.seq) : StrictlyIncSeq (l ++ [e]) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => exact ⟨h2 a (by simp), trivial⟩
    | cons b r => exact ⟨h.1, ih h.2 (fun x hx => h2 x (by simp [hx]))⟩

theorem step_ok (s : TraceRbState) (op : TraceRbOp) (h : ValidTraceRb s) : ValidTraceRb (stepTraceRb s op) := by
  simp only [ValidTraceRb] at h
  cases op <;> (try simp only [stepTraceRb]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidTraceRb]); (repeat' apply And.intro) <;> first | omega | grind [ValidTraceRb, ringCap, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa] | grind (splits := 20) [ValidTraceRb, Option.isSome, ringCap, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa] | (simp_all; done) | ((cases hq0 : s.reserved <;> cases hq1 : s.lastRead) <;> simp_all [Option.isSome] <;> grind [ValidTraceRb, ringCap, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]) | ((cases hq0 : s.reserved <;> cases hq1 : s.lastRead) <;> grind [ValidTraceRb, Option.isSome, ringCap, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]) | (simp_all [Option.isSome]; grind [ringCap, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]) | grind (splits := 25) (ematch := 10) [ValidTraceRb, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, ringCap, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]))
theorem run_ok (ops : List TraceRbOp) : ∀ s, ValidTraceRb s → ValidTraceRb (runTraceRb s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidTraceRb (initTraceRb ) := by
  first | (simp [ValidTraceRb, initTraceRb, ringCap, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]; done) | grind [ValidTraceRb, initTraceRb, ringCap, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa] | (simp [ValidTraceRb, initTraceRb, ringCap, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]; omega)
theorem reach_ok  (ops : List TraceRbOp) : ValidTraceRb (runTraceRb (initTraceRb ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runTraceRb (initTraceRb ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTraceRb, initTraceRb, ringCap, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]; done) | grind [ValidTraceRb, initTraceRb, ringCap, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa] | (simp [ValidTraceRb, initTraceRb, ringCap, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]; omega))
  · grind [ValidTraceRb, stepTraceRb, ringCap, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]
  · grind [ValidTraceRb, stepTraceRb, ringCap, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]
  · grind [ValidTraceRb, stepTraceRb, ringCap, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]
  · grind [ValidTraceRb, stepTraceRb, ringCap, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]
  · grind [ValidTraceRb, stepTraceRb, ringCap, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]
  · grind [ValidTraceRb, stepTraceRb, ringCap, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]
  · (simp_all [ringCap, StrictlyIncSeq, initTraceRb, stepTraceRb, runTraceRb, ValidTraceRb, traceRbWitnessTrace, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]; done)
  · (simp_all [ringCap, StrictlyIncSeq, initTraceRb, stepTraceRb, runTraceRb, ValidTraceRb, traceRbWitnessTrace, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]; done)
  · grind [ValidTraceRb, stepTraceRb, ringCap, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]
  · grind [ValidTraceRb, stepTraceRb, ringCap, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTraceRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [ringCap, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTraceRb]) <;> (repeat' split) <;> first | rfl | grind [ringCap, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTraceRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [ringCap, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTraceRb]) <;> (repeat' split) <;> first | rfl | grind [ringCap, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTraceRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [ringCap, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTraceRb]) <;> (repeat' split) <;> first | rfl | grind [ringCap, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTraceRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [ringCap, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTraceRb]) <;> (repeat' split) <;> first | rfl | grind [ringCap, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTraceRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [ringCap, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTraceRb]) <;> (repeat' split) <;> first | rfl | grind [ringCap, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, ts, sa]))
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
