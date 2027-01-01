/-
  AutoPrize (autoprize.org), problem linux-trace-ring-buffer-subbuf-overwrite-consume
  Accepted 2026-12-31, proof id 59852, first solver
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
theorem so (a : TraceEvent) (l : List TraceEvent) : StrictlyIncSeq (a :: l) ↔ (∀ x ∈ l, a.seq < x.seq) ∧ StrictlyIncSeq l := by
  induction l generalizing a <;> grind [StrictlyIncSeq]
theorem sa (b : TraceEvent) (l : List TraceEvent) (h : StrictlyIncSeq l) (h2 : ∀ e ∈ l, e.seq < b.seq) : StrictlyIncSeq (l ++ [b]) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    simp only [List.cons_append, so] at *
    refine ⟨fun x hx => ?_, ih h.2 (fun e he => h2 e (by simp [he]))⟩
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · exact h.1 x hx
    · rw [hx]; exact h2 a (by simp)
theorem st (a : TraceEvent) (l : List TraceEvent) (h : StrictlyIncSeq (a :: l)) : StrictlyIncSeq l := ((so _ _).1 h).2
--nohint so

theorem step_ok (s : RbState) (op : RbOp) (h : ValidRb s) : ValidRb (stepRb s op) := by
  simp only [ValidRb] at h
  cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRb]); (repeat' apply And.intro) <;> first | omega | grind [ValidRb, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, sa, st] | grind (splits := 20) [ValidRb, Option.isSome, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, sa, st] | (simp_all; done) | ((cases hq0 : s.reserved <;> cases hq1 : s.lastRead) <;> simp_all [Option.isSome] <;> grind [ValidRb, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, sa, st]) | ((cases hq0 : s.reserved <;> cases hq1 : s.lastRead) <;> grind [ValidRb, Option.isSome, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, sa, st]) | (simp_all [Option.isSome]; grind [StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, sa, st]) | grind (splits := 25) (ematch := 10) [ValidRb, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, sa, st]))
theorem run_ok (ops : List RbOp) : ∀ s, ValidRb s → ValidRb (runRb s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) (overwrite : Bool) : ValidRb (initRb cap overwrite) := by
  first | (simp [ValidRb, initRb, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, sa, st]; done) | grind [ValidRb, initRb, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, sa, st] | (simp [ValidRb, initRb, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, sa, st]; omega)
theorem reach_ok (cap : Nat) (overwrite : Bool) (ops : List RbOp) : ValidRb (runRb (initRb cap overwrite) ops) := run_ok ops _ (init_ok cap overwrite)
grind_pattern reach_ok => runRb (initRb cap overwrite) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRb, initRb, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, sa, st]; done) | grind [ValidRb, initRb, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, sa, st] | (simp [ValidRb, initRb, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, sa, st]; omega))
  · grind [ValidRb, stepRb, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, sa, st]
  · grind [ValidRb, stepRb, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, sa, st]
  · grind [ValidRb, stepRb, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, sa, st]
  · grind [ValidRb, stepRb, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, sa, st]
  · grind [ValidRb, stepRb, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, sa, st]
  · grind [ValidRb, stepRb, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, sa, st]
  · grind [ValidRb, stepRb, StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, sa, st]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, sa, st])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, sa, st]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, sa, st])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, sa, st]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, sa, st])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, sa, st]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, sa, st])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, sa, st]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, sa, st])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, sa, st]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, sa, st])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [StrictlyIncSeq, StrictlyIncSeq_so, StrictlyIncSeq_st, StrictlyIncSeq_sa, sa, st]))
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
