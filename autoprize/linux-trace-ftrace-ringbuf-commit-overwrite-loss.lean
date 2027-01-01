/-
  AutoPrize (autoprize.org), problem linux-trace-ftrace-ringbuf-commit-overwrite-loss
  Accepted 2026-12-31, proof id 59851, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem StrictlySorted_so (a : Nat) (l : List Nat) : StrictlySorted (a :: l) ↔ (∀ x ∈ l, a < x) ∧ StrictlySorted l := by
  induction l generalizing a <;> first | grind [StrictlySorted] | grind (splits := 20) [StrictlySorted, Option.isSome]
theorem StrictlySorted_st (a : Nat) (l : List Nat) (h : StrictlySorted (a :: l)) : StrictlySorted l := by
  induction l <;> first | grind [StrictlySorted] | grind (splits := 20) [StrictlySorted, Option.isSome]
theorem StrictlySorted_sa (b : Nat) (l : List Nat) (h : StrictlySorted l) (h2 : ∀ x ∈ l, x < b) : StrictlySorted (l ++ [b]) := by
  induction l <;> first | grind [StrictlySorted, StrictlySorted_so] | grind (splits := 20) [StrictlySorted, StrictlySorted_so, Option.isSome]
theorem so (a : Nat) (l : List Nat) : StrictlySorted (a :: l) ↔ (∀ x ∈ l, a < x) ∧ StrictlySorted l := by
  induction l generalizing a <;> grind [StrictlySorted]
theorem sa (b : Nat) (l : List TraceEvent) (h : StrictlySorted (l.map (fun e => e.seq))) (h2 : ∀ e ∈ l, e.seq < b) : StrictlySorted (l.map (fun e => e.seq) ++ [b]) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    simp only [List.map_cons, List.cons_append, so] at *
    refine ⟨fun x hx => ?_, ih h.2 (fun e he => h2 e (by simp [he]))⟩
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · exact h.1 x hx
    · rw [hx]; exact h2 a (by simp)
theorem st (a : Nat) (l : List Nat) (h : StrictlySorted (a :: l)) : StrictlySorted l := ((so _ _).1 h).2
--nohint so

theorem step_ok (s : RbState) (op : RbOp) (h : ValidRb s) : ValidRb (stepRb s op) := by
  simp only [ValidRb] at h
  cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRb]); (repeat' apply And.intro) <;> first | omega | grind [ValidRb, StrictlySorted, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st] | grind (splits := 20) [ValidRb, Option.isSome, StrictlySorted, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st] | (simp_all; done) | ((cases hq0 : s.lastConsumed) <;> simp_all [Option.isSome] <;> grind [ValidRb, StrictlySorted, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st]) | ((cases hq0 : s.lastConsumed) <;> grind [ValidRb, Option.isSome, StrictlySorted, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st]) | (simp_all [Option.isSome]; grind [StrictlySorted, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st]) | grind (splits := 25) (ematch := 10) [ValidRb, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, StrictlySorted, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st]))
theorem run_ok (ops : List RbOp) : ∀ s, ValidRb s → ValidRb (runRb s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (capMinusOne : Nat) (overwrite : Bool) : ValidRb (initRb capMinusOne overwrite) := by
  first | (simp [ValidRb, initRb, StrictlySorted, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st]; done) | grind [ValidRb, initRb, StrictlySorted, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st] | (simp [ValidRb, initRb, StrictlySorted, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st]; omega)
theorem reach_ok (capMinusOne : Nat) (overwrite : Bool) (ops : List RbOp) : ValidRb (runRb (initRb capMinusOne overwrite) ops) := run_ok ops _ (init_ok capMinusOne overwrite)
grind_pattern reach_ok => runRb (initRb capMinusOne overwrite) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRb, initRb, StrictlySorted, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st]; done) | grind [ValidRb, initRb, StrictlySorted, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st] | (simp [ValidRb, initRb, StrictlySorted, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st]; omega))
  · grind [ValidRb, stepRb, StrictlySorted, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st]
  · grind [ValidRb, stepRb, StrictlySorted, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st]
  · grind [ValidRb, stepRb, StrictlySorted, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st]
  · grind [ValidRb, stepRb, StrictlySorted, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st]
  · grind [ValidRb, stepRb, StrictlySorted, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st]
  · grind [ValidRb, stepRb, StrictlySorted, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st]
  · (simp_all [StrictlySorted, initRb, stepRb, runRb, ValidRb, rbWitnessTrace, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st]; done)
  · (simp_all [StrictlySorted, initRb, stepRb, runRb, ValidRb, rbWitnessTrace, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st]; done)
  · (simp_all [StrictlySorted, initRb, stepRb, runRb, ValidRb, rbWitnessTrace, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st]; done)
  · (simp_all [StrictlySorted, initRb, stepRb, runRb, ValidRb, rbWitnessTrace, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st]; done)
  · (simp_all [StrictlySorted, initRb, stepRb, runRb, ValidRb, rbWitnessTrace, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [StrictlySorted, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [StrictlySorted, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [StrictlySorted, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [StrictlySorted, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [StrictlySorted, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [StrictlySorted, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [StrictlySorted, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [StrictlySorted, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [StrictlySorted, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [StrictlySorted, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [StrictlySorted, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [StrictlySorted, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, sa, st]))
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
