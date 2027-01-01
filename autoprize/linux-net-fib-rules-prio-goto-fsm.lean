/-
  AutoPrize (autoprize.org), problem linux-net-fib-rules-prio-goto-fsm
  Accepted 2026-12-31, proof id 60069, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findRule_mem (k : Nat) (l : List FibRule) (e : FibRule) (h : findRule k l = some e) : e ∈ l ∧ e.prio = k := by
  induction l <;> first | grind [findRule] | grind (splits := 20) [findRule, Option.isSome]
theorem findRule_none (k : Nat) (l : List FibRule) (h : findRule k l = none) : ∀ e ∈ l, e.prio ≠ k := by
  induction l <;> first | grind [findRule] | grind (splits := 20) [findRule, Option.isSome]
theorem findRule_isNone (k : Nat) (l : List FibRule) (h : (findRule k l).isSome = false) : findRule k l = none := by
  induction l <;> first | grind [findRule, Option.isSome] | grind (splits := 20) [findRule, Option.isSome, Option.isSome]
theorem allValidRules_findRule (k : Nat) (l : List FibRule) (e : FibRule) (hl : allValidRules l) (h : findRule k l = some e) : isValidRule e = true := by
  induction l <;> first | grind [findRule, allValidRules] | grind (splits := 20) [findRule, allValidRules, Option.isSome]
theorem removeRule_len (k : Nat) (l : List FibRule) (e : FibRule) (h : findRule k l = some e) : (removeRule k l).length + 1 = l.length := by
  induction l <;> first | grind [findRule, removeRule] | grind (splits := 20) [findRule, removeRule, Option.isSome]
theorem removeRule_mem (k : Nat) (l : List FibRule) (x : FibRule) (h : x ∈ removeRule k l) : x ∈ l := by
  induction l <;> first | grind [removeRule] | grind (splits := 20) [removeRule, Option.isSome]
theorem allValidRules_removeRule (k : Nat) (l : List FibRule) (h : allValidRules l) : allValidRules (removeRule k l) := by
  induction l <;> first | grind [removeRule, allValidRules] | grind (splits := 20) [removeRule, allValidRules, Option.isSome]
theorem allValidRules_mem (l : List FibRule) (e : FibRule) (h : allValidRules l) (hm : e ∈ l) : isValidRule e = true := by
  induction l <;> first | grind [allValidRules] | grind (splits := 20) [allValidRules, Option.isSome]
theorem allValidRules_append (l m : List FibRule) : allValidRules (l ++ m) ↔ allValidRules l ∧ allValidRules m := by
  induction l <;> first | grind [allValidRules] | grind (splits := 20) [allValidRules, Option.isSome]
theorem insertSorted_ins_len (r : FibRule) (l : List FibRule) : (insertSorted r l).length = l.length + 1 := by
  induction l <;> first | grind [insertSorted] | grind (splits := 20) [insertSorted, Option.isSome]
theorem insertSorted_ins (r : FibRule) (l : List FibRule) (x : FibRule) : x ∈ insertSorted r l ↔ x = r ∨ x ∈ l := by
  induction l <;> first | grind [insertSorted] | grind (splits := 20) [insertSorted, Option.isSome]
theorem allValidRules_insertSorted (r : FibRule) (l : List FibRule) (h : allValidRules l) (ha : isValidRule r = true) : allValidRules (insertSorted r l) := by
  induction l <;> first | grind [insertSorted, allValidRules] | grind (splits := 20) [insertSorted, allValidRules, Option.isSome]
theorem allValidRules_cat (l m : List FibRule) : allValidRules (l ++ m) ↔ allValidRules l ∧ allValidRules m := by
  induction l <;> first | grind [allValidRules] | grind (splits := 20) [allValidRules, Option.isSome]
theorem allPrioLt_cat (k : Nat) (l m : List FibRule) : allPrioLt k (l ++ m) ↔ allPrioLt k l ∧ allPrioLt k m := by
  induction l <;> first | grind [allPrioLt] | grind (splits := 20) [allPrioLt, Option.isSome]
theorem allPrioLt_removeRule_p (k : Nat) (q : Nat) (l : List FibRule) (h : allPrioLt k l) : allPrioLt k (removeRule q l) := by
  induction l <;> first | grind [allPrioLt, removeRule] | grind (splits := 20) [allPrioLt, removeRule, Option.isSome]
theorem allPrioLt_mono (k j : Nat) (l : List FibRule) (h : allPrioLt k l) (hj : k ≤ j) : allPrioLt j l := by
  induction l <;> first | grind [allPrioLt] | grind (splits := 20) [allPrioLt, Option.isSome]
theorem allPrioLt_lt_prio (k : Nat) (l : List FibRule) (e : FibRule) (h : allPrioLt k l) (hm : e ∈ l) : e.prio < k := by
  induction l <;> first | grind [allPrioLt] | grind (splits := 20) [allPrioLt, Option.isSome]
theorem findRule_gs (p : Nat) (l : List FibRule) (x : FibRule) (h : findRule p l = some x) : x ∈ l ∧ (x.prio == p) := by
  induction l <;> first | grind [findRule] | grind (splits := 20) [findRule, Option.isSome]
theorem findRule_gn (p : Nat) (l : List FibRule) (h : findRule p l = none) : ∀ x ∈ l, ¬(x.prio == p) := by
  induction l <;> first | grind [findRule] | grind (splits := 20) [findRule, Option.isSome]
theorem removeRule_gm (p : Nat) (l : List FibRule) (x : FibRule) (h : x ∈ removeRule p l) : x ∈ l := by
  induction l <;> first | grind [removeRule] | grind (splits := 20) [removeRule, Option.isSome]
theorem removeRule_gk (p : Nat) (l : List FibRule) (x : FibRule) (h : x ∈ l) (hc : ¬(x.prio == p)) : x ∈ removeRule p l := by
  induction l <;> first | grind [removeRule] | grind (splits := 20) [removeRule, Option.isSome]
theorem removeRule_findRule_gl (p : Nat) (l : List FibRule) (h : (findRule p l).isSome = true) : (removeRule p l).length + 1 = l.length := by
  induction l <;> first | grind [removeRule, findRule, Option.isSome] | grind (splits := 20) [removeRule, findRule, Option.isSome, Option.isSome]
theorem allValidRules_gp  (l : List FibRule) (x : FibRule) (h : allValidRules l) (hm : x ∈ l) : (isValidRule x = true) := by
  induction l <;> first | grind [allValidRules] | grind (splits := 20) [allValidRules, Option.isSome]
theorem allPrioLt_gp (bound : Nat) (l : List FibRule) : allPrioLt bound l ↔ ∀ x ∈ l, (x.prio < bound) := by
  induction l <;> first | grind [allPrioLt] | grind (splits := 20) [allPrioLt, Option.isSome]
theorem sortedStrictPrio_so (a : FibRule) (l : List FibRule) : sortedStrictPrio (a :: l) ↔ (∀ x ∈ l, a.prio < x.prio) ∧ sortedStrictPrio l := by
  induction l generalizing a <;> first | grind [sortedStrictPrio] | grind (splits := 20) [sortedStrictPrio, Option.isSome]
theorem sortedStrictPrio_st (a : FibRule) (l : List FibRule) (h : sortedStrictPrio (a :: l)) : sortedStrictPrio l := by
  induction l <;> first | grind [sortedStrictPrio] | grind (splits := 20) [sortedStrictPrio, Option.isSome]
theorem sortedStrictPrio_sa (b : FibRule) (l : List FibRule) (h : sortedStrictPrio l) (h2 : ∀ x ∈ l, x.prio < b.prio) : sortedStrictPrio (l ++ [b]) := by
  induction l <;> first | grind [sortedStrictPrio, sortedStrictPrio_so] | grind (splits := 20) [sortedStrictPrio, sortedStrictPrio_so, Option.isSome]
theorem insertSorted_mem (r x : FibRule) (l : List FibRule) (h : x ∈ insertSorted r l) : x = r ∨ x ∈ l := by
  induction l <;> first | grind [insertSorted] | grind (splits := 20) [insertSorted, Option.isSome]
theorem so (a : FibRule) (l : List FibRule) : sortedStrictPrio (a :: l) ↔ (∀ x ∈ l, a.prio < x.prio) ∧ sortedStrictPrio l := by
  induction l generalizing a <;> grind [sortedStrictPrio]
theorem ins_m (r x : FibRule) (l : List FibRule) (h : x ∈ insertSorted r l) : x = r ∨ x ∈ l := by
  induction l <;> grind [insertSorted]
theorem fnn (p : Nat) (l : List FibRule) (h : findRule p l = none) : ∀ x ∈ l, x.prio ≠ p := by
  induction l <;> grind [findRule]
theorem ins_s (r : FibRule) (l : List FibRule) (h : sortedStrictPrio l) (h2 : findRule r.prio l = none) : sortedStrictPrio (insertSorted r l) := by
  have h3 := fnn _ _ h2
  clear h2
  induction l <;> grind [insertSorted, so, ins_m, sortedStrictPrio]
theorem rem_m (p : Nat) (x : FibRule) (l : List FibRule) (h : x ∈ removeRule p l) : x ∈ l := by
  induction l <;> grind [removeRule]
theorem rem_s (p : Nat) (l : List FibRule) (h : sortedStrictPrio l) : sortedStrictPrio (removeRule p l) := by
  induction l <;> grind [removeRule, so, rem_m, sortedStrictPrio]
theorem ins_v (r : FibRule) (l : List FibRule) (h : allValidRules l) (h2 : isValidRule r = true) : allValidRules (insertSorted r l) := by
  induction l <;> grind [insertSorted, allValidRules]
theorem ins_l (r : FibRule) (l : List FibRule) : (insertSorted r l).length = l.length + 1 := by
  induction l <;> grind [insertSorted]
theorem rem_v (p : Nat) (l : List FibRule) (h : allValidRules l) : allValidRules (removeRule p l) := by
  induction l <;> grind [removeRule, allValidRules]
--nohint so
--nohint ins_m
--nohint rem_m
--nohint fnn
theorem frr (p q : Nat) (h : q ≠ p) (l : List FibRule) : findRule q (removeRule p l) = findRule q l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [removeRule]; split
                   · rename_i c; simp only [beq_iff_eq] at c; simp only [findRule]; rw [if_neg (by simp only [beq_iff_eq]; exact fun z => h (z.symm.trans c))]
                   · simp only [findRule, ih]
theorem evn (t p : Nat) (l : List FibRule) (h : allPrioLt t l) : evalRulesFrom t p l = none := by
  induction l with
  | nil => rfl
  | cons a r ih => simp only [evalRulesFrom]; rw [if_pos h.1]; exact ih h.2
--nohint frr
--nohint evn

theorem step_ok (s : FibState) (op : FibOp) (h : ValidFibRules s) : ValidFibRules (stepFib s op) := by
  simp only [ValidFibRules] at h
  cases op <;> (try simp only [stepFib]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidFibRules]); (repeat' apply And.intro) <;> first | omega | grind [ValidFibRules, isValidRule, findRule, insertSorted, removeRule, sortedStrictPrio, allValidRules, allPrioLt, evalRulesFrom, evalRules, findRule_mem, findRule_none, findRule_isNone, allValidRules_findRule, removeRule_len, removeRule_mem, allValidRules_removeRule, allValidRules_mem, allValidRules_append, insertSorted_ins_len, insertSorted_ins, allValidRules_insertSorted, allValidRules_cat, allPrioLt_cat, allPrioLt_removeRule_p, allPrioLt_mono, allPrioLt_lt_prio, findRule_gs, findRule_gn, removeRule_gm, removeRule_gk, removeRule_findRule_gl, allValidRules_gp, allPrioLt_gp, sortedStrictPrio_so, sortedStrictPrio_st, sortedStrictPrio_sa, insertSorted_mem, ins_s, rem_s, ins_v, ins_l, rem_v] | grind (splits := 20) [ValidFibRules, Option.isSome, isValidRule, findRule, insertSorted, removeRule, sortedStrictPrio, allValidRules, allPrioLt, evalRulesFrom, evalRules, findRule_mem, findRule_none, findRule_isNone, allValidRules_findRule, removeRule_len, removeRule_mem, allValidRules_removeRule, allValidRules_mem, allValidRules_append, insertSorted_ins_len, insertSorted_ins, allValidRules_insertSorted, allValidRules_cat, allPrioLt_cat, allPrioLt_removeRule_p, allPrioLt_mono, allPrioLt_lt_prio, findRule_gs, findRule_gn, removeRule_gm, removeRule_gk, removeRule_findRule_gl, allValidRules_gp, allPrioLt_gp, sortedStrictPrio_so, sortedStrictPrio_st, sortedStrictPrio_sa, insertSorted_mem, ins_s, rem_s, ins_v, ins_l, rem_v, cases FibAction] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidFibRules, isValidRule, findRule, insertSorted, removeRule, sortedStrictPrio, allValidRules, allPrioLt, evalRulesFrom, evalRules, findRule_mem, findRule_none, findRule_isNone, allValidRules_findRule, removeRule_len, removeRule_mem, allValidRules_removeRule, allValidRules_mem, allValidRules_append, insertSorted_ins_len, insertSorted_ins, allValidRules_insertSorted, allValidRules_cat, allPrioLt_cat, allPrioLt_removeRule_p, allPrioLt_mono, allPrioLt_lt_prio, findRule_gs, findRule_gn, removeRule_gm, removeRule_gk, removeRule_findRule_gl, allValidRules_gp, allPrioLt_gp, sortedStrictPrio_so, sortedStrictPrio_st, sortedStrictPrio_sa, insertSorted_mem, ins_s, rem_s, ins_v, ins_l, rem_v, cases FibAction]) | ((skip) <;> grind [ValidFibRules, Option.isSome, isValidRule, findRule, insertSorted, removeRule, sortedStrictPrio, allValidRules, allPrioLt, evalRulesFrom, evalRules, findRule_mem, findRule_none, findRule_isNone, allValidRules_findRule, removeRule_len, removeRule_mem, allValidRules_removeRule, allValidRules_mem, allValidRules_append, insertSorted_ins_len, insertSorted_ins, allValidRules_insertSorted, allValidRules_cat, allPrioLt_cat, allPrioLt_removeRule_p, allPrioLt_mono, allPrioLt_lt_prio, findRule_gs, findRule_gn, removeRule_gm, removeRule_gk, removeRule_findRule_gl, allValidRules_gp, allPrioLt_gp, sortedStrictPrio_so, sortedStrictPrio_st, sortedStrictPrio_sa, insertSorted_mem, ins_s, rem_s, ins_v, ins_l, rem_v, cases FibAction]) | (simp_all [Option.isSome]; grind [isValidRule, findRule, insertSorted, removeRule, sortedStrictPrio, allValidRules, allPrioLt, evalRulesFrom, evalRules, findRule_mem, findRule_none, findRule_isNone, allValidRules_findRule, removeRule_len, removeRule_mem, allValidRules_removeRule, allValidRules_mem, allValidRules_append, insertSorted_ins_len, insertSorted_ins, allValidRules_insertSorted, allValidRules_cat, allPrioLt_cat, allPrioLt_removeRule_p, allPrioLt_mono, allPrioLt_lt_prio, findRule_gs, findRule_gn, removeRule_gm, removeRule_gk, removeRule_findRule_gl, allValidRules_gp, allPrioLt_gp, sortedStrictPrio_so, sortedStrictPrio_st, sortedStrictPrio_sa, insertSorted_mem, ins_s, rem_s, ins_v, ins_l, rem_v]) | grind (splits := 25) (ematch := 10) [ValidFibRules, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, isValidRule, findRule, insertSorted, removeRule, sortedStrictPrio, allValidRules, allPrioLt, evalRulesFrom, evalRules, findRule_mem, findRule_none, findRule_isNone, allValidRules_findRule, removeRule_len, removeRule_mem, allValidRules_removeRule, allValidRules_mem, allValidRules_append, insertSorted_ins_len, insertSorted_ins, allValidRules_insertSorted, allValidRules_cat, allPrioLt_cat, allPrioLt_removeRule_p, allPrioLt_mono, allPrioLt_lt_prio, findRule_gs, findRule_gn, removeRule_gm, removeRule_gk, removeRule_findRule_gl, allValidRules_gp, allPrioLt_gp, sortedStrictPrio_so, sortedStrictPrio_st, sortedStrictPrio_sa, insertSorted_mem, ins_s, rem_s, ins_v, ins_l, rem_v, cases FibAction]))
theorem run_ok (ops : List FibOp) : ∀ s, ValidFibRules s → ValidFibRules (runFib s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidFibRules (initFib ) := by
  first | (simp [ValidFibRules, initFib, isValidRule, findRule, insertSorted, removeRule, sortedStrictPrio, allValidRules, allPrioLt, evalRulesFrom, evalRules, findRule_mem, findRule_none, findRule_isNone, allValidRules_findRule, removeRule_len, removeRule_mem, allValidRules_removeRule, allValidRules_mem, allValidRules_append, insertSorted_ins_len, insertSorted_ins, allValidRules_insertSorted, allValidRules_cat, allPrioLt_cat, allPrioLt_removeRule_p, allPrioLt_mono, allPrioLt_lt_prio, findRule_gs, findRule_gn, removeRule_gm, removeRule_gk, removeRule_findRule_gl, allValidRules_gp, allPrioLt_gp, sortedStrictPrio_so, sortedStrictPrio_st, sortedStrictPrio_sa, insertSorted_mem, ins_s, rem_s, ins_v, ins_l, rem_v]; done) | grind [ValidFibRules, initFib, isValidRule, findRule, insertSorted, removeRule, sortedStrictPrio, allValidRules, allPrioLt, evalRulesFrom, evalRules, findRule_mem, findRule_none, findRule_isNone, allValidRules_findRule, removeRule_len, removeRule_mem, allValidRules_removeRule, allValidRules_mem, allValidRules_append, insertSorted_ins_len, insertSorted_ins, allValidRules_insertSorted, allValidRules_cat, allPrioLt_cat, allPrioLt_removeRule_p, allPrioLt_mono, allPrioLt_lt_prio, findRule_gs, findRule_gn, removeRule_gm, removeRule_gk, removeRule_findRule_gl, allValidRules_gp, allPrioLt_gp, sortedStrictPrio_so, sortedStrictPrio_st, sortedStrictPrio_sa, insertSorted_mem, ins_s, rem_s, ins_v, ins_l, rem_v] | (simp [ValidFibRules, initFib, isValidRule, findRule, insertSorted, removeRule, sortedStrictPrio, allValidRules, allPrioLt, evalRulesFrom, evalRules, findRule_mem, findRule_none, findRule_isNone, allValidRules_findRule, removeRule_len, removeRule_mem, allValidRules_removeRule, allValidRules_mem, allValidRules_append, insertSorted_ins_len, insertSorted_ins, allValidRules_insertSorted, allValidRules_cat, allPrioLt_cat, allPrioLt_removeRule_p, allPrioLt_mono, allPrioLt_lt_prio, findRule_gs, findRule_gn, removeRule_gm, removeRule_gk, removeRule_findRule_gl, allValidRules_gp, allPrioLt_gp, sortedStrictPrio_so, sortedStrictPrio_st, sortedStrictPrio_sa, insertSorted_mem, ins_s, rem_s, ins_v, ins_l, rem_v]; omega)
theorem reach_ok  (ops : List FibOp) : ValidFibRules (runFib (initFib ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runFib (initFib ) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidFibRules, initFib, isValidRule, findRule, insertSorted, removeRule, sortedStrictPrio, allValidRules, allPrioLt, evalRulesFrom, evalRules, findRule_mem, findRule_none, findRule_isNone, allValidRules_findRule, removeRule_len, removeRule_mem, allValidRules_removeRule, allValidRules_mem, allValidRules_append, insertSorted_ins_len, insertSorted_ins, allValidRules_insertSorted, allValidRules_cat, allPrioLt_cat, allPrioLt_removeRule_p, allPrioLt_mono, allPrioLt_lt_prio, findRule_gs, findRule_gn, removeRule_gm, removeRule_gk, removeRule_findRule_gl, allValidRules_gp, allPrioLt_gp, sortedStrictPrio_so, sortedStrictPrio_st, sortedStrictPrio_sa, insertSorted_mem, ins_s, rem_s, ins_v, ins_l, rem_v]; done) | grind [ValidFibRules, initFib, isValidRule, findRule, insertSorted, removeRule, sortedStrictPrio, allValidRules, allPrioLt, evalRulesFrom, evalRules, findRule_mem, findRule_none, findRule_isNone, allValidRules_findRule, removeRule_len, removeRule_mem, allValidRules_removeRule, allValidRules_mem, allValidRules_append, insertSorted_ins_len, insertSorted_ins, allValidRules_insertSorted, allValidRules_cat, allPrioLt_cat, allPrioLt_removeRule_p, allPrioLt_mono, allPrioLt_lt_prio, findRule_gs, findRule_gn, removeRule_gm, removeRule_gk, removeRule_findRule_gl, allValidRules_gp, allPrioLt_gp, sortedStrictPrio_so, sortedStrictPrio_st, sortedStrictPrio_sa, insertSorted_mem, ins_s, rem_s, ins_v, ins_l, rem_v] | (simp [ValidFibRules, initFib, isValidRule, findRule, insertSorted, removeRule, sortedStrictPrio, allValidRules, allPrioLt, evalRulesFrom, evalRules, findRule_mem, findRule_none, findRule_isNone, allValidRules_findRule, removeRule_len, removeRule_mem, allValidRules_removeRule, allValidRules_mem, allValidRules_append, insertSorted_ins_len, insertSorted_ins, allValidRules_insertSorted, allValidRules_cat, allPrioLt_cat, allPrioLt_removeRule_p, allPrioLt_mono, allPrioLt_lt_prio, findRule_gs, findRule_gn, removeRule_gm, removeRule_gk, removeRule_findRule_gl, allValidRules_gp, allPrioLt_gp, sortedStrictPrio_so, sortedStrictPrio_st, sortedStrictPrio_sa, insertSorted_mem, ins_s, rem_s, ins_v, ins_l, rem_v]; omega))
  · (simp_all [isValidRule, findRule, insertSorted, removeRule, sortedStrictPrio, allValidRules, allPrioLt, evalRulesFrom, initFib, stepFib, runFib, evalRules, ValidFibRules, fibWitnessOps, findRule_mem, findRule_none, findRule_isNone, allValidRules_findRule, removeRule_len, removeRule_mem, allValidRules_removeRule, allValidRules_mem, allValidRules_append, insertSorted_ins_len, insertSorted_ins, allValidRules_insertSorted, allValidRules_cat, allPrioLt_cat, allPrioLt_removeRule_p, allPrioLt_mono, allPrioLt_lt_prio, findRule_gs, findRule_gn, removeRule_gm, removeRule_gk, removeRule_findRule_gl, allValidRules_gp, allPrioLt_gp, sortedStrictPrio_so, sortedStrictPrio_st, sortedStrictPrio_sa, insertSorted_mem, ins_s, rem_s, ins_v, ins_l, rem_v]; done)
  · grind [ValidFibRules, stepFib, isValidRule, findRule, insertSorted, removeRule, sortedStrictPrio, allValidRules, allPrioLt, evalRulesFrom, evalRules, findRule_mem, findRule_none, findRule_isNone, allValidRules_findRule, removeRule_len, removeRule_mem, allValidRules_removeRule, allValidRules_mem, allValidRules_append, insertSorted_ins_len, insertSorted_ins, allValidRules_insertSorted, allValidRules_cat, allPrioLt_cat, allPrioLt_removeRule_p, allPrioLt_mono, allPrioLt_lt_prio, findRule_gs, findRule_gn, removeRule_gm, removeRule_gk, removeRule_findRule_gl, allValidRules_gp, allPrioLt_gp, sortedStrictPrio_so, sortedStrictPrio_st, sortedStrictPrio_sa, insertSorted_mem, ins_s, rem_s, ins_v, ins_l, rem_v]
  · (simp_all [isValidRule, findRule, insertSorted, removeRule, sortedStrictPrio, allValidRules, allPrioLt, evalRulesFrom, initFib, stepFib, runFib, evalRules, ValidFibRules, fibWitnessOps, findRule_mem, findRule_none, findRule_isNone, allValidRules_findRule, removeRule_len, removeRule_mem, allValidRules_removeRule, allValidRules_mem, allValidRules_append, insertSorted_ins_len, insertSorted_ins, allValidRules_insertSorted, allValidRules_cat, allPrioLt_cat, allPrioLt_removeRule_p, allPrioLt_mono, allPrioLt_lt_prio, findRule_gs, findRule_gn, removeRule_gm, removeRule_gk, removeRule_findRule_gl, allValidRules_gp, allPrioLt_gp, sortedStrictPrio_so, sortedStrictPrio_st, sortedStrictPrio_sa, insertSorted_mem, ins_s, rem_s, ins_v, ins_l, rem_v]; done)
  · grind [ValidFibRules, stepFib, isValidRule, findRule, insertSorted, removeRule, sortedStrictPrio, allValidRules, allPrioLt, evalRulesFrom, evalRules, findRule_mem, findRule_none, findRule_isNone, allValidRules_findRule, removeRule_len, removeRule_mem, allValidRules_removeRule, allValidRules_mem, allValidRules_append, insertSorted_ins_len, insertSorted_ins, allValidRules_insertSorted, allValidRules_cat, allPrioLt_cat, allPrioLt_removeRule_p, allPrioLt_mono, allPrioLt_lt_prio, findRule_gs, findRule_gn, removeRule_gm, removeRule_gk, removeRule_findRule_gl, allValidRules_gp, allPrioLt_gp, sortedStrictPrio_so, sortedStrictPrio_st, sortedStrictPrio_sa, insertSorted_mem, ins_s, rem_s, ins_v, ins_l, rem_v]
  · (simp_all [isValidRule, findRule, insertSorted, removeRule, sortedStrictPrio, allValidRules, allPrioLt, evalRulesFrom, initFib, stepFib, runFib, evalRules, ValidFibRules, fibWitnessOps, findRule_mem, findRule_none, findRule_isNone, allValidRules_findRule, removeRule_len, removeRule_mem, allValidRules_removeRule, allValidRules_mem, allValidRules_append, insertSorted_ins_len, insertSorted_ins, allValidRules_insertSorted, allValidRules_cat, allPrioLt_cat, allPrioLt_removeRule_p, allPrioLt_mono, allPrioLt_lt_prio, findRule_gs, findRule_gn, removeRule_gm, removeRule_gk, removeRule_findRule_gl, allValidRules_gp, allPrioLt_gp, sortedStrictPrio_so, sortedStrictPrio_st, sortedStrictPrio_sa, insertSorted_mem, ins_s, rem_s, ins_v, ins_l, rem_v]; done)
  · rename_i l t p h
    exact evn _ _ _ h
  · grind [ValidFibRules, stepFib, isValidRule, findRule, insertSorted, removeRule, sortedStrictPrio, allValidRules, allPrioLt, evalRulesFrom, evalRules, findRule_mem, findRule_none, findRule_isNone, allValidRules_findRule, removeRule_len, removeRule_mem, allValidRules_removeRule, allValidRules_mem, allValidRules_append, insertSorted_ins_len, insertSorted_ins, allValidRules_insertSorted, allValidRules_cat, allPrioLt_cat, allPrioLt_removeRule_p, allPrioLt_mono, allPrioLt_lt_prio, findRule_gs, findRule_gn, removeRule_gm, removeRule_gk, removeRule_findRule_gl, allValidRules_gp, allPrioLt_gp, sortedStrictPrio_so, sortedStrictPrio_st, sortedStrictPrio_sa, insertSorted_mem, ins_s, rem_s, ins_v, ins_l, rem_v]
  · rename_i s p q h h1
    simp only [stepFib]; split
    · rfl
    · exact frr _ _ h1 _
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFib]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isValidRule, findRule, insertSorted, removeRule, sortedStrictPrio, allValidRules, allPrioLt, evalRulesFrom, evalRules, findRule_mem, findRule_none, findRule_isNone, allValidRules_findRule, removeRule_len, removeRule_mem, allValidRules_removeRule, allValidRules_mem, allValidRules_append, insertSorted_ins_len, insertSorted_ins, allValidRules_insertSorted, allValidRules_cat, allPrioLt_cat, allPrioLt_removeRule_p, allPrioLt_mono, allPrioLt_lt_prio, findRule_gs, findRule_gn, removeRule_gm, removeRule_gk, removeRule_findRule_gl, allValidRules_gp, allPrioLt_gp, sortedStrictPrio_so, sortedStrictPrio_st, sortedStrictPrio_sa, insertSorted_mem, ins_s, rem_s, ins_v, ins_l, rem_v])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFib]) <;> (repeat' split) <;> first | rfl | grind [isValidRule, findRule, insertSorted, removeRule, sortedStrictPrio, allValidRules, allPrioLt, evalRulesFrom, evalRules, findRule_mem, findRule_none, findRule_isNone, allValidRules_findRule, removeRule_len, removeRule_mem, allValidRules_removeRule, allValidRules_mem, allValidRules_append, insertSorted_ins_len, insertSorted_ins, allValidRules_insertSorted, allValidRules_cat, allPrioLt_cat, allPrioLt_removeRule_p, allPrioLt_mono, allPrioLt_lt_prio, findRule_gs, findRule_gn, removeRule_gm, removeRule_gk, removeRule_findRule_gl, allValidRules_gp, allPrioLt_gp, sortedStrictPrio_so, sortedStrictPrio_st, sortedStrictPrio_sa, insertSorted_mem, ins_s, rem_s, ins_v, ins_l, rem_v]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFib]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isValidRule, findRule, insertSorted, removeRule, sortedStrictPrio, allValidRules, allPrioLt, evalRulesFrom, evalRules, findRule_mem, findRule_none, findRule_isNone, allValidRules_findRule, removeRule_len, removeRule_mem, allValidRules_removeRule, allValidRules_mem, allValidRules_append, insertSorted_ins_len, insertSorted_ins, allValidRules_insertSorted, allValidRules_cat, allPrioLt_cat, allPrioLt_removeRule_p, allPrioLt_mono, allPrioLt_lt_prio, findRule_gs, findRule_gn, removeRule_gm, removeRule_gk, removeRule_findRule_gl, allValidRules_gp, allPrioLt_gp, sortedStrictPrio_so, sortedStrictPrio_st, sortedStrictPrio_sa, insertSorted_mem, ins_s, rem_s, ins_v, ins_l, rem_v])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFib]) <;> (repeat' split) <;> first | rfl | grind [isValidRule, findRule, insertSorted, removeRule, sortedStrictPrio, allValidRules, allPrioLt, evalRulesFrom, evalRules, findRule_mem, findRule_none, findRule_isNone, allValidRules_findRule, removeRule_len, removeRule_mem, allValidRules_removeRule, allValidRules_mem, allValidRules_append, insertSorted_ins_len, insertSorted_ins, allValidRules_insertSorted, allValidRules_cat, allPrioLt_cat, allPrioLt_removeRule_p, allPrioLt_mono, allPrioLt_lt_prio, findRule_gs, findRule_gn, removeRule_gm, removeRule_gk, removeRule_findRule_gl, allValidRules_gp, allPrioLt_gp, sortedStrictPrio_so, sortedStrictPrio_st, sortedStrictPrio_sa, insertSorted_mem, ins_s, rem_s, ins_v, ins_l, rem_v]))
  · (with_reducible apply run_ok; first | (simp [ValidFibRules, initFib, isValidRule, findRule, insertSorted, removeRule, sortedStrictPrio, allValidRules, allPrioLt, evalRulesFrom, evalRules, findRule_mem, findRule_none, findRule_isNone, allValidRules_findRule, removeRule_len, removeRule_mem, allValidRules_removeRule, allValidRules_mem, allValidRules_append, insertSorted_ins_len, insertSorted_ins, allValidRules_insertSorted, allValidRules_cat, allPrioLt_cat, allPrioLt_removeRule_p, allPrioLt_mono, allPrioLt_lt_prio, findRule_gs, findRule_gn, removeRule_gm, removeRule_gk, removeRule_findRule_gl, allValidRules_gp, allPrioLt_gp, sortedStrictPrio_so, sortedStrictPrio_st, sortedStrictPrio_sa, insertSorted_mem, ins_s, rem_s, ins_v, ins_l, rem_v]; done) | grind [ValidFibRules, initFib, isValidRule, findRule, insertSorted, removeRule, sortedStrictPrio, allValidRules, allPrioLt, evalRulesFrom, evalRules, findRule_mem, findRule_none, findRule_isNone, allValidRules_findRule, removeRule_len, removeRule_mem, allValidRules_removeRule, allValidRules_mem, allValidRules_append, insertSorted_ins_len, insertSorted_ins, allValidRules_insertSorted, allValidRules_cat, allPrioLt_cat, allPrioLt_removeRule_p, allPrioLt_mono, allPrioLt_lt_prio, findRule_gs, findRule_gn, removeRule_gm, removeRule_gk, removeRule_findRule_gl, allValidRules_gp, allPrioLt_gp, sortedStrictPrio_so, sortedStrictPrio_st, sortedStrictPrio_sa, insertSorted_mem, ins_s, rem_s, ins_v, ins_l, rem_v] | (simp [ValidFibRules, initFib, isValidRule, findRule, insertSorted, removeRule, sortedStrictPrio, allValidRules, allPrioLt, evalRulesFrom, evalRules, findRule_mem, findRule_none, findRule_isNone, allValidRules_findRule, removeRule_len, removeRule_mem, allValidRules_removeRule, allValidRules_mem, allValidRules_append, insertSorted_ins_len, insertSorted_ins, allValidRules_insertSorted, allValidRules_cat, allPrioLt_cat, allPrioLt_removeRule_p, allPrioLt_mono, allPrioLt_lt_prio, findRule_gs, findRule_gn, removeRule_gm, removeRule_gk, removeRule_findRule_gl, allValidRules_gp, allPrioLt_gp, sortedStrictPrio_so, sortedStrictPrio_st, sortedStrictPrio_sa, insertSorted_mem, ins_s, rem_s, ins_v, ins_l, rem_v]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
