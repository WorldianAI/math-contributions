/-
  AutoPrize (autoprize.org), problem linux-net-netem-timesort-delay-fsm
  Accepted 2026-12-31, proof id 59845, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem allPosPkt_mem (l : List NetemPkt) (e : NetemPkt) (h : allPosPkt l) (hm : e ∈ l) : 1 ≤ e.bytes := by
  induction l <;> first | grind [allPosPkt] | grind (splits := 20) [allPosPkt, Option.isSome]
theorem sumNetemBytes_append (l m : List NetemPkt) : sumNetemBytes (l ++ m) = sumNetemBytes l + sumNetemBytes m := by
  induction l <;> first | grind [sumNetemBytes] | grind (splits := 20) [sumNetemBytes, Option.isSome]
theorem allPosPkt_append (l m : List NetemPkt) : allPosPkt (l ++ m) ↔ allPosPkt l ∧ allPosPkt m := by
  induction l <;> first | grind [allPosPkt] | grind (splits := 20) [allPosPkt, Option.isSome]
theorem insertSorted_ins_len (p : NetemPkt) (l : List NetemPkt) : (insertSorted p l).length = l.length + 1 := by
  induction l <;> first | grind [insertSorted] | grind (splits := 20) [insertSorted, Option.isSome]
theorem insertSorted_ins (p : NetemPkt) (l : List NetemPkt) (x : NetemPkt) : x ∈ insertSorted p l ↔ x = p ∨ x ∈ l := by
  induction l <;> first | grind [insertSorted] | grind (splits := 20) [insertSorted, Option.isSome]
theorem sumNetemBytes_insertSorted (p : NetemPkt) (l : List NetemPkt) : sumNetemBytes (insertSorted p l) = sumNetemBytes l + (p.bytes) := by
  induction l <;> first | grind [insertSorted, sumNetemBytes] | grind (splits := 20) [insertSorted, sumNetemBytes, Option.isSome]
theorem allPosPkt_insertSorted (p : NetemPkt) (l : List NetemPkt) (h : allPosPkt l) (ha : 1 ≤ p.bytes) : allPosPkt (insertSorted p l) := by
  induction l <;> first | grind [insertSorted, allPosPkt] | grind (splits := 20) [insertSorted, allPosPkt, Option.isSome]
theorem allPosPkt_cat (l m : List NetemPkt) : allPosPkt (l ++ m) ↔ allPosPkt l ∧ allPosPkt m := by
  induction l <;> first | grind [allPosPkt] | grind (splits := 20) [allPosPkt, Option.isSome]
theorem allPosPkt_gp  (l : List NetemPkt) (x : NetemPkt) (h : allPosPkt l) (hm : x ∈ l) : (1 ≤ x.bytes) := by
  induction l <;> first | grind [allPosPkt] | grind (splits := 20) [allPosPkt, Option.isSome]
theorem SortedDeliver_so (a : NetemPkt) (l : List NetemPkt) : SortedDeliver (a :: l) ↔ (∀ x ∈ l, a.deliverAt ≤ x.deliverAt) ∧ SortedDeliver l := by
  induction l generalizing a <;> first | grind [SortedDeliver] | grind (splits := 20) [SortedDeliver, Option.isSome]
theorem SortedDeliver_st (a : NetemPkt) (l : List NetemPkt) (h : SortedDeliver (a :: l)) : SortedDeliver l := by
  induction l <;> first | grind [SortedDeliver] | grind (splits := 20) [SortedDeliver, Option.isSome]
theorem SortedDeliver_sa (b : NetemPkt) (l : List NetemPkt) (h : SortedDeliver l) (h2 : ∀ x ∈ l, x.deliverAt ≤ b.deliverAt) : SortedDeliver (l ++ [b]) := by
  induction l <;> first | grind [SortedDeliver, SortedDeliver_so] | grind (splits := 20) [SortedDeliver, SortedDeliver_so, Option.isSome]
theorem insertSorted_mem (r x : NetemPkt) (l : List NetemPkt) (h : x ∈ insertSorted r l) : x = r ∨ x ∈ l := by
  induction l <;> first | grind [insertSorted] | grind (splits := 20) [insertSorted, Option.isSome]
theorem insertSorted_SortedDeliver_si (r : NetemPkt) (l : List NetemPkt) (h : SortedDeliver l) : SortedDeliver (insertSorted r l) := by
  induction l <;> first | grind [insertSorted, SortedDeliver, SortedDeliver_so, insertSorted_mem] | grind (splits := 20) [insertSorted, SortedDeliver, SortedDeliver_so, insertSorted_mem, Option.isSome]
theorem sumNetemBytes_app_add  (l m : List NetemPkt) : sumNetemBytes  (l ++ m) = sumNetemBytes  l + sumNetemBytes  m := by
  induction l <;> first | grind [sumNetemBytes] | grind (splits := 20) [sumNetemBytes, Option.isSome]
theorem so (a : NetemPkt) (l : List NetemPkt) : SortedDeliver (a :: l) ↔ (∀ x ∈ l, a.deliverAt ≤ x.deliverAt) ∧ SortedDeliver l := by
  induction l generalizing a <;> grind [SortedDeliver]
theorem ins_m (r x : NetemPkt) (l : List NetemPkt) (h : x ∈ insertSorted r l) : x = r ∨ x ∈ l := by
  induction l <;> grind [insertSorted]
theorem ins_s (r : NetemPkt) (l : List NetemPkt) (h : SortedDeliver l) : SortedDeliver (insertSorted r l) := by
  induction l <;> grind [insertSorted, so, ins_m, SortedDeliver]
theorem st (a : NetemPkt) (l : List NetemPkt) (h : SortedDeliver (a :: l)) : SortedDeliver l := ((so _ _).1 h).2
theorem ins_p (r : NetemPkt) (l : List NetemPkt) (h : allPosPkt l) (h2 : 1 ≤ r.bytes) : allPosPkt (insertSorted r l) := by
  induction l <;> grind [insertSorted, allPosPkt]
theorem ins_b (r : NetemPkt) (l : List NetemPkt) : sumNetemBytes (insertSorted r l) = r.bytes + sumNetemBytes l ∧ (insertSorted r l).length = l.length + 1 := by
  induction l <;> grind [insertSorted, sumNetemBytes]
--nohint so
--nohint ins_m

theorem step_ok (s : NetemState) (op : NetemOp) (h : ValidNetem s) : ValidNetem (stepNetem s op) := by
  simp only [ValidNetem] at h
  cases op <;> (try simp only [stepNetem]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidNetem]); (repeat' apply And.intro) <;> first | omega | grind [ValidNetem, insertSorted, SortedDeliver, sumNetemBytes, allPosPkt, allPosPkt_mem, sumNetemBytes_append, allPosPkt_append, insertSorted_ins_len, insertSorted_ins, sumNetemBytes_insertSorted, allPosPkt_insertSorted, allPosPkt_cat, allPosPkt_gp, SortedDeliver_so, SortedDeliver_st, SortedDeliver_sa, insertSorted_mem, insertSorted_SortedDeliver_si, sumNetemBytes_app_add, ins_s, st, ins_p, ins_b] | grind (splits := 20) [ValidNetem, Option.isSome, insertSorted, SortedDeliver, sumNetemBytes, allPosPkt, allPosPkt_mem, sumNetemBytes_append, allPosPkt_append, insertSorted_ins_len, insertSorted_ins, sumNetemBytes_insertSorted, allPosPkt_insertSorted, allPosPkt_cat, allPosPkt_gp, SortedDeliver_so, SortedDeliver_st, SortedDeliver_sa, insertSorted_mem, insertSorted_SortedDeliver_si, sumNetemBytes_app_add, ins_s, st, ins_p, ins_b] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidNetem, insertSorted, SortedDeliver, sumNetemBytes, allPosPkt, allPosPkt_mem, sumNetemBytes_append, allPosPkt_append, insertSorted_ins_len, insertSorted_ins, sumNetemBytes_insertSorted, allPosPkt_insertSorted, allPosPkt_cat, allPosPkt_gp, SortedDeliver_so, SortedDeliver_st, SortedDeliver_sa, insertSorted_mem, insertSorted_SortedDeliver_si, sumNetemBytes_app_add, ins_s, st, ins_p, ins_b]) | ((skip) <;> grind [ValidNetem, Option.isSome, insertSorted, SortedDeliver, sumNetemBytes, allPosPkt, allPosPkt_mem, sumNetemBytes_append, allPosPkt_append, insertSorted_ins_len, insertSorted_ins, sumNetemBytes_insertSorted, allPosPkt_insertSorted, allPosPkt_cat, allPosPkt_gp, SortedDeliver_so, SortedDeliver_st, SortedDeliver_sa, insertSorted_mem, insertSorted_SortedDeliver_si, sumNetemBytes_app_add, ins_s, st, ins_p, ins_b]) | (simp_all [Option.isSome]; grind [insertSorted, SortedDeliver, sumNetemBytes, allPosPkt, allPosPkt_mem, sumNetemBytes_append, allPosPkt_append, insertSorted_ins_len, insertSorted_ins, sumNetemBytes_insertSorted, allPosPkt_insertSorted, allPosPkt_cat, allPosPkt_gp, SortedDeliver_so, SortedDeliver_st, SortedDeliver_sa, insertSorted_mem, insertSorted_SortedDeliver_si, sumNetemBytes_app_add, ins_s, st, ins_p, ins_b]) | grind (splits := 25) (ematch := 10) [ValidNetem, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, insertSorted, SortedDeliver, sumNetemBytes, allPosPkt, allPosPkt_mem, sumNetemBytes_append, allPosPkt_append, insertSorted_ins_len, insertSorted_ins, sumNetemBytes_insertSorted, allPosPkt_insertSorted, allPosPkt_cat, allPosPkt_gp, SortedDeliver_so, SortedDeliver_st, SortedDeliver_sa, insertSorted_mem, insertSorted_SortedDeliver_si, sumNetemBytes_app_add, ins_s, st, ins_p, ins_b]))
theorem run_ok (ops : List NetemOp) : ∀ s, ValidNetem s → ValidNetem (runNetem s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (limIn : Nat) : ValidNetem (initNetem limIn) := by
  first | (simp [ValidNetem, initNetem, insertSorted, SortedDeliver, sumNetemBytes, allPosPkt, allPosPkt_mem, sumNetemBytes_append, allPosPkt_append, insertSorted_ins_len, insertSorted_ins, sumNetemBytes_insertSorted, allPosPkt_insertSorted, allPosPkt_cat, allPosPkt_gp, SortedDeliver_so, SortedDeliver_st, SortedDeliver_sa, insertSorted_mem, insertSorted_SortedDeliver_si, sumNetemBytes_app_add, ins_s, st, ins_p, ins_b]; done) | grind [ValidNetem, initNetem, insertSorted, SortedDeliver, sumNetemBytes, allPosPkt, allPosPkt_mem, sumNetemBytes_append, allPosPkt_append, insertSorted_ins_len, insertSorted_ins, sumNetemBytes_insertSorted, allPosPkt_insertSorted, allPosPkt_cat, allPosPkt_gp, SortedDeliver_so, SortedDeliver_st, SortedDeliver_sa, insertSorted_mem, insertSorted_SortedDeliver_si, sumNetemBytes_app_add, ins_s, st, ins_p, ins_b] | (simp [ValidNetem, initNetem, insertSorted, SortedDeliver, sumNetemBytes, allPosPkt, allPosPkt_mem, sumNetemBytes_append, allPosPkt_append, insertSorted_ins_len, insertSorted_ins, sumNetemBytes_insertSorted, allPosPkt_insertSorted, allPosPkt_cat, allPosPkt_gp, SortedDeliver_so, SortedDeliver_st, SortedDeliver_sa, insertSorted_mem, insertSorted_SortedDeliver_si, sumNetemBytes_app_add, ins_s, st, ins_p, ins_b]; omega)
theorem reach_ok (limIn : Nat) (ops : List NetemOp) : ValidNetem (runNetem (initNetem limIn) ops) := run_ok ops _ (init_ok limIn)
grind_pattern reach_ok => runNetem (initNetem limIn) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidNetem, initNetem, insertSorted, SortedDeliver, sumNetemBytes, allPosPkt, allPosPkt_mem, sumNetemBytes_append, allPosPkt_append, insertSorted_ins_len, insertSorted_ins, sumNetemBytes_insertSorted, allPosPkt_insertSorted, allPosPkt_cat, allPosPkt_gp, SortedDeliver_so, SortedDeliver_st, SortedDeliver_sa, insertSorted_mem, insertSorted_SortedDeliver_si, sumNetemBytes_app_add, ins_s, st, ins_p, ins_b]; done) | grind [ValidNetem, initNetem, insertSorted, SortedDeliver, sumNetemBytes, allPosPkt, allPosPkt_mem, sumNetemBytes_append, allPosPkt_append, insertSorted_ins_len, insertSorted_ins, sumNetemBytes_insertSorted, allPosPkt_insertSorted, allPosPkt_cat, allPosPkt_gp, SortedDeliver_so, SortedDeliver_st, SortedDeliver_sa, insertSorted_mem, insertSorted_SortedDeliver_si, sumNetemBytes_app_add, ins_s, st, ins_p, ins_b] | (simp [ValidNetem, initNetem, insertSorted, SortedDeliver, sumNetemBytes, allPosPkt, allPosPkt_mem, sumNetemBytes_append, allPosPkt_append, insertSorted_ins_len, insertSorted_ins, sumNetemBytes_insertSorted, allPosPkt_insertSorted, allPosPkt_cat, allPosPkt_gp, SortedDeliver_so, SortedDeliver_st, SortedDeliver_sa, insertSorted_mem, insertSorted_SortedDeliver_si, sumNetemBytes_app_add, ins_s, st, ins_p, ins_b]; omega))
  · (simp_all [insertSorted, SortedDeliver, sumNetemBytes, allPosPkt, initNetem, stepNetem, runNetem, ValidNetem, netemWitnessOps, allPosPkt_mem, sumNetemBytes_append, allPosPkt_append, insertSorted_ins_len, insertSorted_ins, sumNetemBytes_insertSorted, allPosPkt_insertSorted, allPosPkt_cat, allPosPkt_gp, SortedDeliver_so, SortedDeliver_st, SortedDeliver_sa, insertSorted_mem, insertSorted_SortedDeliver_si, sumNetemBytes_app_add, ins_s, st, ins_p, ins_b]; done)
  · (simp_all [insertSorted, SortedDeliver, sumNetemBytes, allPosPkt, initNetem, stepNetem, runNetem, ValidNetem, netemWitnessOps, allPosPkt_mem, sumNetemBytes_append, allPosPkt_append, insertSorted_ins_len, insertSorted_ins, sumNetemBytes_insertSorted, allPosPkt_insertSorted, allPosPkt_cat, allPosPkt_gp, SortedDeliver_so, SortedDeliver_st, SortedDeliver_sa, insertSorted_mem, insertSorted_SortedDeliver_si, sumNetemBytes_app_add, ins_s, st, ins_p, ins_b]; done)
  · (simp_all [insertSorted, SortedDeliver, sumNetemBytes, allPosPkt, initNetem, stepNetem, runNetem, ValidNetem, netemWitnessOps, allPosPkt_mem, sumNetemBytes_append, allPosPkt_append, insertSorted_ins_len, insertSorted_ins, sumNetemBytes_insertSorted, allPosPkt_insertSorted, allPosPkt_cat, allPosPkt_gp, SortedDeliver_so, SortedDeliver_st, SortedDeliver_sa, insertSorted_mem, insertSorted_SortedDeliver_si, sumNetemBytes_app_add, ins_s, st, ins_p, ins_b]; done)
  · (simp_all [insertSorted, SortedDeliver, sumNetemBytes, allPosPkt, initNetem, stepNetem, runNetem, ValidNetem, netemWitnessOps, allPosPkt_mem, sumNetemBytes_append, allPosPkt_append, insertSorted_ins_len, insertSorted_ins, sumNetemBytes_insertSorted, allPosPkt_insertSorted, allPosPkt_cat, allPosPkt_gp, SortedDeliver_so, SortedDeliver_st, SortedDeliver_sa, insertSorted_mem, insertSorted_SortedDeliver_si, sumNetemBytes_app_add, ins_s, st, ins_p, ins_b]; done)
  · grind [ValidNetem, stepNetem, insertSorted, SortedDeliver, sumNetemBytes, allPosPkt, allPosPkt_mem, sumNetemBytes_append, allPosPkt_append, insertSorted_ins_len, insertSorted_ins, sumNetemBytes_insertSorted, allPosPkt_insertSorted, allPosPkt_cat, allPosPkt_gp, SortedDeliver_so, SortedDeliver_st, SortedDeliver_sa, insertSorted_mem, insertSorted_SortedDeliver_si, sumNetemBytes_app_add, ins_s, st, ins_p, ins_b]
  · grind [ValidNetem, stepNetem, insertSorted, SortedDeliver, sumNetemBytes, allPosPkt, allPosPkt_mem, sumNetemBytes_append, allPosPkt_append, insertSorted_ins_len, insertSorted_ins, sumNetemBytes_insertSorted, allPosPkt_insertSorted, allPosPkt_cat, allPosPkt_gp, SortedDeliver_so, SortedDeliver_st, SortedDeliver_sa, insertSorted_mem, insertSorted_SortedDeliver_si, sumNetemBytes_app_add, ins_s, st, ins_p, ins_b]
  · grind [ValidNetem, stepNetem, insertSorted, SortedDeliver, sumNetemBytes, allPosPkt, allPosPkt_mem, sumNetemBytes_append, allPosPkt_append, insertSorted_ins_len, insertSorted_ins, sumNetemBytes_insertSorted, allPosPkt_insertSorted, allPosPkt_cat, allPosPkt_gp, SortedDeliver_so, SortedDeliver_st, SortedDeliver_sa, insertSorted_mem, insertSorted_SortedDeliver_si, sumNetemBytes_app_add, ins_s, st, ins_p, ins_b]
  · grind [ValidNetem, stepNetem, insertSorted, SortedDeliver, sumNetemBytes, allPosPkt, allPosPkt_mem, sumNetemBytes_append, allPosPkt_append, insertSorted_ins_len, insertSorted_ins, sumNetemBytes_insertSorted, allPosPkt_insertSorted, allPosPkt_cat, allPosPkt_gp, SortedDeliver_so, SortedDeliver_st, SortedDeliver_sa, insertSorted_mem, insertSorted_SortedDeliver_si, sumNetemBytes_app_add, ins_s, st, ins_p, ins_b]
  · grind [ValidNetem, stepNetem, insertSorted, SortedDeliver, sumNetemBytes, allPosPkt, allPosPkt_mem, sumNetemBytes_append, allPosPkt_append, insertSorted_ins_len, insertSorted_ins, sumNetemBytes_insertSorted, allPosPkt_insertSorted, allPosPkt_cat, allPosPkt_gp, SortedDeliver_so, SortedDeliver_st, SortedDeliver_sa, insertSorted_mem, insertSorted_SortedDeliver_si, sumNetemBytes_app_add, ins_s, st, ins_p, ins_b]
  · (simp_all [insertSorted, SortedDeliver, sumNetemBytes, allPosPkt, initNetem, stepNetem, runNetem, ValidNetem, netemWitnessOps, allPosPkt_mem, sumNetemBytes_append, allPosPkt_append, insertSorted_ins_len, insertSorted_ins, sumNetemBytes_insertSorted, allPosPkt_insertSorted, allPosPkt_cat, allPosPkt_gp, SortedDeliver_so, SortedDeliver_st, SortedDeliver_sa, insertSorted_mem, insertSorted_SortedDeliver_si, sumNetemBytes_app_add, ins_s, st, ins_p, ins_b]; done)
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runNetem, insertSorted, SortedDeliver, sumNetemBytes, allPosPkt, allPosPkt_mem, sumNetemBytes_append, allPosPkt_append, insertSorted_ins_len, insertSorted_ins, sumNetemBytes_insertSorted, allPosPkt_insertSorted, allPosPkt_cat, allPosPkt_gp, SortedDeliver_so, SortedDeliver_st, SortedDeliver_sa, insertSorted_mem, insertSorted_SortedDeliver_si, sumNetemBytes_app_add, ins_s, st, ins_p, ins_b]
       | cons op t ih =>
         simp only [runNetem] at *
         have h1 := ih (stepNetem s op)
         cases op <;> simp only [stepNetem] at * <;> (repeat' split at *) <;> first | omega | grind [ValidNetem, insertSorted, SortedDeliver, sumNetemBytes, allPosPkt, allPosPkt_mem, sumNetemBytes_append, allPosPkt_append, insertSorted_ins_len, insertSorted_ins, sumNetemBytes_insertSorted, allPosPkt_insertSorted, allPosPkt_cat, allPosPkt_gp, SortedDeliver_so, SortedDeliver_st, SortedDeliver_sa, insertSorted_mem, insertSorted_SortedDeliver_si, sumNetemBytes_app_add, ins_s, st, ins_p, ins_b])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runNetem, insertSorted, SortedDeliver, sumNetemBytes, allPosPkt, allPosPkt_mem, sumNetemBytes_append, allPosPkt_append, insertSorted_ins_len, insertSorted_ins, sumNetemBytes_insertSorted, allPosPkt_insertSorted, allPosPkt_cat, allPosPkt_gp, SortedDeliver_so, SortedDeliver_st, SortedDeliver_sa, insertSorted_mem, insertSorted_SortedDeliver_si, sumNetemBytes_app_add, ins_s, st, ins_p, ins_b]
       | cons op t ih =>
         simp only [runNetem] at *
         have h1 := ih (stepNetem s op)
         cases op <;> simp only [stepNetem] at * <;> (repeat' split at *) <;> first | omega | grind [ValidNetem, insertSorted, SortedDeliver, sumNetemBytes, allPosPkt, allPosPkt_mem, sumNetemBytes_append, allPosPkt_append, insertSorted_ins_len, insertSorted_ins, sumNetemBytes_insertSorted, allPosPkt_insertSorted, allPosPkt_cat, allPosPkt_gp, SortedDeliver_so, SortedDeliver_st, SortedDeliver_sa, insertSorted_mem, insertSorted_SortedDeliver_si, sumNetemBytes_app_add, ins_s, st, ins_p, ins_b])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runNetem, insertSorted, SortedDeliver, sumNetemBytes, allPosPkt, allPosPkt_mem, sumNetemBytes_append, allPosPkt_append, insertSorted_ins_len, insertSorted_ins, sumNetemBytes_insertSorted, allPosPkt_insertSorted, allPosPkt_cat, allPosPkt_gp, SortedDeliver_so, SortedDeliver_st, SortedDeliver_sa, insertSorted_mem, insertSorted_SortedDeliver_si, sumNetemBytes_app_add, ins_s, st, ins_p, ins_b]
       | cons op t ih =>
         simp only [runNetem] at *
         have h1 := ih (stepNetem s op)
         cases op <;> simp only [stepNetem] at * <;> (repeat' split at *) <;> first | omega | grind [ValidNetem, insertSorted, SortedDeliver, sumNetemBytes, allPosPkt, allPosPkt_mem, sumNetemBytes_append, allPosPkt_append, insertSorted_ins_len, insertSorted_ins, sumNetemBytes_insertSorted, allPosPkt_insertSorted, allPosPkt_cat, allPosPkt_gp, SortedDeliver_so, SortedDeliver_st, SortedDeliver_sa, insertSorted_mem, insertSorted_SortedDeliver_si, sumNetemBytes_app_add, ins_s, st, ins_p, ins_b])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runNetem, insertSorted, SortedDeliver, sumNetemBytes, allPosPkt, allPosPkt_mem, sumNetemBytes_append, allPosPkt_append, insertSorted_ins_len, insertSorted_ins, sumNetemBytes_insertSorted, allPosPkt_insertSorted, allPosPkt_cat, allPosPkt_gp, SortedDeliver_so, SortedDeliver_st, SortedDeliver_sa, insertSorted_mem, insertSorted_SortedDeliver_si, sumNetemBytes_app_add, ins_s, st, ins_p, ins_b]
       | cons op t ih =>
         simp only [runNetem] at *
         have h1 := ih (stepNetem s op)
         cases op <;> simp only [stepNetem] at * <;> (repeat' split at *) <;> first | omega | grind [ValidNetem, insertSorted, SortedDeliver, sumNetemBytes, allPosPkt, allPosPkt_mem, sumNetemBytes_append, allPosPkt_append, insertSorted_ins_len, insertSorted_ins, sumNetemBytes_insertSorted, allPosPkt_insertSorted, allPosPkt_cat, allPosPkt_gp, SortedDeliver_so, SortedDeliver_st, SortedDeliver_sa, insertSorted_mem, insertSorted_SortedDeliver_si, sumNetemBytes_app_add, ins_s, st, ins_p, ins_b])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runNetem, insertSorted, SortedDeliver, sumNetemBytes, allPosPkt, allPosPkt_mem, sumNetemBytes_append, allPosPkt_append, insertSorted_ins_len, insertSorted_ins, sumNetemBytes_insertSorted, allPosPkt_insertSorted, allPosPkt_cat, allPosPkt_gp, SortedDeliver_so, SortedDeliver_st, SortedDeliver_sa, insertSorted_mem, insertSorted_SortedDeliver_si, sumNetemBytes_app_add, ins_s, st, ins_p, ins_b]
       | cons op t ih =>
         simp only [runNetem] at *
         have h1 := ih (stepNetem s op)
         cases op <;> simp only [stepNetem] at * <;> (repeat' split at *) <;> first | omega | grind [ValidNetem, insertSorted, SortedDeliver, sumNetemBytes, allPosPkt, allPosPkt_mem, sumNetemBytes_append, allPosPkt_append, insertSorted_ins_len, insertSorted_ins, sumNetemBytes_insertSorted, allPosPkt_insertSorted, allPosPkt_cat, allPosPkt_gp, SortedDeliver_so, SortedDeliver_st, SortedDeliver_sa, insertSorted_mem, insertSorted_SortedDeliver_si, sumNetemBytes_app_add, ins_s, st, ins_p, ins_b])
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
