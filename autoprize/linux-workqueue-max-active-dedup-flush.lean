/-
  AutoPrize (autoprize.org), problem linux-workqueue-max-active-dedup-flush
  Accepted 2026-12-31, proof id 59731, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem NoDupWork_append (l : List Nat) (a : Nat) (h : NoDupWork l) (h2 : a ∉ l) : NoDupWork (l ++ [a]) := by
  induction l <;> first | grind [NoDupWork] | grind (splits := 20) [NoDupWork, Option.isSome]
theorem NoDupWork_app (l : List Nat) (m : List Nat) (h : NoDupWork (l ++ m)) : NoDupWork l := by
  induction l <;> first | grind [NoDupWork] | grind (splits := 20) [NoDupWork, Option.isSome]
theorem NoDupWork_cat (l m : List Nat) : NoDupWork (l ++ m) ↔ NoDupWork l ∧ NoDupWork m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupWork] | grind (splits := 20) [NoDupWork, Option.isSome]
theorem NoDupWork_nap (l m : List Nat) : NoDupWork (l ++ m) ↔ NoDupWork l ∧ NoDupWork m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupWork] | grind (splits := 20) [NoDupWork, Option.isSome]
theorem NoDupWork_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupWork l) : NoDupWork (l.filter p) := by
  induction l <;> first | grind [NoDupWork, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupWork, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupWork_ner (x : Nat) (l : List Nat) (h : NoDupWork l) : NoDupWork (l.erase x) := by
  induction l <;> first | grind [NoDupWork, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupWork, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupWork_nfl (k : Nat) (l : List Nat) (h : NoDupWork l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupWork, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupWork, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem removeWork_pm (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ (removeWork k l).1) : x ∈ l := by
  induction l <;> first | grind [removeWork] | grind (splits := 20) [removeWork, Option.isSome]
theorem removeWork_pl (k : Nat) (l : List Nat) (h : (removeWork k l).2 = true) : (removeWork k l).1.length + 1 = l.length := by
  induction l <;> first | grind [removeWork] | grind (splits := 20) [removeWork, Option.isSome]
theorem removeWork_pf (k : Nat) (l : List Nat) (h : (removeWork k l).2 = false) : (removeWork k l).1 = l := by
  induction l <;> first | grind [removeWork] | grind (splits := 20) [removeWork, Option.isSome]
theorem NoDupWork_removeWork_pp (k : Nat) (l : List Nat) (h : NoDupWork l) : NoDupWork (removeWork k l).1 := by
  induction l <;> first | grind [removeWork, NoDupWork, removeWork_pm] | grind (splits := 20) [removeWork, NoDupWork, removeWork_pm, Option.isSome]
theorem np (l : List Nat) : NoDupWork l ↔ l.Nodup := by
  induction l <;> simp_all [NoDupWork]
theorem rsub (x : Nat) (l : List Nat) : (removeWork x l).1.Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a t ih => simp only [removeWork]; split
                   · exact List.sublist_cons_self _ _
                   · exact ih.cons₂ a
theorem rl (x : Nat) (l : List Nat) (h : (removeWork x l).2 = true) : (removeWork x l).1.length + 1 = l.length := by
  induction l with
  | nil => simp [removeWork] at h
  | cons a t ih => simp only [removeWork] at h ⊢; split at h
                   · rename_i c; simp [c]
                   · rename_i c; simp [c]; exact ih h
theorem rk (x : Nat) (l : List Nat) (h : x ∈ l) : (removeWork x l).2 = true := by
  induction l with
  | nil => simp at h
  | cons a t ih => simp only [removeWork]; split
                   · rfl
                   · rename_i c; simp at c; rcases List.mem_cons.1 h with e | h
                     · exact absurd e.symm c
                     · exact ih h
theorem n1 (x : Nat) (a b : List Nat) (h : NoDupWork (a ++ b)) : NoDupWork ((removeWork x a).1 ++ b) := by
  rw [np] at *; exact h.sublist ((rsub x a).append (List.Sublist.refl _))
theorem n2 (x : Nat) (a b : List Nat) (h : NoDupWork (a ++ b)) : NoDupWork (a ++ (removeWork x b).1) := by
  rw [np] at *; exact h.sublist ((List.Sublist.refl _).append (rsub x b))
theorem n3 (x n : Nat) (a b : List Nat) (h : NoDupWork (a ++ n :: b)) : NoDupWork ((removeWork x a).1 ++ [n] ++ b) := by
  have := n1 x a _ h; simpa using this
theorem l3 (x n : Nat) (a : List Nat) (h : (removeWork x a).2 = true) : ((removeWork x a).1 ++ [n]).length = a.length := by
  have := rl x a h; simp [this]
theorem cw (s : PwqState) (w n : Nat) (r : List Nat) (h : w ∈ s.active) (h2 : s.inactive = n :: r) : stepPwq s (.completeWork w) = { s with active := (removeWork w s.active).1 ++ [n], inactive := r, completedTotal := s.completedTotal + 1, activatedTotal := s.activatedTotal + 1 } := by
  simp [stepPwq, rk _ _ h, h2]
--nohint np
--nohint rsub
--nohint rk
--nohint cw

theorem step_ok (s : PwqState) (op : PwqOp) (h : ValidPwq s) : ValidPwq (stepPwq s op) := by
  simp only [ValidPwq] at h
  cases op <;> (try simp only [stepPwq]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidPwq]); (repeat' apply And.intro) <;> first | omega | grind [ValidPwq, NoDupWork, removeWork, isPending, NoDupWork_append, NoDupWork_app, NoDupWork_cat, NoDupWork_nap, NoDupWork_nfi, NoDupWork_ner, NoDupWork_nfl, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWork_removeWork_pp, rl, n1, n2, n3, l3] | grind (splits := 20) [ValidPwq, Option.isSome, NoDupWork, removeWork, isPending, NoDupWork_append, NoDupWork_app, NoDupWork_cat, NoDupWork_nap, NoDupWork_nfi, NoDupWork_ner, NoDupWork_nfl, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWork_removeWork_pp, rl, n1, n2, n3, l3] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidPwq, NoDupWork, removeWork, isPending, NoDupWork_append, NoDupWork_app, NoDupWork_cat, NoDupWork_nap, NoDupWork_nfi, NoDupWork_ner, NoDupWork_nfl, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWork_removeWork_pp, rl, n1, n2, n3, l3]) | ((skip) <;> grind [ValidPwq, Option.isSome, NoDupWork, removeWork, isPending, NoDupWork_append, NoDupWork_app, NoDupWork_cat, NoDupWork_nap, NoDupWork_nfi, NoDupWork_ner, NoDupWork_nfl, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWork_removeWork_pp, rl, n1, n2, n3, l3]) | (simp_all [Option.isSome]; grind [NoDupWork, removeWork, isPending, NoDupWork_append, NoDupWork_app, NoDupWork_cat, NoDupWork_nap, NoDupWork_nfi, NoDupWork_ner, NoDupWork_nfl, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWork_removeWork_pp, rl, n1, n2, n3, l3]) | grind (splits := 25) (ematch := 10) [ValidPwq, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, NoDupWork, removeWork, isPending, NoDupWork_append, NoDupWork_app, NoDupWork_cat, NoDupWork_nap, NoDupWork_nfi, NoDupWork_ner, NoDupWork_nfl, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWork_removeWork_pp, rl, n1, n2, n3, l3]))
theorem run_ok (ops : List PwqOp) : ∀ s, ValidPwq s → ValidPwq (runPwq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidPwq (initPwq ) := by
  first | (simp [ValidPwq, initPwq, NoDupWork, removeWork, isPending, NoDupWork_append, NoDupWork_app, NoDupWork_cat, NoDupWork_nap, NoDupWork_nfi, NoDupWork_ner, NoDupWork_nfl, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWork_removeWork_pp, rl, n1, n2, n3, l3]; done) | grind [ValidPwq, initPwq, NoDupWork, removeWork, isPending, NoDupWork_append, NoDupWork_app, NoDupWork_cat, NoDupWork_nap, NoDupWork_nfi, NoDupWork_ner, NoDupWork_nfl, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWork_removeWork_pp, rl, n1, n2, n3, l3] | (simp [ValidPwq, initPwq, NoDupWork, removeWork, isPending, NoDupWork_append, NoDupWork_app, NoDupWork_cat, NoDupWork_nap, NoDupWork_nfi, NoDupWork_ner, NoDupWork_nfl, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWork_removeWork_pp, rl, n1, n2, n3, l3]; omega)
theorem reach_ok  (ops : List PwqOp) : ValidPwq (runPwq (initPwq ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runPwq (initPwq ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPwq, initPwq, NoDupWork, removeWork, isPending, NoDupWork_append, NoDupWork_app, NoDupWork_cat, NoDupWork_nap, NoDupWork_nfi, NoDupWork_ner, NoDupWork_nfl, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWork_removeWork_pp, rl, n1, n2, n3, l3]; done) | grind [ValidPwq, initPwq, NoDupWork, removeWork, isPending, NoDupWork_append, NoDupWork_app, NoDupWork_cat, NoDupWork_nap, NoDupWork_nfi, NoDupWork_ner, NoDupWork_nfl, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWork_removeWork_pp, rl, n1, n2, n3, l3] | (simp [ValidPwq, initPwq, NoDupWork, removeWork, isPending, NoDupWork_append, NoDupWork_app, NoDupWork_cat, NoDupWork_nap, NoDupWork_nfi, NoDupWork_ner, NoDupWork_nfl, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWork_removeWork_pp, rl, n1, n2, n3, l3]; omega))
  · (simp_all [NoDupWork, removeWork, isPending, initPwq, stepPwq, runPwq, ValidPwq, pwqWitnessTrace, NoDupWork_append, NoDupWork_app, NoDupWork_cat, NoDupWork_nap, NoDupWork_nfi, NoDupWork_ner, NoDupWork_nfl, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWork_removeWork_pp, rl, n1, n2, n3, l3]; done)
  · (simp_all [NoDupWork, removeWork, isPending, initPwq, stepPwq, runPwq, ValidPwq, pwqWitnessTrace, NoDupWork_append, NoDupWork_app, NoDupWork_cat, NoDupWork_nap, NoDupWork_nfi, NoDupWork_ner, NoDupWork_nfl, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWork_removeWork_pp, rl, n1, n2, n3, l3]; done)
  · (simp_all [NoDupWork, removeWork, isPending, initPwq, stepPwq, runPwq, ValidPwq, pwqWitnessTrace, NoDupWork_append, NoDupWork_app, NoDupWork_cat, NoDupWork_nap, NoDupWork_nfi, NoDupWork_ner, NoDupWork_nfl, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWork_removeWork_pp, rl, n1, n2, n3, l3]; done)
  · (simp_all [NoDupWork, removeWork, isPending, initPwq, stepPwq, runPwq, ValidPwq, pwqWitnessTrace, NoDupWork_append, NoDupWork_app, NoDupWork_cat, NoDupWork_nap, NoDupWork_nfi, NoDupWork_ner, NoDupWork_nfl, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWork_removeWork_pp, rl, n1, n2, n3, l3]; done)
  · (simp_all [NoDupWork, removeWork, isPending, initPwq, stepPwq, runPwq, ValidPwq, pwqWitnessTrace, NoDupWork_append, NoDupWork_app, NoDupWork_cat, NoDupWork_nap, NoDupWork_nfi, NoDupWork_ner, NoDupWork_nfl, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWork_removeWork_pp, rl, n1, n2, n3, l3]; done)
  · (simp_all [NoDupWork, removeWork, isPending, initPwq, stepPwq, runPwq, ValidPwq, pwqWitnessTrace, NoDupWork_append, NoDupWork_app, NoDupWork_cat, NoDupWork_nap, NoDupWork_nfi, NoDupWork_ner, NoDupWork_nfl, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWork_removeWork_pp, rl, n1, n2, n3, l3]; done)
  · (simp_all [NoDupWork, removeWork, isPending, initPwq, stepPwq, runPwq, ValidPwq, pwqWitnessTrace, NoDupWork_append, NoDupWork_app, NoDupWork_cat, NoDupWork_nap, NoDupWork_nfi, NoDupWork_ner, NoDupWork_nfl, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWork_removeWork_pp, rl, n1, n2, n3, l3]; done)
  · rw [cw _ _ _ _ ‹_› ‹_›]
  · rw [cw _ _ _ _ ‹_› ‹_›]; simp
  · rw [cw _ _ _ _ ‹_› ‹_›]
  · rw [cw _ _ _ _ ‹_› ‹_›]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPwq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupWork, removeWork, isPending, NoDupWork_append, NoDupWork_app, NoDupWork_cat, NoDupWork_nap, NoDupWork_nfi, NoDupWork_ner, NoDupWork_nfl, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWork_removeWork_pp, rl, n1, n2, n3, l3])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPwq]) <;> (repeat' split) <;> first | rfl | grind [NoDupWork, removeWork, isPending, NoDupWork_append, NoDupWork_app, NoDupWork_cat, NoDupWork_nap, NoDupWork_nfi, NoDupWork_ner, NoDupWork_nfl, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWork_removeWork_pp, rl, n1, n2, n3, l3]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPwq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupWork, removeWork, isPending, NoDupWork_append, NoDupWork_app, NoDupWork_cat, NoDupWork_nap, NoDupWork_nfi, NoDupWork_ner, NoDupWork_nfl, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWork_removeWork_pp, rl, n1, n2, n3, l3])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPwq]) <;> (repeat' split) <;> first | rfl | grind [NoDupWork, removeWork, isPending, NoDupWork_append, NoDupWork_app, NoDupWork_cat, NoDupWork_nap, NoDupWork_nfi, NoDupWork_ner, NoDupWork_nfl, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWork_removeWork_pp, rl, n1, n2, n3, l3]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPwq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupWork, removeWork, isPending, NoDupWork_append, NoDupWork_app, NoDupWork_cat, NoDupWork_nap, NoDupWork_nfi, NoDupWork_ner, NoDupWork_nfl, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWork_removeWork_pp, rl, n1, n2, n3, l3])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPwq]) <;> (repeat' split) <;> first | rfl | grind [NoDupWork, removeWork, isPending, NoDupWork_append, NoDupWork_app, NoDupWork_cat, NoDupWork_nap, NoDupWork_nfi, NoDupWork_ner, NoDupWork_nfl, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWork_removeWork_pp, rl, n1, n2, n3, l3]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPwq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupWork, removeWork, isPending, NoDupWork_append, NoDupWork_app, NoDupWork_cat, NoDupWork_nap, NoDupWork_nfi, NoDupWork_ner, NoDupWork_nfl, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWork_removeWork_pp, rl, n1, n2, n3, l3])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPwq]) <;> (repeat' split) <;> first | rfl | grind [NoDupWork, removeWork, isPending, NoDupWork_append, NoDupWork_app, NoDupWork_cat, NoDupWork_nap, NoDupWork_nfi, NoDupWork_ner, NoDupWork_nfl, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWork_removeWork_pp, rl, n1, n2, n3, l3]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPwq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupWork, removeWork, isPending, NoDupWork_append, NoDupWork_app, NoDupWork_cat, NoDupWork_nap, NoDupWork_nfi, NoDupWork_ner, NoDupWork_nfl, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWork_removeWork_pp, rl, n1, n2, n3, l3])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPwq]) <;> (repeat' split) <;> first | rfl | grind [NoDupWork, removeWork, isPending, NoDupWork_append, NoDupWork_app, NoDupWork_cat, NoDupWork_nap, NoDupWork_nfi, NoDupWork_ner, NoDupWork_nfl, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWork_removeWork_pp, rl, n1, n2, n3, l3]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
