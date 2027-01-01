/-
  AutoPrize (autoprize.org), problem linux-trace-ftrace-direct-tramp-refcnt-ebusy
  Accepted 2026-12-31, proof id 59751, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem removeFirstNat_pm (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ (removeFirstNat k l).1) : x ∈ l := by
  induction l <;> first | grind [removeFirstNat] | grind (splits := 20) [removeFirstNat, Option.isSome]
theorem removeFirstNat_pl (k : Nat) (l : List Nat) (h : (removeFirstNat k l).2 = true) : (removeFirstNat k l).1.length + 1 = l.length := by
  induction l <;> first | grind [removeFirstNat] | grind (splits := 20) [removeFirstNat, Option.isSome]
theorem removeFirstNat_pf (k : Nat) (l : List Nat) (h : (removeFirstNat k l).2 = false) : (removeFirstNat k l).1 = l := by
  induction l <;> first | grind [removeFirstNat] | grind (splits := 20) [removeFirstNat, Option.isSome]
theorem NoDupNat_removeFirstNat_pp (k : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (removeFirstNat k l).1 := by
  induction l <;> first | grind [removeFirstNat, NoDupNat, removeFirstNat_pm] | grind (splits := 20) [removeFirstNat, NoDupNat, removeFirstNat_pm, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
--w90
theorem r1 (k : Nat) (l : List Nat) : ∀ x ∈ (removeFirstNat k l).1, x ∈ l := by
  induction l with
  | nil => simp [removeFirstNat]
  | cons a t ih => intro x hx; simp only [removeFirstNat] at hx; split at hx <;> grind
theorem r2 (k : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (removeFirstNat k l).1 := by
  induction l with
  | nil => exact h
  | cons a t ih => simp only [removeFirstNat]; split
                   · exact h.2
                   · exact ⟨fun q => h.1 (r1 _ _ _ q), ih h.2⟩
theorem r3 (k : Nat) (l : List Nat) (h : (removeFirstNat k l).2 = true) : (removeFirstNat k l).1.length + 1 = l.length := by
  induction l with
  | nil => simp [removeFirstNat] at h
  | cons a t ih =>
    by_cases c : (a == k) = true
    · simp only [removeFirstNat, c, if_true, List.length_cons]
    · simp only [removeFirstNat, c, Bool.false_eq_true, if_false] at h ⊢; simp only [List.length_cons, ih h]

theorem step_ok (s : FtraceState) (op : FtraceOp) (h : ValidFtrace s) : ValidFtrace (stepFtrace s op) := by
  simp only [ValidFtrace] at h
  cases op <;> (try simp only [stepFtrace]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidFtrace]); (repeat' apply And.intro) <;> first | omega | grind [ValidFtrace, NoDupNat, removeFirstNat, syncFlags, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3] | grind (splits := 20) [ValidFtrace, Option.isSome, NoDupNat, removeFirstNat, syncFlags, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3] | (simp_all; done) | ((cases hq0 : s.directOp) <;> simp_all [Option.isSome] <;> grind [ValidFtrace, NoDupNat, removeFirstNat, syncFlags, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3]) | ((cases hq0 : s.directOp) <;> grind [ValidFtrace, Option.isSome, NoDupNat, removeFirstNat, syncFlags, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3]) | (simp_all [Option.isSome]; grind [NoDupNat, removeFirstNat, syncFlags, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3]) | grind (splits := 25) (ematch := 10) [ValidFtrace, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, NoDupNat, removeFirstNat, syncFlags, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3]))
theorem run_ok (ops : List FtraceOp) : ∀ s, ValidFtrace s → ValidFtrace (runFtrace s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidFtrace (initFtrace ) := by
  first | (simp [ValidFtrace, initFtrace, NoDupNat, removeFirstNat, syncFlags, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3]; done) | grind [ValidFtrace, initFtrace, NoDupNat, removeFirstNat, syncFlags, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3] | (simp [ValidFtrace, initFtrace, NoDupNat, removeFirstNat, syncFlags, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3]; omega)
theorem reach_ok  (ops : List FtraceOp) : ValidFtrace (runFtrace (initFtrace ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runFtrace (initFtrace ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidFtrace, initFtrace, NoDupNat, removeFirstNat, syncFlags, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3]; done) | grind [ValidFtrace, initFtrace, NoDupNat, removeFirstNat, syncFlags, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3] | (simp [ValidFtrace, initFtrace, NoDupNat, removeFirstNat, syncFlags, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3]; omega))
  · (simp_all [NoDupNat, removeFirstNat, syncFlags, initFtrace, stepFtrace, runFtrace, ValidFtrace, ftraceWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3]; done)
  · (simp_all [NoDupNat, removeFirstNat, syncFlags, initFtrace, stepFtrace, runFtrace, ValidFtrace, ftraceWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3]; done)
  · (simp_all [NoDupNat, removeFirstNat, syncFlags, initFtrace, stepFtrace, runFtrace, ValidFtrace, ftraceWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3]; done)
  · grind [ValidFtrace, stepFtrace, NoDupNat, removeFirstNat, syncFlags, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3]
  · (simp_all [NoDupNat, removeFirstNat, syncFlags, initFtrace, stepFtrace, runFtrace, ValidFtrace, ftraceWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3]; done)
  · (simp_all [NoDupNat, removeFirstNat, syncFlags, initFtrace, stepFtrace, runFtrace, ValidFtrace, ftraceWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3]; done)
  · (simp_all [NoDupNat, removeFirstNat, syncFlags, initFtrace, stepFtrace, runFtrace, ValidFtrace, ftraceWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3]; done)
  · (simp_all [NoDupNat, removeFirstNat, syncFlags, initFtrace, stepFtrace, runFtrace, ValidFtrace, ftraceWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3]; done)
  · (simp_all [NoDupNat, removeFirstNat, syncFlags, initFtrace, stepFtrace, runFtrace, ValidFtrace, ftraceWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFtrace]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeFirstNat, syncFlags, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFtrace]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeFirstNat, syncFlags, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFtrace]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeFirstNat, syncFlags, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFtrace]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeFirstNat, syncFlags, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFtrace]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeFirstNat, syncFlags, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFtrace]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeFirstNat, syncFlags, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFtrace]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeFirstNat, syncFlags, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFtrace]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeFirstNat, syncFlags, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFtrace]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeFirstNat, syncFlags, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFtrace]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeFirstNat, syncFlags, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFtrace]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeFirstNat, syncFlags, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFtrace]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeFirstNat, syncFlags, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, r1, r2, r3]))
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
