/-
  AutoPrize (autoprize.org), problem linux-net-mptcp-pm-nl-subflow-quota-fsm
  Accepted 2026-12-31, proof id 59826, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem allValidId_mem (l : List Nat) (e : Nat) (h : allValidId l) (hm : e ∈ l) : 1 ≤ e ∧ e ≤ 255 := by
  induction l <;> first | grind [allValidId] | grind (splits := 20) [allValidId, Option.isSome]
theorem allValidId_append (l m : List Nat) : allValidId (l ++ m) ↔ allValidId l ∧ allValidId m := by
  induction l <;> first | grind [allValidId] | grind (splits := 20) [allValidId, Option.isSome]
theorem noDup_append (l : List Nat) (a : Nat) (h : noDup l) (h2 : a ∉ l) : noDup (l ++ [a]) := by
  induction l <;> first | grind [noDup] | grind (splits := 20) [noDup, Option.isSome]
theorem noDup_app (l : List Nat) (m : List Nat) (h : noDup (l ++ m)) : noDup l := by
  induction l <;> first | grind [noDup] | grind (splits := 20) [noDup, Option.isSome]
theorem allValidId_cat (l m : List Nat) : allValidId (l ++ m) ↔ allValidId l ∧ allValidId m := by
  induction l <;> first | grind [allValidId] | grind (splits := 20) [allValidId, Option.isSome]
theorem noDup_cat (l m : List Nat) : noDup (l ++ m) ↔ noDup l ∧ noDup m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDup] | grind (splits := 20) [noDup, Option.isSome]
theorem allValidId_gp  (l : List Nat) (x : Nat) (h : allValidId l) (hm : x ∈ l) : (1 ≤ x ∧ x ≤ 255) := by
  induction l <;> first | grind [allValidId] | grind (splits := 20) [allValidId, Option.isSome]
theorem noDup_nap (l m : List Nat) : noDup (l ++ m) ↔ noDup l ∧ noDup m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [noDup] | grind (splits := 20) [noDup, Option.isSome]
theorem noDup_nfi (p : Nat → Bool) (l : List Nat) (h : noDup l) : noDup (l.filter p) := by
  induction l <;> first | grind [noDup, List.mem_filter, List.filter_cons] | grind (splits := 20) [noDup, List.mem_filter, List.filter_cons, Option.isSome]
theorem noDup_ner (x : Nat) (l : List Nat) (h : noDup l) : noDup (l.erase x) := by
  induction l <;> first | grind [noDup, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [noDup, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem noDup_nfl (k : Nat) (l : List Nat) (h : noDup l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [noDup, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [noDup, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem noDup_n_hh (l : List Nat) : (noDup l) ↔ l.Nodup := by
  induction l with
  | nil => simp [noDup]
  | cons a0 t ih => first | (simp only [noDup, List.nodup_cons, ih]; done) | grind [noDup, List.nodup_cons]
--w87
theorem ne (k : Nat) (l : List Nat) (h : noDup l) : noDup (l.erase k) := by
  induction l with
  | nil => exact h
  | cons a t ih =>
    rw [List.erase_cons]; split
    · exact h.2
    · exact ⟨fun q => h.1 (List.mem_of_mem_erase q), ih h.2⟩
theorem ve (k : Nat) (l : List Nat) (h : allValidId l) : allValidId (l.erase k) := by
  induction l with
  | nil => exact h
  | cons a t ih =>
    rw [List.erase_cons]; split
    · exact h.2.2
    · exact ⟨h.1, h.2.1, ih h.2.2⟩

theorem step_ok (s : PmState) (op : PmOp) (h : ValidPm s) : ValidPm (stepPm s op) := by
  simp only [ValidPm] at h
  cases op <;> (try simp only [stepPm]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidPm]); (repeat' apply And.intro) <;> first | omega | grind [ValidPm, maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve] | grind (splits := 20) [ValidPm, Option.isSome, maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidPm, maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve]) | ((skip) <;> grind [ValidPm, Option.isSome, maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve]) | (simp_all [Option.isSome]; grind [maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve]) | grind (splits := 25) (ematch := 10) [ValidPm, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve]))
theorem run_ok (ops : List PmOp) : ∀ s, ValidPm s → ValidPm (runPm s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (sfLim aaLim : Nat) : ValidPm (initPm sfLim aaLim) := by
  first | (simp [ValidPm, initPm, maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve]; done) | grind [ValidPm, initPm, maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve] | (simp [ValidPm, initPm, maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve]; omega)
theorem reach_ok (sfLim aaLim : Nat) (ops : List PmOp) : ValidPm (runPm (initPm sfLim aaLim) ops) := run_ok ops _ (init_ok sfLim aaLim)
grind_pattern reach_ok => runPm (initPm sfLim aaLim) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPm, initPm, maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve]; done) | grind [ValidPm, initPm, maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve] | (simp [ValidPm, initPm, maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve]; omega))
  · (simp_all [maxPmAddrs, noDup, allValidId, initPm, stepPm, runPm, ValidPm, pmWitnessOps, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve]; done)
  · (simp_all [maxPmAddrs, noDup, allValidId, initPm, stepPm, runPm, ValidPm, pmWitnessOps, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve]; done)
  · (simp_all [maxPmAddrs, noDup, allValidId, initPm, stepPm, runPm, ValidPm, pmWitnessOps, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve]; done)
  · (simp_all [maxPmAddrs, noDup, allValidId, initPm, stepPm, runPm, ValidPm, pmWitnessOps, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve]; done)
  · (simp_all [maxPmAddrs, noDup, allValidId, initPm, stepPm, runPm, ValidPm, pmWitnessOps, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve]; done)
  · grind [ValidPm, stepPm, maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve]
  · grind [ValidPm, stepPm, maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve]
  · grind [ValidPm, stepPm, maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve]
  · grind [ValidPm, stepPm, maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve]
  · grind [ValidPm, stepPm, maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve]
  · grind [ValidPm, stepPm, maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve]
  · grind [ValidPm, stepPm, maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPm]) <;> (repeat' split) <;> first | rfl | grind [maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPm]) <;> (repeat' split) <;> first | rfl | grind [maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPm]) <;> (repeat' split) <;> first | rfl | grind [maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPm]) <;> (repeat' split) <;> first | rfl | grind [maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPm]) <;> (repeat' split) <;> first | rfl | grind [maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPm]) <;> (repeat' split) <;> first | rfl | grind [maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPm]) <;> (repeat' split) <;> first | rfl | grind [maxPmAddrs, noDup, allValidId, allValidId_mem, allValidId_append, noDup_append, noDup_app, allValidId_cat, noDup_cat, allValidId_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, ne, ve]))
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
