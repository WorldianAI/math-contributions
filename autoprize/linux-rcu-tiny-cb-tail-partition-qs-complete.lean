/-
  AutoPrize (autoprize.org), problem linux-rcu-tiny-cb-tail-partition-qs-complete
  Accepted 2026-12-31, proof id 59676, first solver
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
theorem na (l : List Nat) (x : Nat) (h : NoDupNat l) (h2 : x ∉ l) : NoDupNat (l ++ [x]) := by
  induction l with
  | nil => exact ⟨by simp, trivial⟩
  | cons a t ih =>
    simp only [List.mem_cons, not_or] at h2
    refine ⟨?_, ih h.2 h2.2⟩
    show a ∉ t ++ [x]
    rw [List.mem_append, List.mem_singleton, not_or]; exact ⟨h.1, fun e => h2.1 e.symm⟩
theorem mk (s : TinyRcuState) (h1 : s.donetail ≤ s.curtail) (h2 : s.curtail = s.cbs.length) (h3 : NoDupNat s.enqueuedLog) (h4 : ∀ id ∈ s.enqueuedLog, 0 < id) (h5 : s.softirqPending = true → 0 < s.donetail) (h6 : s.invokedLog ++ s.cbs = s.enqueuedLog) : ValidTinyRcu s := by
  refine ⟨h1, h2, List.take_append_drop _ _, ?_, ?_, h3, h4, h5, h6⟩
  · simp only [donePartition, List.length_take]; omega
  · simp only [waitPartition, List.length_drop]; omega
theorem step_ok (s : TinyRcuState) (op : TinyRcuOp) (h : ValidTinyRcu s) : ValidTinyRcu (stepTinyRcu s op) := by
  have h0 := h
  obtain ⟨h1, h2, _, _, _, h6, h7, h8, h9⟩ := h
  cases op with
  | callRcu c =>
    simp only [stepTinyRcu]; split
    · exact mk _ h1 h2 h6 h7 h8 h9
    · rename_i q; simp at q
      refine mk _ ?_ ?_ ?_ ?_ h8 ?_
      · dsimp only; omega
      · dsimp only; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · exact na _ _ h6 q.2
      · intro x hx; rcases List.mem_append.1 hx with hx | hx
        · exact h7 x hx
        · simp at hx; subst hx; omega
      · dsimp only; rw [← List.append_assoc, h9]
  | rcuQs =>
    simp only [stepTinyRcu]; split
    · exact mk _ (Nat.le_refl _) h2 h6 h7 (fun _ => by dsimp only; omega) h9
    · exact mk _ h1 h2 h6 h7 h8 h9
  | processOneCb =>
    simp only [stepTinyRcu]; split
    · exact mk _ h1 h2 h6 h7 h8 h9
    · rename_i q; simp at q
      split
      · exact mk _ h1 h2 h6 h7 h8 h9
      · rename_i c r e
        rw [e] at h2 h9; simp only [List.length_cons] at h2
        refine mk _ ?_ ?_ h6 h7 ?_ ?_
        · dsimp only; omega
        · dsimp only; omega
        · intro z; simp at z; dsimp only; omega
        · dsimp only; rw [List.append_assoc]; exact h9
  | processAllDone =>
    simp only [stepTinyRcu]
    refine mk _ (Nat.zero_le _) ?_ h6 h7 (fun z => by cases z) ?_
    · dsimp only; rw [List.length_drop]; omega
    · dsimp only; rw [List.append_assoc, List.take_append_drop]; exact h9
--nohint na
--nohint mk


theorem run_ok (ops : List TinyRcuOp) : ∀ s, ValidTinyRcu s → ValidTinyRcu (runTinyRcu s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidTinyRcu (initTinyRcu ) := by
  first | (simp [ValidTinyRcu, initTinyRcu, NoDupNat, donePartition, waitPartition, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done) | grind [ValidTinyRcu, initTinyRcu, NoDupNat, donePartition, waitPartition, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl] | (simp [ValidTinyRcu, initTinyRcu, NoDupNat, donePartition, waitPartition, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; omega)
theorem reach_ok  (ops : List TinyRcuOp) : ValidTinyRcu (runTinyRcu (initTinyRcu ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runTinyRcu (initTinyRcu ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTinyRcu, initTinyRcu, NoDupNat, donePartition, waitPartition, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done) | grind [ValidTinyRcu, initTinyRcu, NoDupNat, donePartition, waitPartition, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl] | (simp [ValidTinyRcu, initTinyRcu, NoDupNat, donePartition, waitPartition, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; omega))
  · grind [ValidTinyRcu, stepTinyRcu, NoDupNat, donePartition, waitPartition, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidTinyRcu, stepTinyRcu, NoDupNat, donePartition, waitPartition, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · (simp_all [NoDupNat, initTinyRcu, donePartition, waitPartition, stepTinyRcu, runTinyRcu, ValidTinyRcu, tinyRcuWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · grind [ValidTinyRcu, stepTinyRcu, NoDupNat, donePartition, waitPartition, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidTinyRcu, stepTinyRcu, NoDupNat, donePartition, waitPartition, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidTinyRcu, stepTinyRcu, NoDupNat, donePartition, waitPartition, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidTinyRcu, stepTinyRcu, NoDupNat, donePartition, waitPartition, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidTinyRcu, stepTinyRcu, NoDupNat, donePartition, waitPartition, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidTinyRcu, stepTinyRcu, NoDupNat, donePartition, waitPartition, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · (simp_all [NoDupNat, initTinyRcu, donePartition, waitPartition, stepTinyRcu, runTinyRcu, ValidTinyRcu, tinyRcuWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · (simp_all [NoDupNat, initTinyRcu, donePartition, waitPartition, stepTinyRcu, runTinyRcu, ValidTinyRcu, tinyRcuWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · rename_i s h
    have h1 := h.1; have h2 := h.2.1
    simp only [runTinyRcu, stepTinyRcu]; split <;> dsimp only <;> apply List.drop_eq_nil_of_le <;> omega
  · rfl
  · rename_i s h
    have h1 := h.1; have h2 := h.2.1
    simp only [runTinyRcu, stepTinyRcu]; split <;> dsimp only <;> omega
  · rfl
  · rename_i s h
    have h1 := h.1; have h2 := h.2.1; have h9 := h.2.2.2.2.2.2.2.2
    simp only [runTinyRcu, stepTinyRcu]; split <;> dsimp only <;> rw [List.take_of_length_le (by omega)] <;> exact h9
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTinyRcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, donePartition, waitPartition, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTinyRcu]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, donePartition, waitPartition, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTinyRcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, donePartition, waitPartition, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTinyRcu]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, donePartition, waitPartition, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTinyRcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, donePartition, waitPartition, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTinyRcu]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, donePartition, waitPartition, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTinyRcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, donePartition, waitPartition, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTinyRcu]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, donePartition, waitPartition, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
