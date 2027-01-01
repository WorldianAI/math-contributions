/-
  AutoPrize (autoprize.org), problem linux-signal-rt-sigqueue-coalesce-unblockable
  Accepted 2026-12-31, proof id 60086, first solver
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
theorem removeFirst_pm (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ (removeFirst k l).1) : x ∈ l := by
  induction l <;> first | grind [removeFirst] | grind (splits := 20) [removeFirst, Option.isSome]
theorem removeFirst_pl (k : Nat) (l : List Nat) (h : (removeFirst k l).2 = true) : (removeFirst k l).1.length + 1 = l.length := by
  induction l <;> first | grind [removeFirst] | grind (splits := 20) [removeFirst, Option.isSome]
theorem removeFirst_pf (k : Nat) (l : List Nat) (h : (removeFirst k l).2 = false) : (removeFirst k l).1 = l := by
  induction l <;> first | grind [removeFirst] | grind (splits := 20) [removeFirst, Option.isSome]
theorem NoDupNat_removeFirst_pp (k : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (removeFirst k l).1 := by
  induction l <;> first | grind [removeFirst, NoDupNat, removeFirst_pm] | grind (splits := 20) [removeFirst, NoDupNat, removeFirst_pm, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
--w152
theorem nd (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp [NoDupNat, ih]
theorem rf (k : Nat) (l : List Nat) : (removeFirst k l).1.Sublist l ∧ (((removeFirst k l).2 = true ∧ (removeFirst k l).1.length + 1 = l.length) ∨ ((removeFirst k l).2 = false ∧ (removeFirst k l).1 = l)) ∧ ∀ x ∈ l, x ≠ k → x ∈ (removeFirst k l).1 := by
  induction l with
  | nil => simp [removeFirst]
  | cons a t ih => simp only [removeFirst]; split
                   · rename_i c; simp at c; refine ⟨List.sublist_cons_self _ _, Or.inl ⟨rfl, rfl⟩, fun x hx hn => ?_⟩
                     rcases List.mem_cons.1 hx with g | g
                     · rw [g] at hn; exact absurd c hn
                     · exact g
                   · obtain ⟨p, q, r⟩ := ih; refine ⟨p.cons_cons _, ?_, fun x hx hn => ?_⟩
                     · rcases q with ⟨q1, q2⟩ | ⟨q1, q2⟩
                       · exact Or.inl ⟨q1, by simp only [List.length_cons]; omega⟩
                       · exact Or.inr ⟨q1, by simp only [q2]⟩
                     · rcases List.mem_cons.1 hx with g | g
                       · rw [g]; exact List.mem_cons_self
                       · exact List.mem_cons_of_mem _ (r x g hn)
theorem dq (b : List Nat) (l : List Nat) : (dequeueUnblocked b l).1.Sublist l ∧ ((dequeueUnblocked b l).2.isSome = true → (dequeueUnblocked b l).1.length + 1 = l.length) := by
  induction l with
  | nil => simp [dequeueUnblocked]
  | cons a t ih => simp only [dequeueUnblocked]; split
                   · exact ⟨List.sublist_cons_self _ _, fun _ => rfl⟩
                   · exact ⟨ih.1.cons_cons _, fun e => by have := ih.2 e; simp only [List.length_cons]; omega⟩
theorem step_ok (s : SigState) (op : SigOp) (h : ValidSig s) : ValidSig (stepSig s op) := by
  have h0 := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  rw [nd] at h4
  cases op with
  | sendSignal g =>
    simp only [stepSig]; split
    · rename_i c; simp only [isStdSig, decide_eq_true_eq] at c; split
      · exact h0
      · rename_i d; simp only [List.contains_iff_mem] at d
        refine ⟨h1, h2, h3, ?_, ?_, h6, h7, rfl, by simp only [List.length_append, List.length_singleton]; omega, h10⟩
        · rw [nd, List.nodup_append]; exact ⟨h4, by simp, fun a ha b hb e => by simp at hb; subst hb; subst e; exact d ha⟩
        · intro x hx; rcases List.mem_append.1 hx with q | q
          · exact h5 x q
          · simp at q; rw [q]; exact c
    · split
      · rename_i c; simp only [isRtSig, decide_eq_true_eq] at c; split
        · rename_i d; simp only [decide_eq_true_eq] at d
          refine ⟨h1, h2, h3, (nd _).2 h4, h5, ?_, by simp only [List.length_append, List.length_singleton]; omega, rfl, h9, by simp only [List.length_append, List.length_singleton]; omega⟩
          intro x hx; rcases List.mem_append.1 hx with q | q
          · exact h6 x q
          · simp at q; rw [q]; exact c
        · exact h0
      · exact h0
  | blockSig g =>
    simp only [stepSig]; split
    · rename_i c; simp [isUnblockable] at c
      refine ⟨h1, ?_, ?_, (nd _).2 h4, h5, h6, h7, rfl, h9, h10⟩ <;> simp only [List.mem_cons, not_or]
      · exact ⟨fun e => by simp [← e] at c, h2⟩
      · exact ⟨fun e => by simp [← e] at c, h3⟩
    · exact h0
  | unblockSig g =>
    have r := (rf g s.blocked).1
    simp only [stepSig]
    exact ⟨h1, fun e => h2 (r.subset e), fun e => h3 (r.subset e), (nd _).2 h4, h5, h6, h7, rfl, h9, h10⟩
  | dequeueSignal =>
    simp only [stepSig]; split
    · rename_i c; have r := rf 9 s.stdPending
      have l : (removeFirst 9 s.stdPending).1.length + 1 = s.stdPending.length := by
        rcases r.2.1 with q | q
        · exact q.2
        · rw [q.1] at c; cases c
      exact ⟨h1, h2, h3, (nd _).2 (h4.sublist r.1), fun x hx => h5 x (r.1.subset hx), h6, h7, rfl, by simp only; omega, h10⟩
    · split
      · rename_i a b e; have r := dq s.blocked s.stdPending; rw [e] at r; have l := r.2 rfl
        exact ⟨h1, h2, h3, (nd _).2 (h4.sublist r.1), fun x hx => h5 x (r.1.subset hx), h6, h7, rfl, by simp only at l ⊢; omega, h10⟩
      · split
        · rename_i a b e; have r := dq s.blocked s.rtQueue; rw [e] at r; have l := r.2 rfl
          exact ⟨h1, h2, h3, (nd _).2 h4, h5, fun x hx => h6 x (r.1.subset hx), by simp only at l ⊢; omega, rfl, h9, by simp only at l ⊢; omega⟩
        · exact h0
--nohint nd
--nohint rf
--nohint dq
--nohint step_ok


theorem run_ok (ops : List SigOp) : ∀ s, ValidSig s → ValidSig (runSig s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidSig (initSig ) := by
  first | (simp [ValidSig, initSig, NoDupNat, isValidSig, isStdSig, isRtSig, isUnblockable, hasDeliverable, removeFirst, dequeueUnblocked, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirst_pm, removeFirst_pl, removeFirst_pf, NoDupNat_removeFirst_pp]; done) | grind [ValidSig, initSig, NoDupNat, isValidSig, isStdSig, isRtSig, isUnblockable, hasDeliverable, removeFirst, dequeueUnblocked, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirst_pm, removeFirst_pl, removeFirst_pf, NoDupNat_removeFirst_pp] | (simp [ValidSig, initSig, NoDupNat, isValidSig, isStdSig, isRtSig, isUnblockable, hasDeliverable, removeFirst, dequeueUnblocked, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirst_pm, removeFirst_pl, removeFirst_pf, NoDupNat_removeFirst_pp]; omega)
theorem reach_ok  (ops : List SigOp) : ValidSig (runSig (initSig ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runSig (initSig ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSig, initSig, NoDupNat, isValidSig, isStdSig, isRtSig, isUnblockable, hasDeliverable, removeFirst, dequeueUnblocked, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirst_pm, removeFirst_pl, removeFirst_pf, NoDupNat_removeFirst_pp]; done) | grind [ValidSig, initSig, NoDupNat, isValidSig, isStdSig, isRtSig, isUnblockable, hasDeliverable, removeFirst, dequeueUnblocked, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirst_pm, removeFirst_pl, removeFirst_pf, NoDupNat_removeFirst_pp] | (simp [ValidSig, initSig, NoDupNat, isValidSig, isStdSig, isRtSig, isUnblockable, hasDeliverable, removeFirst, dequeueUnblocked, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirst_pm, removeFirst_pl, removeFirst_pf, NoDupNat_removeFirst_pp]; omega))
  · rfl
  · rfl
  · (simp_all [NoDupNat, isValidSig, isStdSig, isRtSig, isUnblockable, hasDeliverable, removeFirst, dequeueUnblocked, initSig, stepSig, runSig, ValidSig, sigWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirst_pm, removeFirst_pl, removeFirst_pf, NoDupNat_removeFirst_pp]; done)
  · (simp_all [NoDupNat, isValidSig, isStdSig, isRtSig, isUnblockable, hasDeliverable, removeFirst, dequeueUnblocked, initSig, stepSig, runSig, ValidSig, sigWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirst_pm, removeFirst_pl, removeFirst_pf, NoDupNat_removeFirst_pp]; done)
  · (simp_all [NoDupNat, isValidSig, isStdSig, isRtSig, isUnblockable, hasDeliverable, removeFirst, dequeueUnblocked, initSig, stepSig, runSig, ValidSig, sigWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirst_pm, removeFirst_pl, removeFirst_pf, NoDupNat_removeFirst_pp]; done)
  · grind [ValidSig, stepSig, NoDupNat, isValidSig, isStdSig, isRtSig, isUnblockable, hasDeliverable, removeFirst, dequeueUnblocked, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirst_pm, removeFirst_pl, removeFirst_pf, NoDupNat_removeFirst_pp]
  · grind [ValidSig, stepSig, NoDupNat, isValidSig, isStdSig, isRtSig, isUnblockable, hasDeliverable, removeFirst, dequeueUnblocked, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirst_pm, removeFirst_pl, removeFirst_pf, NoDupNat_removeFirst_pp]
  · grind [ValidSig, stepSig, NoDupNat, isValidSig, isStdSig, isRtSig, isUnblockable, hasDeliverable, removeFirst, dequeueUnblocked, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirst_pm, removeFirst_pl, removeFirst_pf, NoDupNat_removeFirst_pp]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, isValidSig, isStdSig, isRtSig, isUnblockable, hasDeliverable, removeFirst, dequeueUnblocked, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirst_pm, removeFirst_pl, removeFirst_pf, NoDupNat_removeFirst_pp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, isValidSig, isStdSig, isRtSig, isUnblockable, hasDeliverable, removeFirst, dequeueUnblocked, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirst_pm, removeFirst_pl, removeFirst_pf, NoDupNat_removeFirst_pp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, isValidSig, isStdSig, isRtSig, isUnblockable, hasDeliverable, removeFirst, dequeueUnblocked, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirst_pm, removeFirst_pl, removeFirst_pf, NoDupNat_removeFirst_pp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, isValidSig, isStdSig, isRtSig, isUnblockable, hasDeliverable, removeFirst, dequeueUnblocked, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirst_pm, removeFirst_pl, removeFirst_pf, NoDupNat_removeFirst_pp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, isValidSig, isStdSig, isRtSig, isUnblockable, hasDeliverable, removeFirst, dequeueUnblocked, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirst_pm, removeFirst_pl, removeFirst_pf, NoDupNat_removeFirst_pp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, isValidSig, isStdSig, isRtSig, isUnblockable, hasDeliverable, removeFirst, dequeueUnblocked, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirst_pm, removeFirst_pl, removeFirst_pf, NoDupNat_removeFirst_pp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, isValidSig, isStdSig, isRtSig, isUnblockable, hasDeliverable, removeFirst, dequeueUnblocked, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirst_pm, removeFirst_pl, removeFirst_pf, NoDupNat_removeFirst_pp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, isValidSig, isStdSig, isRtSig, isUnblockable, hasDeliverable, removeFirst, dequeueUnblocked, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirst_pm, removeFirst_pl, removeFirst_pf, NoDupNat_removeFirst_pp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, isValidSig, isStdSig, isRtSig, isUnblockable, hasDeliverable, removeFirst, dequeueUnblocked, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirst_pm, removeFirst_pl, removeFirst_pf, NoDupNat_removeFirst_pp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, isValidSig, isStdSig, isRtSig, isUnblockable, hasDeliverable, removeFirst, dequeueUnblocked, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirst_pm, removeFirst_pl, removeFirst_pf, NoDupNat_removeFirst_pp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, isValidSig, isStdSig, isRtSig, isUnblockable, hasDeliverable, removeFirst, dequeueUnblocked, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirst_pm, removeFirst_pl, removeFirst_pf, NoDupNat_removeFirst_pp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, isValidSig, isStdSig, isRtSig, isUnblockable, hasDeliverable, removeFirst, dequeueUnblocked, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirst_pm, removeFirst_pl, removeFirst_pf, NoDupNat_removeFirst_pp]))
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
