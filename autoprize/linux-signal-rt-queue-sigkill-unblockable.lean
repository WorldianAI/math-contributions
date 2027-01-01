/-
  AutoPrize (autoprize.org), problem linux-signal-rt-queue-sigkill-unblockable
  Accepted 2026-12-31, proof id 60085, first solver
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
theorem removeNat_pm (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ (removeNat k l).1) : x ∈ l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_pl (k : Nat) (l : List Nat) (h : (removeNat k l).2 = true) : (removeNat k l).1.length + 1 = l.length := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_pf (k : Nat) (l : List Nat) (h : (removeNat k l).2 = false) : (removeNat k l).1 = l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem NoDupNat_removeNat_pp (k : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (removeNat k l).1 := by
  induction l <;> first | grind [removeNat, NoDupNat, removeNat_pm] | grind (splits := 20) [removeNat, NoDupNat, removeNat_pm, Option.isSome]
theorem removeFirstRt_pm (k : Nat) (l : List RtSig) (x : RtSig) (h : x ∈ (removeFirstRt k l).1) : x ∈ l := by
  induction l <;> first | grind [removeFirstRt] | grind (splits := 20) [removeFirstRt, Option.isSome]
theorem removeFirstRt_pl (k : Nat) (l : List RtSig) (h : (removeFirstRt k l).2 = true) : (removeFirstRt k l).1.length + 1 = l.length := by
  induction l <;> first | grind [removeFirstRt] | grind (splits := 20) [removeFirstRt, Option.isSome]
theorem removeFirstRt_pf (k : Nat) (l : List RtSig) (h : (removeFirstRt k l).2 = false) : (removeFirstRt k l).1 = l := by
  induction l <;> first | grind [removeFirstRt] | grind (splits := 20) [removeFirstRt, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
--w152
theorem nd (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp [NoDupNat, ih]
theorem rn (k : Nat) (l : List Nat) : (removeNat k l).1.Sublist l ∧ (((removeNat k l).2 = true ∧ (removeNat k l).1.length + 1 = l.length) ∨ ((removeNat k l).2 = false ∧ (removeNat k l).1 = l)) ∧ ∀ x ∈ l, x ≠ k → x ∈ (removeNat k l).1 := by
  induction l with
  | nil => simp [removeNat]
  | cons a t ih => simp only [removeNat]; split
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
theorem rr (k : Nat) (l : List RtSig) : (removeFirstRt k l).1.Sublist l ∧ (((removeFirstRt k l).2 = true ∧ (removeFirstRt k l).1.length + 1 = l.length) ∨ ((removeFirstRt k l).2 = false ∧ (removeFirstRt k l).1 = l)) ∧ ∀ x ∈ l, x.sig ≠ k → x ∈ (removeFirstRt k l).1 := by
  induction l with
  | nil => simp [removeFirstRt]
  | cons a t ih => simp only [removeFirstRt]; split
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
theorem step_ok (s : SigState) (op : SigOp) (h : ValidSig s) : ValidSig (stepSig s op) := by
  have h0 := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  cases op with
  | blockSig g =>
    simp only [stepSig]; split
    · exact h0
    · rename_i c; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at c; split
      · exact h0
      · rename_i d; simp only [List.contains_iff_mem] at d
        refine ⟨?_, ?_, ?_, h4, h5, h6, h7, h8, h9⟩
        · simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨h1, by omega⟩
        · simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨h2, by omega⟩
        · rw [nd] at h3 ⊢; rw [List.nodup_append]; exact ⟨h3, by simp, fun a ha b hb e => by simp at hb; subst hb; subst e; exact d ha⟩
  | unblockSig g =>
    have r := (rn g s.blocked).1
    simp only [stepSig]
    exact ⟨fun e => h1 (r.subset e), fun e => h2 (r.subset e), (nd _).2 (((nd _).1 h3).sublist r), h4, h5, h6, h7, h8, h9⟩
  | sendSig g v =>
    simp only [stepSig]; split
    · rename_i c; simp at c; split
      · exact h0
      · rename_i d; simp only [List.contains_iff_mem] at d
        refine ⟨h1, h2, h3, ?_, ?_, h6, h7, by simp only [List.length_append, List.length_singleton]; omega, h9⟩
        · rw [nd] at h4 ⊢; rw [List.nodup_append]; exact ⟨h4, by simp, fun a ha b hb e => by simp at hb; subst hb; subst e; exact d ha⟩
        · intro x hx; rcases List.mem_append.1 hx with q | q
          · exact h5 x q
          · simp at q; rw [q]; exact c
    · split
      · rename_i c; simp at c; split
        · exact h0
        · rename_i d; simp only [decide_eq_true_eq] at d
          refine ⟨h1, h2, h3, h4, h5, ?_, by simp only [List.length_append, List.length_singleton]; omega, h8, by simp only [List.length_append, List.length_singleton]; omega⟩
          intro x hx; rcases List.mem_append.1 hx with q | q
          · exact h6 x q
          · simp at q; rw [q]; exact c
      · exact h0
  | dequeueSignal =>
    simp only [stepSig]; split
    · rename_i g _; split
      · rename_i c; obtain ⟨r1, r2, _⟩ := rn g s.stdPending; rcases r2 with ⟨_, l⟩ | ⟨l, _⟩
        · exact ⟨h1, h2, h3, (nd _).2 (((nd _).1 h4).sublist r1), fun x hx => h5 x (r1.subset hx), h6, h7, by simp only; omega, h9⟩
        · rw [l] at c; cases c
      · exact h0
    · split
      · rename_i g _; split
        · rename_i c; obtain ⟨r1, r2, _⟩ := rr g s.rtQueue; rcases r2 with ⟨_, l⟩ | ⟨l, _⟩
          · exact ⟨h1, h2, h3, h4, h5, fun x hx => h6 x (r1.subset hx), by simp only; omega, h8, by simp only; omega⟩
          · rw [l] at c; cases c
        · exact h0
      · exact h0
--nohint nd
--nohint rn
--nohint rr
--nohint step_ok


theorem run_ok (ops : List SigOp) : ∀ s, ValidSig s → ValidSig (runSig s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (rlimit : Nat) : ValidSig (initSig rlimit) := by
  first | (simp [ValidSig, initSig, NoDupNat, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp, removeFirstRt_pm, removeFirstRt_pl, removeFirstRt_pf]; done) | grind [ValidSig, initSig, NoDupNat, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp, removeFirstRt_pm, removeFirstRt_pl, removeFirstRt_pf] | (simp [ValidSig, initSig, NoDupNat, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp, removeFirstRt_pm, removeFirstRt_pl, removeFirstRt_pf]; omega)
theorem reach_ok (rlimit : Nat) (ops : List SigOp) : ValidSig (runSig (initSig rlimit) ops) := run_ok ops _ (init_ok rlimit)
grind_pattern reach_ok => runSig (initSig rlimit) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSig, initSig, NoDupNat, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp, removeFirstRt_pm, removeFirstRt_pl, removeFirstRt_pf]; done) | grind [ValidSig, initSig, NoDupNat, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp, removeFirstRt_pm, removeFirstRt_pl, removeFirstRt_pf] | (simp [ValidSig, initSig, NoDupNat, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp, removeFirstRt_pm, removeFirstRt_pl, removeFirstRt_pf]; omega))
  · rfl
  · rfl
  · (simp_all [NoDupNat, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, initSig, stepSig, runSig, ValidSig, sigWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp, removeFirstRt_pm, removeFirstRt_pl, removeFirstRt_pf]; done)
  · (simp_all [NoDupNat, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, initSig, stepSig, runSig, ValidSig, sigWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp, removeFirstRt_pm, removeFirstRt_pl, removeFirstRt_pf]; done)
  · grind [ValidSig, stepSig, NoDupNat, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp, removeFirstRt_pm, removeFirstRt_pl, removeFirstRt_pf]
  · grind [ValidSig, stepSig, NoDupNat, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp, removeFirstRt_pm, removeFirstRt_pl, removeFirstRt_pf]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp, removeFirstRt_pm, removeFirstRt_pl, removeFirstRt_pf])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp, removeFirstRt_pm, removeFirstRt_pl, removeFirstRt_pf]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp, removeFirstRt_pm, removeFirstRt_pl, removeFirstRt_pf])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp, removeFirstRt_pm, removeFirstRt_pl, removeFirstRt_pf]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp, removeFirstRt_pm, removeFirstRt_pl, removeFirstRt_pf])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp, removeFirstRt_pm, removeFirstRt_pl, removeFirstRt_pf]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp, removeFirstRt_pm, removeFirstRt_pl, removeFirstRt_pf])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp, removeFirstRt_pm, removeFirstRt_pl, removeFirstRt_pf]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp, removeFirstRt_pm, removeFirstRt_pl, removeFirstRt_pf])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp, removeFirstRt_pm, removeFirstRt_pl, removeFirstRt_pf]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp, removeFirstRt_pm, removeFirstRt_pl, removeFirstRt_pf])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp, removeFirstRt_pm, removeFirstRt_pl, removeFirstRt_pf]))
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
