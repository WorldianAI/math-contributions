/-
  AutoPrize (autoprize.org), problem linux-time-hrtimer-slack-expiry-earliest-next
  Accepted 2026-12-31, proof id 59723, first solver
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
theorem removeTimer_pm (k : Nat) (l : List Hrtimer) (x : Hrtimer) (h : x ∈ (removeTimer k l).1) : x ∈ l := by
  induction l <;> first | grind [removeTimer] | grind (splits := 20) [removeTimer, Option.isSome]
theorem removeTimer_pl (k : Nat) (l : List Hrtimer) (h : (removeTimer k l).2 = true) : (removeTimer k l).1.length + 1 = l.length := by
  induction l <;> first | grind [removeTimer] | grind (splits := 20) [removeTimer, Option.isSome]
theorem removeTimer_pf (k : Nat) (l : List Hrtimer) (h : (removeTimer k l).2 = false) : (removeTimer k l).1 = l := by
  induction l <;> first | grind [removeTimer] | grind (splits := 20) [removeTimer, Option.isSome]
theorem rsub (x : Nat) (l : List Hrtimer) : (removeTimer x l).1.Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a t ih => simp only [removeTimer]; split
                   · exact List.sublist_cons_self _ _
                   · exact ih.cons₂ a
theorem rl (x : Nat) (l : List Hrtimer) (h : (removeTimer x l).2 = true) : (removeTimer x l).1.length + 1 = l.length := by
  induction l with
  | nil => simp [removeTimer] at h
  | cons a t ih => simp only [removeTimer] at h ⊢; split at h
                   · rename_i c; simp [c]
                   · rename_i c; simp [c]; exact ih h
theorem rmem (x : Nat) (t : Hrtimer) (l : List Hrtimer) (h : t ∈ (removeTimer x l).1) : t ∈ l := (rsub x l).subset h
theorem np (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l <;> simp_all [NoDupNat]
theorem ns (a b : List Hrtimer) (h : a.Sublist b) (h2 : NoDupNat (b.map (fun t => t.tid))) : NoDupNat (a.map (fun t => t.tid)) := by
  rw [np] at *; exact h2.sublist (h.map _)
theorem rn (x : Nat) (l : List Hrtimer) (h2 : NoDupNat (l.map (fun t => t.tid))) : NoDupNat ((removeTimer x l).1.map (fun t => t.tid)) := ns _ _ (rsub x l) h2
theorem fn (p : Hrtimer → Bool) (l : List Hrtimer) (h2 : NoDupNat (l.map (fun t => t.tid))) : NoDupNat ((l.filter p).map (fun t => t.tid)) := ns _ _ List.filter_sublist h2
theorem fl (n : Nat) (l : List Hrtimer) : (l.filter (fun t => decide (t.softexpires ≤ n))).length + (l.filter (fun t => decide (n < t.softexpires))).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases c : a.softexpires ≤ n
    · have c2 : ¬ n < a.softexpires := by omega
      simp only [List.filter_cons, c, c2, decide_true, decide_false, if_true, Bool.false_eq_true, if_false, List.length_cons]; omega
    · have c2 : n < a.softexpires := by omega
      simp only [List.filter_cons, c, c2, decide_true, decide_false, if_true, Bool.false_eq_true, if_false, List.length_cons]; omega
theorem nx (l : List Hrtimer) : ∀ b, ∃ m, nextHardEventAux (some b) l = some m ∧ m ≤ b ∧ (∀ t ∈ l, m ≤ t.expires) ∧ (m = b ∨ ∃ t ∈ l, t.expires = m) := by
  induction l with
  | nil => intro b; exact ⟨b, rfl, Nat.le_refl _, by simp, Or.inl rfl⟩
  | cons a t ih =>
    intro b
    obtain ⟨m, h1, h2, h3, h4⟩ := ih (min b a.expires)
    refine ⟨m, h1, by omega, ?_, ?_⟩
    · intro x hx; rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · exact h3 x hx
    · rcases h4 with h4 | ⟨x, hx, e⟩
      · by_cases c : b ≤ a.expires
        · left; omega
        · right; exact ⟨a, by simp, by omega⟩
      · right; exact ⟨x, List.mem_cons_of_mem _ hx, e⟩
theorem nh (l : List Hrtimer) (h : l ≠ []) : ∃ m, nextHardEvent l = some m ∧ (∀ t ∈ l, m ≤ t.expires) ∧ ∃ t ∈ l, t.expires = m := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t =>
    obtain ⟨m, h1, h2, h3, h4⟩ := nx t a.expires
    refine ⟨m, h1, ?_, ?_⟩
    · intro x hx; rcases List.mem_cons.1 hx with rfl | hx
      · exact h2
      · exact h3 x hx
    · rcases h4 with h4 | ⟨x, hx, e⟩
      · exact ⟨a, by simp, h4.symm⟩
      · exact ⟨x, List.mem_cons_of_mem _ hx, e⟩
theorem na (l : List Nat) (x : Nat) (h : NoDupNat l) (h2 : x ∉ l) : NoDupNat (l ++ [x]) := by
  rw [np] at *; rw [List.nodup_append]; refine ⟨h, by simp, ?_⟩
  intro a ha b hb e; simp at hb; subst hb; subst e; exact h2 ha
theorem step_ok (s : HrtimerState) (op : HrtimerOp) (h : ValidHrtimer s) : ValidHrtimer (stepHrtimer s op) := by
  have h0 := h
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases op with
  | startRange i a b =>
    simp only [stepHrtimer]; split
    · exact h0
    · rename_i c
      refine ⟨?_, ?_, ?_, h4⟩
      · dsimp only; rw [List.map_append]; exact na _ _ h1 (by simpa using c)
      · intro t ht; rcases List.mem_append.1 ht with ht | ht
        · exact h2 t ht
        · simp at ht; subst ht; dsimp only; omega
      · dsimp only; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  | cancel i =>
    simp only [stepHrtimer]; split
    · rename_i c
      refine ⟨rn _ _ h1, fun t ht => h2 t (rmem _ _ _ ht), ?_, h4⟩
      have := rl _ _ c; dsimp only; omega
    · exact h0
  | advanceAndRun d =>
    simp only [stepHrtimer]
    refine ⟨fn _ _ h1, fun t ht => h2 t (List.mem_filter.1 ht).1, ?_, ?_⟩
    · have := fl (s.now + d) s.timers; dsimp only; omega
    · dsimp only; exact Nat.add_le_add h4 (List.length_filter_le _ _)
--nohint na
--nohint fl
--nohint fn
--nohint rl
--nohint rn
--nohint rmem
--nohint rsub
--nohint np
--nohint ns
--nohint nx
--nohint nh


theorem run_ok (ops : List HrtimerOp) : ∀ s, ValidHrtimer s → ValidHrtimer (runHrtimer s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidHrtimer (initHrtimer ) := by
  first | (simp [ValidHrtimer, initHrtimer, NoDupNat, removeTimer, nextHardEventAux, nextHardEvent, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf]; done) | grind [ValidHrtimer, initHrtimer, NoDupNat, removeTimer, nextHardEventAux, nextHardEvent, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf] | (simp [ValidHrtimer, initHrtimer, NoDupNat, removeTimer, nextHardEventAux, nextHardEvent, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf]; omega)
theorem reach_ok  (ops : List HrtimerOp) : ValidHrtimer (runHrtimer (initHrtimer ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runHrtimer (initHrtimer ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidHrtimer, initHrtimer, NoDupNat, removeTimer, nextHardEventAux, nextHardEvent, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf]; done) | grind [ValidHrtimer, initHrtimer, NoDupNat, removeTimer, nextHardEventAux, nextHardEvent, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf] | (simp [ValidHrtimer, initHrtimer, NoDupNat, removeTimer, nextHardEventAux, nextHardEvent, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf]; omega))
  · rename_i l b h
    obtain ⟨m, h1, h2, h3⟩ := nh l (by intro e; subst e; simp [nextHardEvent, nextHardEventAux] at h)
    rw [h1] at h; simp at h; subst h; exact h3
  · rename_i l b h t ht
    obtain ⟨m, h1, h2, h3⟩ := nh l (by intro e; subst e; simp at ht)
    rw [h1] at h; simp at h; subst h; exact h2 t ht
  · rename_i l h
    obtain ⟨m, h1, _⟩ := nh l h
    rw [h1]; rfl
  · rfl
  · (simp_all [NoDupNat, removeTimer, nextHardEventAux, nextHardEvent, initHrtimer, stepHrtimer, runHrtimer, ValidHrtimer, hrtimerWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeTimer, nextHardEventAux, nextHardEvent, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeTimer, nextHardEventAux, nextHardEvent, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeTimer, nextHardEventAux, nextHardEvent, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeTimer, nextHardEventAux, nextHardEvent, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeTimer, nextHardEventAux, nextHardEvent, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeTimer, nextHardEventAux, nextHardEvent, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeTimer, nextHardEventAux, nextHardEvent, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeTimer, nextHardEventAux, nextHardEvent, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeTimer, nextHardEventAux, nextHardEvent, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeTimer, nextHardEventAux, nextHardEvent, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
