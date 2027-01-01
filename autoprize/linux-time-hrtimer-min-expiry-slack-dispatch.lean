/-
  AutoPrize (autoprize.org), problem linux-time-hrtimer-min-expiry-slack-dispatch
  Accepted 2026-12-31, proof id 59722, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem insertSorted_ins_len (t : Hrtimer) (l : List Hrtimer) : (insertSorted t l).length = l.length + 1 := by
  induction l <;> first | grind [insertSorted] | grind (splits := 20) [insertSorted, Option.isSome]
theorem insertSorted_ins (t : Hrtimer) (l : List Hrtimer) (x : Hrtimer) : x ∈ insertSorted t l ↔ x = t ∨ x ∈ l := by
  induction l <;> first | grind [insertSorted] | grind (splits := 20) [insertSorted, Option.isSome]
theorem hasTimerId_ex_id (k : Nat) (l : List Hrtimer) : hasTimerId k l = true ↔ ∃ e ∈ l, e.id = k := by
  induction l <;> first | grind [hasTimerId] | grind (splits := 20) [hasTimerId, Option.isSome]
theorem hasTimerId_gx (tid : Nat) (l : List Hrtimer) : hasTimerId tid l = true ↔ ∃ x ∈ l, ((x.id == tid)) := by
  induction l <;> first | grind [hasTimerId] | grind (splits := 20) [hasTimerId, Option.isSome]
theorem SortedHard_so (a : Hrtimer) (l : List Hrtimer) : SortedHard (a :: l) ↔ (∀ x ∈ l, a.hardExp ≤ x.hardExp) ∧ SortedHard l := by
  induction l generalizing a <;> first | grind [SortedHard] | grind (splits := 20) [SortedHard, Option.isSome]
theorem SortedHard_st (a : Hrtimer) (l : List Hrtimer) (h : SortedHard (a :: l)) : SortedHard l := by
  induction l <;> first | grind [SortedHard] | grind (splits := 20) [SortedHard, Option.isSome]
theorem SortedHard_sa (b : Hrtimer) (l : List Hrtimer) (h : SortedHard l) (h2 : ∀ x ∈ l, x.hardExp ≤ b.hardExp) : SortedHard (l ++ [b]) := by
  induction l <;> first | grind [SortedHard, SortedHard_so] | grind (splits := 20) [SortedHard, SortedHard_so, Option.isSome]
theorem insertSorted_mem (r x : Hrtimer) (l : List Hrtimer) (h : x ∈ insertSorted r l) : x = r ∨ x ∈ l := by
  induction l <;> first | grind [insertSorted] | grind (splits := 20) [insertSorted, Option.isSome]
theorem insertSorted_SortedHard_si (r : Hrtimer) (l : List Hrtimer) (h : SortedHard l) : SortedHard (insertSorted r l) := by
  induction l <;> first | grind [insertSorted, SortedHard, SortedHard_so, insertSorted_mem] | grind (splits := 20) [insertSorted, SortedHard, SortedHard_so, insertSorted_mem, Option.isSome]
theorem hasTimerId_app_or (tid : Nat) (l m : List Hrtimer) : hasTimerId tid (l ++ m) = (hasTimerId tid l || hasTimerId tid m) := by
  induction l <;> first | grind [hasTimerId] | grind (splits := 20) [hasTimerId, Option.isSome]
theorem removeTimer_pm (k : Nat) (l : List Hrtimer) (x : Hrtimer) (h : x ∈ (removeTimer k l).1) : x ∈ l := by
  induction l <;> first | grind [removeTimer] | grind (splits := 20) [removeTimer, Option.isSome]
theorem removeTimer_pl (k : Nat) (l : List Hrtimer) (h : (removeTimer k l).2 = true) : (removeTimer k l).1.length + 1 = l.length := by
  induction l <;> first | grind [removeTimer] | grind (splits := 20) [removeTimer, Option.isSome]
theorem removeTimer_pf (k : Nat) (l : List Hrtimer) (h : (removeTimer k l).2 = false) : (removeTimer k l).1 = l := by
  induction l <;> first | grind [removeTimer] | grind (splits := 20) [removeTimer, Option.isSome]
theorem SortedHard_removeTimer_pp (k : Nat) (l : List Hrtimer) (h : SortedHard l) : SortedHard (removeTimer k l).1 := by
  induction l <;> first | grind [removeTimer, SortedHard, removeTimer_pm, SortedHard_so] | grind (splits := 20) [removeTimer, SortedHard, removeTimer_pm, SortedHard_so, Option.isSome]
theorem sc (a : Hrtimer) (l : List Hrtimer) : SortedHard (a :: l) ↔ (∀ x ∈ l, a.hardExp ≤ x.hardExp) ∧ SortedHard l := by
  induction l generalizing a with
  | nil => simp [SortedHard]
  | cons b r ih =>
    constructor
    · intro h; refine ⟨?_, h.2⟩; intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h.1
      · exact Nat.le_trans h.1 (((ih b).1 h.2).1 x hx)
    · intro h; exact ⟨h.1 b (by simp), h.2⟩
theorem sp (l : List Hrtimer) : SortedHard l ↔ l.Pairwise (fun a b => a.hardExp ≤ b.hardExp) := by
  induction l with
  | nil => simp [SortedHard]
  | cons a t ih => rw [sc, List.pairwise_cons, ih]
theorem ssub (a b : List Hrtimer) (h : a.Sublist b) (h2 : SortedHard b) : SortedHard a := by
  rw [sp] at *; exact h2.sublist h
theorem ipm (t : Hrtimer) (l : List Hrtimer) : (insertSorted t l).Perm (t :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a r ih => simp only [insertSorted]; split
                   · exact List.Perm.refl _
                   · exact (ih.cons a).trans (List.Perm.swap _ _ _)
theorem il (t : Hrtimer) (l : List Hrtimer) : (insertSorted t l).length = l.length + 1 := (ipm t l).length_eq
theorem iso (t : Hrtimer) (l : List Hrtimer) (h : SortedHard l) : SortedHard (insertSorted t l) := by
  induction l with
  | nil => trivial
  | cons a r ih =>
    simp only [insertSorted]; split
    · rename_i c; simp at c; exact ⟨by omega, h⟩
    · rename_i c; simp at c
      rw [sc] at h ⊢; refine ⟨?_, ih h.2⟩
      intro x hx; rcases List.mem_cons.1 ((ipm _ _).mem_iff.1 hx) with rfl | hx
      · omega
      · exact h.1 x hx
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
theorem rf (x : Nat) (l : List Hrtimer) (h : ¬(removeTimer x l).2 = true) : (removeTimer x l).1 = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [removeTimer] at h ⊢; split at h
                   · exact absurd rfl h
                   · rename_i c; simp only [c, Bool.false_eq_true, if_false]; rw [ih h]
theorem rs (x : Nat) (l : List Hrtimer) (h : SortedHard l) : SortedHard (removeTimer x l).1 := ssub _ _ (rsub x l) h
theorem hm (x : Nat) (l : List Hrtimer) : hasTimerId x l = false ↔ ∀ t ∈ l, t.id ≠ x := by
  induction l <;> simp_all [hasTimerId]
theorem np (l : List Hrtimer) : NoDupTimerIds l ↔ l.Pairwise (fun a b => a.id ≠ b.id) := by
  induction l with
  | nil => simp [NoDupTimerIds]
  | cons a t ih => simp only [NoDupTimerIds, List.pairwise_cons, ih, hm]; exact ⟨fun h => ⟨fun x hx e => h.1 x hx e.symm, h.2⟩, fun h => ⟨fun x hx e => h.1 x hx e.symm, h.2⟩⟩
theorem nsub (a b : List Hrtimer) (h : a.Sublist b) (h2 : NoDupTimerIds b) : NoDupTimerIds a := by
  rw [np] at *; exact h2.sublist h
theorem rn (x : Nat) (l : List Hrtimer) (h : NoDupTimerIds l) : NoDupTimerIds (removeTimer x l).1 := nsub _ _ (rsub x l) h
theorem rmem (x : Nat) (t : Hrtimer) (l : List Hrtimer) (h : t ∈ (removeTimer x l).1) : t ∈ l := (rsub x l).subset h
theorem ind (t : Hrtimer) (l : List Hrtimer) (h : NoDupTimerIds l) (h2 : ¬hasTimerId t.id l = true) : NoDupTimerIds (insertSorted t l) := by
  rw [np]; refine ((ipm t l).pairwise_iff (fun h e => h e.symm)).2 ?_
  exact (np _).1 ⟨by simpa using h2, h⟩
theorem imem (t x : Hrtimer) (l : List Hrtimer) : x ∈ insertSorted t l ↔ x = t ∨ x ∈ l := (ipm t l).mem_iff.trans List.mem_cons
theorem fs (p : Hrtimer → Bool) (l : List Hrtimer) (h : SortedHard l) : SortedHard (l.filter p) := ssub _ _ List.filter_sublist h
theorem fn (p : Hrtimer → Bool) (l : List Hrtimer) (h : NoDupTimerIds l) : NoDupTimerIds (l.filter p) := nsub _ _ List.filter_sublist h
theorem fl (n : Nat) (l : List Hrtimer) : (l.filter (fun t => decide (t.softExp ≤ n))).length + (l.filter (fun t => decide (n < t.softExp))).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => by_cases c : a.softExp ≤ n <;> simp [List.filter_cons, c, Nat.not_lt.2, Nat.not_le.1] <;> first | omega | (have := Nat.not_le.1 c; simp [this]; omega)
theorem step_ok (s : HrtimerState) (op : HrtimerOp) (h : ValidHrtimer s) : ValidHrtimer (stepHrtimer s op) := by
  have h0 := h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases op with
  | advanceClock d => exact h0
  | startRange i a b =>
    simp only [stepHrtimer]; split
    · exact h0
    · rename_i c
      refine ⟨iso _ _ h1, ind _ _ h2 c, ?_, rfl, ?_⟩
      · intro t ht; rcases (imem _ _ _).1 ht with rfl | ht
        · dsimp only; omega
        · exact h3 t ht
      · dsimp only; rw [il]; omega
  | cancel i =>
    simp only [stepHrtimer]; split
    · rename_i c
      refine ⟨rs _ _ h1, rn _ _ h2, fun t ht => h3 t (rmem _ _ _ ht), rfl, ?_⟩
      have := rl _ _ c; dsimp only; omega
    · exact h0
  | runQueues =>
    simp only [stepHrtimer]; split
    · exact h0
    · refine ⟨fs _ _ h1, fn _ _ h2, fun t ht => h3 t (List.mem_filter.1 ht).1, rfl, ?_⟩
      have := fl s.now s.queue; dsimp only; omega
--nohint fl
--nohint fs
--nohint fn
--nohint sc
--nohint sp
--nohint ssub
--nohint ipm
--nohint rsub
--nohint hm
--nohint np
--nohint nsub


theorem run_ok (ops : List HrtimerOp) : ∀ s, ValidHrtimer s → ValidHrtimer (runHrtimer s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidHrtimer (initHrtimer ) := by
  first | (simp [ValidHrtimer, initHrtimer, hasTimerId, NoDupTimerIds, SortedHard, insertSorted, removeTimer, headHardExp, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedHard_removeTimer_pp, il, iso, rl, rf, rs, rn, rmem, ind, imem]; done) | grind [ValidHrtimer, initHrtimer, hasTimerId, NoDupTimerIds, SortedHard, insertSorted, removeTimer, headHardExp, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedHard_removeTimer_pp, il, iso, rl, rf, rs, rn, rmem, ind, imem] | (simp [ValidHrtimer, initHrtimer, hasTimerId, NoDupTimerIds, SortedHard, insertSorted, removeTimer, headHardExp, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedHard_removeTimer_pp, il, iso, rl, rf, rs, rn, rmem, ind, imem]; omega)
theorem reach_ok  (ops : List HrtimerOp) : ValidHrtimer (runHrtimer (initHrtimer ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runHrtimer (initHrtimer ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidHrtimer, initHrtimer, hasTimerId, NoDupTimerIds, SortedHard, insertSorted, removeTimer, headHardExp, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedHard_removeTimer_pp, il, iso, rl, rf, rs, rn, rmem, ind, imem]; done) | grind [ValidHrtimer, initHrtimer, hasTimerId, NoDupTimerIds, SortedHard, insertSorted, removeTimer, headHardExp, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedHard_removeTimer_pp, il, iso, rl, rf, rs, rn, rmem, ind, imem] | (simp [ValidHrtimer, initHrtimer, hasTimerId, NoDupTimerIds, SortedHard, insertSorted, removeTimer, headHardExp, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedHard_removeTimer_pp, il, iso, rl, rf, rs, rn, rmem, ind, imem]; omega))
  · rename_i ops e s h
    have hv : ValidHrtimer s := reach_ok ops
    have h5 := hv.2.2.2.1.symm.trans h
    cases hq : s.queue with
    | nil => rw [hq] at h5; simp [headHardExp] at h5
    | cons t r => rw [hq] at h5; simp [headHardExp] at h5; exact ⟨t, by simp, h5⟩
  · rename_i ops e s h t ht
    have hv : ValidHrtimer s := reach_ok ops
    have h5 := hv.2.2.2.1.symm.trans h
    have h1 := hv.1
    cases hq : s.queue with
    | nil => rw [hq] at h5; simp [headHardExp] at h5
    | cons a r =>
      rw [hq] at h5 h1 ht; simp [headHardExp] at h5
      rcases List.mem_cons.1 ht with rfl | ht
      · omega
      · have := ((sc _ _).1 h1).1 t ht; omega
  · (simp_all [hasTimerId, NoDupTimerIds, SortedHard, insertSorted, removeTimer, headHardExp, initHrtimer, stepHrtimer, runHrtimer, ValidHrtimer, hrtimerWitnessTrace, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedHard_removeTimer_pp, il, iso, rl, rf, rs, rn, rmem, ind, imem]; done)
  · (rename_i s x h; (cases hq0 : s.expiresNext) <;> simp_all [ValidHrtimer, stepHrtimer, Option.isSome, hasTimerId, NoDupTimerIds, SortedHard, insertSorted, removeTimer, headHardExp, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedHard_removeTimer_pp, il, iso, rl, rf, rs, rn, rmem, ind, imem] <;> grind [hasTimerId, NoDupTimerIds, SortedHard, insertSorted, removeTimer, headHardExp, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedHard_removeTimer_pp, il, iso, rl, rf, rs, rn, rmem, ind, imem])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasTimerId, NoDupTimerIds, SortedHard, insertSorted, removeTimer, headHardExp, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedHard_removeTimer_pp, il, iso, rl, rf, rs, rn, rmem, ind, imem])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | rfl | grind [hasTimerId, NoDupTimerIds, SortedHard, insertSorted, removeTimer, headHardExp, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedHard_removeTimer_pp, il, iso, rl, rf, rs, rn, rmem, ind, imem]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasTimerId, NoDupTimerIds, SortedHard, insertSorted, removeTimer, headHardExp, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedHard_removeTimer_pp, il, iso, rl, rf, rs, rn, rmem, ind, imem])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | rfl | grind [hasTimerId, NoDupTimerIds, SortedHard, insertSorted, removeTimer, headHardExp, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedHard_removeTimer_pp, il, iso, rl, rf, rs, rn, rmem, ind, imem]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasTimerId, NoDupTimerIds, SortedHard, insertSorted, removeTimer, headHardExp, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedHard_removeTimer_pp, il, iso, rl, rf, rs, rn, rmem, ind, imem])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | rfl | grind [hasTimerId, NoDupTimerIds, SortedHard, insertSorted, removeTimer, headHardExp, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedHard_removeTimer_pp, il, iso, rl, rf, rs, rn, rmem, ind, imem]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasTimerId, NoDupTimerIds, SortedHard, insertSorted, removeTimer, headHardExp, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedHard_removeTimer_pp, il, iso, rl, rf, rs, rn, rmem, ind, imem])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | rfl | grind [hasTimerId, NoDupTimerIds, SortedHard, insertSorted, removeTimer, headHardExp, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedHard_removeTimer_pp, il, iso, rl, rf, rs, rn, rmem, ind, imem]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasTimerId, NoDupTimerIds, SortedHard, insertSorted, removeTimer, headHardExp, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedHard_removeTimer_pp, il, iso, rl, rf, rs, rn, rmem, ind, imem])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | rfl | grind [hasTimerId, NoDupTimerIds, SortedHard, insertSorted, removeTimer, headHardExp, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedHard_removeTimer_pp, il, iso, rl, rf, rs, rn, rmem, ind, imem]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
