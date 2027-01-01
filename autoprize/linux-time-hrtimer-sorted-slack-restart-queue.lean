/-
  AutoPrize (autoprize.org), problem linux-time-hrtimer-sorted-slack-restart-queue
  Accepted 2026-12-31, proof id 60010, first solver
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
theorem SortedBySoftExp_so (a : Hrtimer) (l : List Hrtimer) : SortedBySoftExp (a :: l) ↔ (∀ x ∈ l, a.softExp ≤ x.softExp) ∧ SortedBySoftExp l := by
  induction l generalizing a <;> first | grind [SortedBySoftExp] | grind (splits := 20) [SortedBySoftExp, Option.isSome]
theorem SortedBySoftExp_st (a : Hrtimer) (l : List Hrtimer) (h : SortedBySoftExp (a :: l)) : SortedBySoftExp l := by
  induction l <;> first | grind [SortedBySoftExp] | grind (splits := 20) [SortedBySoftExp, Option.isSome]
theorem SortedBySoftExp_sa (b : Hrtimer) (l : List Hrtimer) (h : SortedBySoftExp l) (h2 : ∀ x ∈ l, x.softExp ≤ b.softExp) : SortedBySoftExp (l ++ [b]) := by
  induction l <;> first | grind [SortedBySoftExp, SortedBySoftExp_so] | grind (splits := 20) [SortedBySoftExp, SortedBySoftExp_so, Option.isSome]
theorem insertSorted_mem (r x : Hrtimer) (l : List Hrtimer) (h : x ∈ insertSorted r l) : x = r ∨ x ∈ l := by
  induction l <;> first | grind [insertSorted] | grind (splits := 20) [insertSorted, Option.isSome]
theorem insertSorted_SortedBySoftExp_si (r : Hrtimer) (l : List Hrtimer) (h : SortedBySoftExp l) : SortedBySoftExp (insertSorted r l) := by
  induction l <;> first | grind [insertSorted, SortedBySoftExp, SortedBySoftExp_so, insertSorted_mem] | grind (splits := 20) [insertSorted, SortedBySoftExp, SortedBySoftExp_so, insertSorted_mem, Option.isSome]
theorem hasTimerId_app_or (tid : Nat) (l m : List Hrtimer) : hasTimerId tid (l ++ m) = (hasTimerId tid l || hasTimerId tid m) := by
  induction l <;> first | grind [hasTimerId] | grind (splits := 20) [hasTimerId, Option.isSome]
theorem removeTimer_pm (k : Nat) (l : List Hrtimer) (x : Hrtimer) (h : x ∈ (removeTimer k l).1) : x ∈ l := by
  induction l <;> first | grind [removeTimer] | grind (splits := 20) [removeTimer, Option.isSome]
theorem removeTimer_pl (k : Nat) (l : List Hrtimer) (h : (removeTimer k l).2 = true) : (removeTimer k l).1.length + 1 = l.length := by
  induction l <;> first | grind [removeTimer] | grind (splits := 20) [removeTimer, Option.isSome]
theorem removeTimer_pf (k : Nat) (l : List Hrtimer) (h : (removeTimer k l).2 = false) : (removeTimer k l).1 = l := by
  induction l <;> first | grind [removeTimer] | grind (splits := 20) [removeTimer, Option.isSome]
theorem SortedBySoftExp_removeTimer_pp (k : Nat) (l : List Hrtimer) (h : SortedBySoftExp l) : SortedBySoftExp (removeTimer k l).1 := by
  induction l <;> first | grind [removeTimer, SortedBySoftExp, removeTimer_pm, SortedBySoftExp_so] | grind (splits := 20) [removeTimer, SortedBySoftExp, removeTimer_pm, SortedBySoftExp_so, Option.isSome]
theorem hasTimerId_m_hh (k : Nat) (l : List Hrtimer) : hasTimerId k l = false ↔ ∀ e ∈ l, e.id ≠ k := by
  induction l with
  | nil => simp [hasTimerId]
  | cons a0 t ih => simp only [hasTimerId]; first | grind | (split <;> grind)
theorem NoDupTimerIds_n_hh (l : List Hrtimer) : (NoDupTimerIds l) ↔ (l.map (·.id)).Nodup := by
  induction l with
  | nil => simp [NoDupTimerIds]
  | cons a0 t ih => simp only [NoDupTimerIds, List.map_cons, List.nodup_cons, List.mem_map, ih, hasTimerId_m_hh]; first | done | grind
theorem NoDupTimerIds_ap_id (a : Hrtimer) (l : List Hrtimer) (h : NoDupTimerIds l) (h2 : ∀ x ∈ l, x.id ≠ a.id) : NoDupTimerIds (l ++ [a]) := by
  rw [NoDupTimerIds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem njx_hh {α β : Type} (f : α → β) (l : List α) (h : (l.map f).Nodup) (x y : α) (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with g | g <;> rcases List.mem_cons.1 hy with k | k
    · rw [g, k]
    · exact absurd (by rw [← g, e]; exact List.mem_map_of_mem k) h.1
    · exact absurd (by rw [← k, ← e]; exact List.mem_map_of_mem g) h.1
    · exact ih h.2 g k
theorem NoDupTimerIds_Hrtimer_id_uq_hh (l : List Hrtimer) (hn : NoDupTimerIds l) (x y : Hrtimer) (hx : x ∈ l) (hy : y ∈ l) (e : x.id = y.id) : x = y := by
  rw [NoDupTimerIds_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem removeTimer_xs_hh (tid0 : Nat) (l : List Hrtimer) (h : (removeTimer tid0 l).2 = true) : ∃ x a b, l = a ++ x :: b ∧ (removeTimer tid0 l).1 = a ++ b ∧ (x.id == tid0) := by
  induction l with
  | nil => simp [removeTimer] at h
  | cons a0 t ih =>
    simp only [removeTimer] at h ⊢
    first
    | (split at h
       · rename_i c; first | (cases h; exact ⟨[], t, rfl, by simp_all, by simp_all⟩) | exact ⟨a0, [], t, rfl, by simp_all, by simp_all⟩ | (simp_all; done)
       · rename_i c
         first
         | (obtain ⟨a, b, h1, h2, h3⟩ := ih h; exact ⟨a0 :: a, b, by rw [h1]; rfl, by simp_all, h3⟩)
         | (obtain ⟨y, a, b, h1, h2, h3⟩ := ih h; exact ⟨y, a0 :: a, b, by rw [h1]; rfl, by simp_all, h3⟩)
         | (split at h
            · cases h
            · rename_i e; cases h; obtain ⟨a, b, h1, h2, h3⟩ := ih _ e; exact ⟨a0 :: a, b, by rw [h1]; rfl, by rw [h2]; rfl, h3⟩)
         | (simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h; obtain ⟨⟨u, v⟩, e, e1, e2⟩ := h; subst e1; subst e2; obtain ⟨a, b, h1, h2, h3⟩ := ih _ e; exact ⟨a0 :: a, b, by rw [h1]; rfl, by rw [h2]; rfl, h3⟩))
    | grind
theorem removeTimer_xl (tid0 : Nat) (l : List Hrtimer) (h : (removeTimer tid0 l).2 = true) : (removeTimer tid0 l).1.length + 1 = l.length := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeTimer_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem removeTimer_xu (tid0 : Nat) (l : List Hrtimer) (h : (removeTimer tid0 l).2 = true) (y : Hrtimer) (hy : y ∈ (removeTimer tid0 l).1) : y ∈ l := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeTimer_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem removeTimer_id_xn_hh (tid0 : Nat) (l : List Hrtimer) (h : (removeTimer tid0 l).2 = true) (hn : (l.map (·.id)).Nodup) : ((removeTimer tid0 l).1.map (·.id)).Nodup := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeTimer_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem NoDupTimerIds_removeTimer_id_xp (tid0 : Nat) (l : List Hrtimer) (h : (removeTimer tid0 l).2 = true) (hn : NoDupTimerIds l) : NoDupTimerIds (removeTimer tid0 l).1 := by
  rw [NoDupTimerIds_n_hh] at hn ⊢; exact removeTimer_id_xn_hh (h := h) (hn := hn)
theorem SortedBySoftExp_dm_hh (a : List Hrtimer) (x : Hrtimer) (b : List Hrtimer) (h : SortedBySoftExp (a ++ x :: b)) : SortedBySoftExp (a ++ b) := by
  induction a with
  | nil => simp only [List.nil_append] at *; first | (simp only [SortedBySoftExp] at h; exact h.2) | (cases b <;> grind [SortedBySoftExp]) | grind [SortedBySoftExp]
  | cons c a ih => simp only [List.cons_append] at *; first | (simp only [SortedBySoftExp] at h ⊢; exact ⟨fun y hy => h.1 y (by simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]), ih h.2⟩) | (cases a <;> cases b <;> simp only [List.nil_append, List.cons_append, SortedBySoftExp] at * <;> grind [SortedBySoftExp]) | grind [SortedBySoftExp]
theorem SortedBySoftExp_removeTimer_xq (tid0 : Nat) (l : List Hrtimer) (h : (removeTimer tid0 l).2 = true) (hn : SortedBySoftExp l) : SortedBySoftExp (removeTimer tid0 l).1 := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeTimer_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact SortedBySoftExp_dm_hh _ _ _ hn
theorem removeTimer_xz (tid0 : Nat) (l : List Hrtimer) (h : (removeTimer tid0 l).2 = false) : (removeTimer tid0 l).1 = l := by
  induction l with
  | nil => simp [removeTimer]
  | cons a0 t ih => simp only [removeTimer] at h ⊢; split <;> simp_all
theorem insertSorted_ip_hh (t0 : Hrtimer) (l : List Hrtimer) : (insertSorted t0 l).Perm (t0 :: l) := by
  induction l with
  | nil => simp [insertSorted]
  | cons a0 t ih => simp only [insertSorted]; split <;> first | exact List.Perm.refl _ | exact (ih.cons a0).trans (List.Perm.swap _ _ _)
theorem insertSorted_im_hh (t0 : Hrtimer) (l : List Hrtimer) (x : Hrtimer) : x ∈ insertSorted t0 l ↔ x = t0 ∨ x ∈ l := by
  rw [(insertSorted_ip_hh t0 l).mem_iff, List.mem_cons]
grind_pattern insertSorted_im_hh => x ∈ insertSorted t0 l
theorem insertSorted_il_hh (t0 : Hrtimer) (l : List Hrtimer) : (insertSorted t0 l).length = l.length + 1 := by
  rw [(insertSorted_ip_hh t0 l).length_eq, List.length_cons]
grind_pattern insertSorted_il_hh => (insertSorted t0 l).length
theorem NoDupTimerIds_insertSorted_id_in (t0 : Hrtimer) (l : List Hrtimer) (hn : NoDupTimerIds l) (h : ∀ y ∈ l, y.id ≠ t0.id) : NoDupTimerIds (insertSorted t0 l) := by
  rw [NoDupTimerIds_n_hh] at hn ⊢; refine ((insertSorted_ip_hh t0 l).map (·.id)).nodup_iff.2 ?_; rw [List.map_cons, List.nodup_cons]; exact ⟨by simpa using h, hn⟩
--auto

set_option maxHeartbeats 0 in
theorem step_ok (s : HrtimerState) (op : HrtimerOp) (h : ValidHrtimer s) : ValidHrtimer (stepHrtimer s op) := by
  simp only [ValidHrtimer] at h
  cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidHrtimer]); (repeat' apply And.intro)))
  · grind [hasTimerId, NoDupTimerIds, insertSorted, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, insertSorted_mem, hasTimerId_app_or, NoDupTimerIds_ap_id, NoDupTimerIds_insertSorted_id_in]
  · grind [hasTimerId, SortedBySoftExp, insertSorted, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedBySoftExp_so, SortedBySoftExp_st, SortedBySoftExp_sa, insertSorted_mem, insertSorted_SortedBySoftExp_si, hasTimerId_app_or]
  · grind [hasTimerId, insertSorted, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, insertSorted_mem, hasTimerId_app_or]
  · grind [hasTimerId, insertSorted, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, insertSorted_mem, hasTimerId_app_or]
  · omega
  · grind [NoDupTimerIds, removeTimer, removeTimer_pm, removeTimer_pl, removeTimer_pf, NoDupTimerIds_ap_id, removeTimer_xl, removeTimer_xu, NoDupTimerIds_removeTimer_id_xp, removeTimer_xz]
  · grind [SortedBySoftExp, removeTimer, SortedBySoftExp_so, SortedBySoftExp_st, SortedBySoftExp_sa, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedBySoftExp_removeTimer_pp, removeTimer_xl, removeTimer_xu, SortedBySoftExp_removeTimer_xq, removeTimer_xz]
  · grind [removeTimer, removeTimer_pm, removeTimer_pl, removeTimer_pf, removeTimer_xl, removeTimer_xu, removeTimer_xz]
  · grind [removeTimer, removeTimer_pm, removeTimer_pl, removeTimer_pf, removeTimer_xl, removeTimer_xu, removeTimer_xz]
  · omega
  · have q := h.1; simp only [‹s.queue = _›, NoDupTimerIds] at q; exact NoDupTimerIds_insertSorted_id_in _ _ q.2 ((hasTimerId_m_hh _ _).1 q.1)
  · grind [SortedBySoftExp, insertSorted, insertSorted_ins_len, insertSorted_ins, SortedBySoftExp_so, SortedBySoftExp_st, SortedBySoftExp_sa, insertSorted_mem, insertSorted_SortedBySoftExp_si]
  · grind [insertSorted, insertSorted_ins_len, insertSorted_ins, insertSorted_mem]
  · grind [insertSorted, insertSorted_ins_len, insertSorted_ins, insertSorted_mem]
  · omega
  · grind [NoDupTimerIds, NoDupTimerIds_ap_id]
  · grind [SortedBySoftExp, SortedBySoftExp_so, SortedBySoftExp_st, SortedBySoftExp_sa]
  · grind []
  · grind []
  · omega
theorem run_ok (ops : List HrtimerOp) : ∀ s, ValidHrtimer s → ValidHrtimer (runHrtimer s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidHrtimer (initHrtimer ) := by
  first | (simp [ValidHrtimer, initHrtimer, hasTimerId, NoDupTimerIds, SortedBySoftExp, insertSorted, removeTimer, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedBySoftExp_so, SortedBySoftExp_st, SortedBySoftExp_sa, insertSorted_mem, insertSorted_SortedBySoftExp_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedBySoftExp_removeTimer_pp, NoDupTimerIds_ap_id, removeTimer_xl, removeTimer_xu, NoDupTimerIds_removeTimer_id_xp, SortedBySoftExp_removeTimer_xq, removeTimer_xz, NoDupTimerIds_insertSorted_id_in]; done) | grind [ValidHrtimer, initHrtimer, hasTimerId, NoDupTimerIds, SortedBySoftExp, insertSorted, removeTimer, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedBySoftExp_so, SortedBySoftExp_st, SortedBySoftExp_sa, insertSorted_mem, insertSorted_SortedBySoftExp_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedBySoftExp_removeTimer_pp, NoDupTimerIds_ap_id, removeTimer_xl, removeTimer_xu, NoDupTimerIds_removeTimer_id_xp, SortedBySoftExp_removeTimer_xq, removeTimer_xz, NoDupTimerIds_insertSorted_id_in] | (simp [ValidHrtimer, initHrtimer, hasTimerId, NoDupTimerIds, SortedBySoftExp, insertSorted, removeTimer, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedBySoftExp_so, SortedBySoftExp_st, SortedBySoftExp_sa, insertSorted_mem, insertSorted_SortedBySoftExp_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedBySoftExp_removeTimer_pp, NoDupTimerIds_ap_id, removeTimer_xl, removeTimer_xu, NoDupTimerIds_removeTimer_id_xp, SortedBySoftExp_removeTimer_xq, removeTimer_xz, NoDupTimerIds_insertSorted_id_in]; omega)
theorem reach_ok  (ops : List HrtimerOp) : ValidHrtimer (runHrtimer (initHrtimer ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runHrtimer (initHrtimer ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidHrtimer, initHrtimer, hasTimerId, NoDupTimerIds, SortedBySoftExp, insertSorted, removeTimer, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedBySoftExp_so, SortedBySoftExp_st, SortedBySoftExp_sa, insertSorted_mem, insertSorted_SortedBySoftExp_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedBySoftExp_removeTimer_pp, NoDupTimerIds_ap_id, removeTimer_xl, removeTimer_xu, NoDupTimerIds_removeTimer_id_xp, SortedBySoftExp_removeTimer_xq, removeTimer_xz, NoDupTimerIds_insertSorted_id_in]; done) | grind [ValidHrtimer, initHrtimer, hasTimerId, NoDupTimerIds, SortedBySoftExp, insertSorted, removeTimer, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedBySoftExp_so, SortedBySoftExp_st, SortedBySoftExp_sa, insertSorted_mem, insertSorted_SortedBySoftExp_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedBySoftExp_removeTimer_pp, NoDupTimerIds_ap_id, removeTimer_xl, removeTimer_xu, NoDupTimerIds_removeTimer_id_xp, SortedBySoftExp_removeTimer_xq, removeTimer_xz, NoDupTimerIds_insertSorted_id_in] | (simp [ValidHrtimer, initHrtimer, hasTimerId, NoDupTimerIds, SortedBySoftExp, insertSorted, removeTimer, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedBySoftExp_so, SortedBySoftExp_st, SortedBySoftExp_sa, insertSorted_mem, insertSorted_SortedBySoftExp_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedBySoftExp_removeTimer_pp, NoDupTimerIds_ap_id, removeTimer_xl, removeTimer_xu, NoDupTimerIds_removeTimer_id_xp, SortedBySoftExp_removeTimer_xq, removeTimer_xz, NoDupTimerIds_insertSorted_id_in]; omega))
  · (simp_all [hasTimerId, NoDupTimerIds, SortedBySoftExp, insertSorted, removeTimer, initHrtimer, stepHrtimer, runHrtimer, ValidHrtimer, hrtimerWitnessTrace, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedBySoftExp_so, SortedBySoftExp_st, SortedBySoftExp_sa, insertSorted_mem, insertSorted_SortedBySoftExp_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedBySoftExp_removeTimer_pp, NoDupTimerIds_ap_id, removeTimer_xl, removeTimer_xu, NoDupTimerIds_removeTimer_id_xp, SortedBySoftExp_removeTimer_xq, removeTimer_xz, NoDupTimerIds_insertSorted_id_in]; done)
  · (simp_all [hasTimerId, NoDupTimerIds, SortedBySoftExp, insertSorted, removeTimer, initHrtimer, stepHrtimer, runHrtimer, ValidHrtimer, hrtimerWitnessTrace, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedBySoftExp_so, SortedBySoftExp_st, SortedBySoftExp_sa, insertSorted_mem, insertSorted_SortedBySoftExp_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedBySoftExp_removeTimer_pp, NoDupTimerIds_ap_id, removeTimer_xl, removeTimer_xu, NoDupTimerIds_removeTimer_id_xp, SortedBySoftExp_removeTimer_xq, removeTimer_xz, NoDupTimerIds_insertSorted_id_in]; done)
  · (simp_all [hasTimerId, NoDupTimerIds, SortedBySoftExp, insertSorted, removeTimer, initHrtimer, stepHrtimer, runHrtimer, ValidHrtimer, hrtimerWitnessTrace, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedBySoftExp_so, SortedBySoftExp_st, SortedBySoftExp_sa, insertSorted_mem, insertSorted_SortedBySoftExp_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedBySoftExp_removeTimer_pp, NoDupTimerIds_ap_id, removeTimer_xl, removeTimer_xu, NoDupTimerIds_removeTimer_id_xp, SortedBySoftExp_removeTimer_xq, removeTimer_xz, NoDupTimerIds_insertSorted_id_in]; done)
  · grind [ValidHrtimer, stepHrtimer, hasTimerId, NoDupTimerIds, SortedBySoftExp, insertSorted, removeTimer, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedBySoftExp_so, SortedBySoftExp_st, SortedBySoftExp_sa, insertSorted_mem, insertSorted_SortedBySoftExp_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedBySoftExp_removeTimer_pp, NoDupTimerIds_ap_id, removeTimer_xl, removeTimer_xu, NoDupTimerIds_removeTimer_id_xp, SortedBySoftExp_removeTimer_xq, removeTimer_xz, NoDupTimerIds_insertSorted_id_in]
  · grind [ValidHrtimer, stepHrtimer, hasTimerId, NoDupTimerIds, SortedBySoftExp, insertSorted, removeTimer, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedBySoftExp_so, SortedBySoftExp_st, SortedBySoftExp_sa, insertSorted_mem, insertSorted_SortedBySoftExp_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedBySoftExp_removeTimer_pp, NoDupTimerIds_ap_id, removeTimer_xl, removeTimer_xu, NoDupTimerIds_removeTimer_id_xp, SortedBySoftExp_removeTimer_xq, removeTimer_xz, NoDupTimerIds_insertSorted_id_in]
  · grind [ValidHrtimer, stepHrtimer, hasTimerId, NoDupTimerIds, SortedBySoftExp, insertSorted, removeTimer, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedBySoftExp_so, SortedBySoftExp_st, SortedBySoftExp_sa, insertSorted_mem, insertSorted_SortedBySoftExp_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedBySoftExp_removeTimer_pp, NoDupTimerIds_ap_id, removeTimer_xl, removeTimer_xu, NoDupTimerIds_removeTimer_id_xp, SortedBySoftExp_removeTimer_xq, removeTimer_xz, NoDupTimerIds_insertSorted_id_in]
  · grind [ValidHrtimer, stepHrtimer, hasTimerId, NoDupTimerIds, SortedBySoftExp, insertSorted, removeTimer, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedBySoftExp_so, SortedBySoftExp_st, SortedBySoftExp_sa, insertSorted_mem, insertSorted_SortedBySoftExp_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedBySoftExp_removeTimer_pp, NoDupTimerIds_ap_id, removeTimer_xl, removeTimer_xu, NoDupTimerIds_removeTimer_id_xp, SortedBySoftExp_removeTimer_xq, removeTimer_xz, NoDupTimerIds_insertSorted_id_in]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasTimerId, NoDupTimerIds, SortedBySoftExp, insertSorted, removeTimer, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedBySoftExp_so, SortedBySoftExp_st, SortedBySoftExp_sa, insertSorted_mem, insertSorted_SortedBySoftExp_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedBySoftExp_removeTimer_pp, NoDupTimerIds_ap_id, removeTimer_xl, removeTimer_xu, NoDupTimerIds_removeTimer_id_xp, SortedBySoftExp_removeTimer_xq, removeTimer_xz, NoDupTimerIds_insertSorted_id_in])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | rfl | grind [hasTimerId, NoDupTimerIds, SortedBySoftExp, insertSorted, removeTimer, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedBySoftExp_so, SortedBySoftExp_st, SortedBySoftExp_sa, insertSorted_mem, insertSorted_SortedBySoftExp_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedBySoftExp_removeTimer_pp, NoDupTimerIds_ap_id, removeTimer_xl, removeTimer_xu, NoDupTimerIds_removeTimer_id_xp, SortedBySoftExp_removeTimer_xq, removeTimer_xz, NoDupTimerIds_insertSorted_id_in]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasTimerId, NoDupTimerIds, SortedBySoftExp, insertSorted, removeTimer, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedBySoftExp_so, SortedBySoftExp_st, SortedBySoftExp_sa, insertSorted_mem, insertSorted_SortedBySoftExp_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedBySoftExp_removeTimer_pp, NoDupTimerIds_ap_id, removeTimer_xl, removeTimer_xu, NoDupTimerIds_removeTimer_id_xp, SortedBySoftExp_removeTimer_xq, removeTimer_xz, NoDupTimerIds_insertSorted_id_in])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | rfl | grind [hasTimerId, NoDupTimerIds, SortedBySoftExp, insertSorted, removeTimer, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedBySoftExp_so, SortedBySoftExp_st, SortedBySoftExp_sa, insertSorted_mem, insertSorted_SortedBySoftExp_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedBySoftExp_removeTimer_pp, NoDupTimerIds_ap_id, removeTimer_xl, removeTimer_xu, NoDupTimerIds_removeTimer_id_xp, SortedBySoftExp_removeTimer_xq, removeTimer_xz, NoDupTimerIds_insertSorted_id_in]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasTimerId, NoDupTimerIds, SortedBySoftExp, insertSorted, removeTimer, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedBySoftExp_so, SortedBySoftExp_st, SortedBySoftExp_sa, insertSorted_mem, insertSorted_SortedBySoftExp_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedBySoftExp_removeTimer_pp, NoDupTimerIds_ap_id, removeTimer_xl, removeTimer_xu, NoDupTimerIds_removeTimer_id_xp, SortedBySoftExp_removeTimer_xq, removeTimer_xz, NoDupTimerIds_insertSorted_id_in])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | rfl | grind [hasTimerId, NoDupTimerIds, SortedBySoftExp, insertSorted, removeTimer, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedBySoftExp_so, SortedBySoftExp_st, SortedBySoftExp_sa, insertSorted_mem, insertSorted_SortedBySoftExp_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedBySoftExp_removeTimer_pp, NoDupTimerIds_ap_id, removeTimer_xl, removeTimer_xu, NoDupTimerIds_removeTimer_id_xp, SortedBySoftExp_removeTimer_xq, removeTimer_xz, NoDupTimerIds_insertSorted_id_in]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasTimerId, NoDupTimerIds, SortedBySoftExp, insertSorted, removeTimer, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedBySoftExp_so, SortedBySoftExp_st, SortedBySoftExp_sa, insertSorted_mem, insertSorted_SortedBySoftExp_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedBySoftExp_removeTimer_pp, NoDupTimerIds_ap_id, removeTimer_xl, removeTimer_xu, NoDupTimerIds_removeTimer_id_xp, SortedBySoftExp_removeTimer_xq, removeTimer_xz, NoDupTimerIds_insertSorted_id_in])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | rfl | grind [hasTimerId, NoDupTimerIds, SortedBySoftExp, insertSorted, removeTimer, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedBySoftExp_so, SortedBySoftExp_st, SortedBySoftExp_sa, insertSorted_mem, insertSorted_SortedBySoftExp_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedBySoftExp_removeTimer_pp, NoDupTimerIds_ap_id, removeTimer_xl, removeTimer_xu, NoDupTimerIds_removeTimer_id_xp, SortedBySoftExp_removeTimer_xq, removeTimer_xz, NoDupTimerIds_insertSorted_id_in]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasTimerId, NoDupTimerIds, SortedBySoftExp, insertSorted, removeTimer, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedBySoftExp_so, SortedBySoftExp_st, SortedBySoftExp_sa, insertSorted_mem, insertSorted_SortedBySoftExp_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedBySoftExp_removeTimer_pp, NoDupTimerIds_ap_id, removeTimer_xl, removeTimer_xu, NoDupTimerIds_removeTimer_id_xp, SortedBySoftExp_removeTimer_xq, removeTimer_xz, NoDupTimerIds_insertSorted_id_in])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | rfl | grind [hasTimerId, NoDupTimerIds, SortedBySoftExp, insertSorted, removeTimer, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedBySoftExp_so, SortedBySoftExp_st, SortedBySoftExp_sa, insertSorted_mem, insertSorted_SortedBySoftExp_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedBySoftExp_removeTimer_pp, NoDupTimerIds_ap_id, removeTimer_xl, removeTimer_xu, NoDupTimerIds_removeTimer_id_xp, SortedBySoftExp_removeTimer_xq, removeTimer_xz, NoDupTimerIds_insertSorted_id_in]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasTimerId, NoDupTimerIds, SortedBySoftExp, insertSorted, removeTimer, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedBySoftExp_so, SortedBySoftExp_st, SortedBySoftExp_sa, insertSorted_mem, insertSorted_SortedBySoftExp_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedBySoftExp_removeTimer_pp, NoDupTimerIds_ap_id, removeTimer_xl, removeTimer_xu, NoDupTimerIds_removeTimer_id_xp, SortedBySoftExp_removeTimer_xq, removeTimer_xz, NoDupTimerIds_insertSorted_id_in])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | rfl | grind [hasTimerId, NoDupTimerIds, SortedBySoftExp, insertSorted, removeTimer, insertSorted_ins_len, insertSorted_ins, hasTimerId_ex_id, hasTimerId_gx, SortedBySoftExp_so, SortedBySoftExp_st, SortedBySoftExp_sa, insertSorted_mem, insertSorted_SortedBySoftExp_si, hasTimerId_app_or, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedBySoftExp_removeTimer_pp, NoDupTimerIds_ap_id, removeTimer_xl, removeTimer_xu, NoDupTimerIds_removeTimer_id_xp, SortedBySoftExp_removeTimer_xq, removeTimer_xz, NoDupTimerIds_insertSorted_id_in]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
