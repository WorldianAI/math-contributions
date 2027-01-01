/-
  AutoPrize (autoprize.org), problem linux-time-hrtimer-expiry-slack-restart-conserve
  Accepted 2026-12-31, proof id 60016, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem insertSorted_ins_len (t : HrTimer) (l : List HrTimer) : (insertSorted t l).length = l.length + 1 := by
  induction l <;> first | grind [insertSorted] | grind (splits := 20) [insertSorted, Option.isSome]
theorem insertSorted_ins (t : HrTimer) (l : List HrTimer) (x : HrTimer) : x ∈ insertSorted t l ↔ x = t ∨ x ∈ l := by
  induction l <;> first | grind [insertSorted] | grind (splits := 20) [insertSorted, Option.isSome]
theorem hasHrId_ex_id (k : Nat) (l : List HrTimer) : hasHrId k l = true ↔ ∃ e ∈ l, e.id = k := by
  induction l <;> first | grind [hasHrId] | grind (splits := 20) [hasHrId, Option.isSome]
theorem hasHrId_gx (tid : Nat) (l : List HrTimer) : hasHrId tid l = true ↔ ∃ x ∈ l, ((x.id == tid)) := by
  induction l <;> first | grind [hasHrId] | grind (splits := 20) [hasHrId, Option.isSome]
theorem SortedHard_so (a : HrTimer) (l : List HrTimer) : SortedHard (a :: l) ↔ (∀ x ∈ l, a.hardExp ≤ x.hardExp) ∧ SortedHard l := by
  induction l generalizing a <;> first | grind [SortedHard] | grind (splits := 20) [SortedHard, Option.isSome]
theorem SortedHard_st (a : HrTimer) (l : List HrTimer) (h : SortedHard (a :: l)) : SortedHard l := by
  induction l <;> first | grind [SortedHard] | grind (splits := 20) [SortedHard, Option.isSome]
theorem SortedHard_sa (b : HrTimer) (l : List HrTimer) (h : SortedHard l) (h2 : ∀ x ∈ l, x.hardExp ≤ b.hardExp) : SortedHard (l ++ [b]) := by
  induction l <;> first | grind [SortedHard, SortedHard_so] | grind (splits := 20) [SortedHard, SortedHard_so, Option.isSome]
theorem insertSorted_mem (r x : HrTimer) (l : List HrTimer) (h : x ∈ insertSorted r l) : x = r ∨ x ∈ l := by
  induction l <;> first | grind [insertSorted] | grind (splits := 20) [insertSorted, Option.isSome]
theorem insertSorted_SortedHard_si (r : HrTimer) (l : List HrTimer) (h : SortedHard l) : SortedHard (insertSorted r l) := by
  induction l <;> first | grind [insertSorted, SortedHard, SortedHard_so, insertSorted_mem] | grind (splits := 20) [insertSorted, SortedHard, SortedHard_so, insertSorted_mem, Option.isSome]
theorem hasHrId_app_or (tid : Nat) (l m : List HrTimer) : hasHrId tid (l ++ m) = (hasHrId tid l || hasHrId tid m) := by
  induction l <;> first | grind [hasHrId] | grind (splits := 20) [hasHrId, Option.isSome]
theorem removeHr_pm (k : Nat) (l : List HrTimer) (x : HrTimer) (h : x ∈ (removeHr k l).1) : x ∈ l := by
  induction l <;> first | grind [removeHr] | grind (splits := 20) [removeHr, Option.isSome]
theorem removeHr_pl (k : Nat) (l : List HrTimer) (h : (removeHr k l).2 = true) : (removeHr k l).1.length + 1 = l.length := by
  induction l <;> first | grind [removeHr] | grind (splits := 20) [removeHr, Option.isSome]
theorem removeHr_pf (k : Nat) (l : List HrTimer) (h : (removeHr k l).2 = false) : (removeHr k l).1 = l := by
  induction l <;> first | grind [removeHr] | grind (splits := 20) [removeHr, Option.isSome]
theorem SortedHard_removeHr_pp (k : Nat) (l : List HrTimer) (h : SortedHard l) : SortedHard (removeHr k l).1 := by
  induction l <;> first | grind [removeHr, SortedHard, removeHr_pm, SortedHard_so] | grind (splits := 20) [removeHr, SortedHard, removeHr_pm, SortedHard_so, Option.isSome]
theorem hasHrId_m_hh (k : Nat) (l : List HrTimer) : hasHrId k l = false ↔ ∀ e ∈ l, e.id ≠ k := by
  induction l with
  | nil => simp [hasHrId]
  | cons a0 t ih => simp only [hasHrId]; first | grind | (split <;> grind)
theorem NoDupHrIds_n_hh (l : List HrTimer) : (NoDupHrIds l) ↔ (l.map (·.id)).Nodup := by
  induction l with
  | nil => simp [NoDupHrIds]
  | cons a0 t ih => simp only [NoDupHrIds, List.map_cons, List.nodup_cons, List.mem_map, ih, hasHrId_m_hh]; first | done | grind
theorem NoDupHrIds_ap_id (a : HrTimer) (l : List HrTimer) (h : NoDupHrIds l) (h2 : ∀ x ∈ l, x.id ≠ a.id) : NoDupHrIds (l ++ [a]) := by
  rw [NoDupHrIds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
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
theorem NoDupHrIds_HrTimer_id_uq_hh (l : List HrTimer) (hn : NoDupHrIds l) (x y : HrTimer) (hx : x ∈ l) (hy : y ∈ l) (e : x.id = y.id) : x = y := by
  rw [NoDupHrIds_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem removeHr_xs_hh (tid0 : Nat) (l : List HrTimer) (h : (removeHr tid0 l).2 = true) : ∃ x a b, l = a ++ x :: b ∧ (removeHr tid0 l).1 = a ++ b ∧ (x.id == tid0) := by
  induction l with
  | nil => simp [removeHr] at h
  | cons a0 t ih =>
    simp only [removeHr] at h ⊢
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
theorem removeHr_xl (tid0 : Nat) (l : List HrTimer) (h : (removeHr tid0 l).2 = true) : (removeHr tid0 l).1.length + 1 = l.length := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeHr_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem removeHr_xu (tid0 : Nat) (l : List HrTimer) (h : (removeHr tid0 l).2 = true) (y : HrTimer) (hy : y ∈ (removeHr tid0 l).1) : y ∈ l := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeHr_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem removeHr_hardExp_xn_hh (tid0 : Nat) (l : List HrTimer) (h : (removeHr tid0 l).2 = true) (hn : (l.map (·.hardExp)).Nodup) : ((removeHr tid0 l).1.map (·.hardExp)).Nodup := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeHr_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem removeHr_id_xn_hh (tid0 : Nat) (l : List HrTimer) (h : (removeHr tid0 l).2 = true) (hn : (l.map (·.id)).Nodup) : ((removeHr tid0 l).1.map (·.id)).Nodup := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeHr_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem NoDupHrIds_removeHr_id_xp (tid0 : Nat) (l : List HrTimer) (h : (removeHr tid0 l).2 = true) (hn : NoDupHrIds l) : NoDupHrIds (removeHr tid0 l).1 := by
  rw [NoDupHrIds_n_hh] at hn ⊢; exact removeHr_id_xn_hh (h := h) (hn := hn)
theorem SortedHard_dm_hh (a : List HrTimer) (x : HrTimer) (b : List HrTimer) (h : SortedHard (a ++ x :: b)) : SortedHard (a ++ b) := by
  induction a with
  | nil => simp only [List.nil_append] at *; first | (simp only [SortedHard] at h; exact h.2) | (cases b <;> grind [SortedHard]) | grind [SortedHard]
  | cons c a ih => simp only [List.cons_append] at *; first | (simp only [SortedHard] at h ⊢; exact ⟨fun y hy => h.1 y (by simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]), ih h.2⟩) | (cases a <;> cases b <;> simp only [List.nil_append, List.cons_append, SortedHard] at * <;> grind [SortedHard]) | grind [SortedHard]
theorem SortedHard_removeHr_xq (tid0 : Nat) (l : List HrTimer) (h : (removeHr tid0 l).2 = true) (hn : SortedHard l) : SortedHard (removeHr tid0 l).1 := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeHr_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact SortedHard_dm_hh _ _ _ hn
theorem removeHr_xz (tid0 : Nat) (l : List HrTimer) (h : (removeHr tid0 l).2 = false) : (removeHr tid0 l).1 = l := by
  induction l with
  | nil => simp [removeHr]
  | cons a0 t ih => simp only [removeHr] at h ⊢; split <;> simp_all
theorem insertSorted_ip_hh (t0 : HrTimer) (l : List HrTimer) : (insertSorted t0 l).Perm (t0 :: l) := by
  induction l with
  | nil => simp [insertSorted]
  | cons a0 t ih => simp only [insertSorted]; split <;> first | exact List.Perm.refl _ | exact (ih.cons a0).trans (List.Perm.swap _ _ _)
theorem insertSorted_im_hh (t0 : HrTimer) (l : List HrTimer) (x : HrTimer) : x ∈ insertSorted t0 l ↔ x = t0 ∨ x ∈ l := by
  rw [(insertSorted_ip_hh t0 l).mem_iff, List.mem_cons]
grind_pattern insertSorted_im_hh => x ∈ insertSorted t0 l
theorem insertSorted_il_hh (t0 : HrTimer) (l : List HrTimer) : (insertSorted t0 l).length = l.length + 1 := by
  rw [(insertSorted_ip_hh t0 l).length_eq, List.length_cons]
grind_pattern insertSorted_il_hh => (insertSorted t0 l).length
theorem NoDupHrIds_insertSorted_id_in (t0 : HrTimer) (l : List HrTimer) (hn : NoDupHrIds l) (h : ∀ y ∈ l, y.id ≠ t0.id) : NoDupHrIds (insertSorted t0 l) := by
  rw [NoDupHrIds_n_hh] at hn ⊢; refine ((insertSorted_ip_hh t0 l).map (·.id)).nodup_iff.2 ?_; rw [List.map_cons, List.nodup_cons]; exact ⟨by simpa using h, hn⟩
theorem SortedHard_pw_hh (l : List HrTimer) : SortedHard l ↔ l.Pairwise (fun uu vv => uu.hardExp ≤ vv.hardExp) := by
  induction l with
  | nil => simp [SortedHard]
  | cons a t ih => first | (simp only [SortedHard, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [SortedHard]
    | cons c u =>
      simp only [SortedHard] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem SortedHard_sl_hh (l m : List HrTimer) (h : m.Sublist l) (h2 : SortedHard l) : SortedHard m := by
  rw [SortedHard_pw_hh] at *; exact h2.sublist h
theorem SortedHard_tail_sq (l : List HrTimer) (h : SortedHard l) : SortedHard l.tail := SortedHard_sl_hh _ _ (List.tail_sublist _) h
theorem SortedHard_dropLast_sq (l : List HrTimer) (h : SortedHard l) : SortedHard l.dropLast := SortedHard_sl_hh _ _ (List.dropLast_sublist _) h
--auto

set_option maxHeartbeats 0 in
theorem step_ok (s : HrState) (op : HrOp) (h : ValidHr s) : ValidHr (stepHr s op) := by
  simp only [ValidHr] at h
  cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidHr]); (repeat' apply And.intro)))
  · grind [hasHrId, NoDupHrIds, insertSorted, insertSorted_ins_len, insertSorted_ins, hasHrId_ex_id, hasHrId_gx, insertSorted_mem, hasHrId_app_or, NoDupHrIds_ap_id, NoDupHrIds_insertSorted_id_in]
  · grind [hasHrId, SortedHard, insertSorted, insertSorted_ins_len, insertSorted_ins, hasHrId_ex_id, hasHrId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasHrId_app_or, SortedHard_tail_sq, SortedHard_dropLast_sq]
  · grind [hasHrId, insertSorted, insertSorted_ins_len, insertSorted_ins, hasHrId_ex_id, hasHrId_gx, insertSorted_mem, hasHrId_app_or]
  · grind [hasHrId, hasHrId_ex_id, hasHrId_gx, hasHrId_app_or]
  · grind [hasHrId, insertSorted, insertSorted_ins_len, insertSorted_ins, hasHrId_ex_id, hasHrId_gx, insertSorted_mem, hasHrId_app_or]
  · omega
  · grind [NoDupHrIds, removeHr, removeHr_pm, removeHr_pl, removeHr_pf, NoDupHrIds_ap_id, removeHr_xl, removeHr_xu, NoDupHrIds_removeHr_id_xp, removeHr_xz]
  · grind [SortedHard, removeHr, SortedHard_so, SortedHard_st, SortedHard_sa, removeHr_pm, removeHr_pl, removeHr_pf, SortedHard_removeHr_pp, removeHr_xl, removeHr_xu, SortedHard_removeHr_xq, removeHr_xz, SortedHard_tail_sq, SortedHard_dropLast_sq]
  · grind [removeHr, removeHr_pm, removeHr_pl, removeHr_pf, removeHr_xl, removeHr_xu, removeHr_xz]
  · grind [removeHr, removeHr_pm, removeHr_pl, removeHr_pf, removeHr_xl, removeHr_xu, removeHr_xz]
  · grind [removeHr, removeHr_pm, removeHr_pl, removeHr_pf, removeHr_xl, removeHr_xu, removeHr_xz]
  · omega
  · have q := h.1; simp only [‹s.armed = _›, NoDupHrIds] at q; exact NoDupHrIds_insertSorted_id_in _ _ q.2 ((hasHrId_m_hh _ _).1 q.1)
  · grind [SortedHard, insertSorted, insertSorted_ins_len, insertSorted_ins, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, SortedHard_tail_sq, SortedHard_dropLast_sq]
  · grind [insertSorted, insertSorted_ins_len, insertSorted_ins, insertSorted_mem]
  · grind []
  · grind [insertSorted, insertSorted_ins_len, insertSorted_ins, insertSorted_mem]
  · omega
  · grind [NoDupHrIds, NoDupHrIds_ap_id]
  · grind [SortedHard, SortedHard_so, SortedHard_st, SortedHard_sa, SortedHard_tail_sq, SortedHard_dropLast_sq]
  · grind []
  · grind []
  · grind []
  · omega
theorem run_ok (ops : List HrOp) : ∀ s, ValidHr s → ValidHr (runHr s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidHr (initHr ) := by
  first | (simp [ValidHr, initHr, hasHrId, NoDupHrIds, SortedHard, insertSorted, removeHr, insertSorted_ins_len, insertSorted_ins, hasHrId_ex_id, hasHrId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasHrId_app_or, removeHr_pm, removeHr_pl, removeHr_pf, SortedHard_removeHr_pp, NoDupHrIds_ap_id, removeHr_xl, removeHr_xu, NoDupHrIds_removeHr_id_xp, SortedHard_removeHr_xq, removeHr_xz, NoDupHrIds_insertSorted_id_in, SortedHard_tail_sq, SortedHard_dropLast_sq]; done) | grind [ValidHr, initHr, hasHrId, NoDupHrIds, SortedHard, insertSorted, removeHr, insertSorted_ins_len, insertSorted_ins, hasHrId_ex_id, hasHrId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasHrId_app_or, removeHr_pm, removeHr_pl, removeHr_pf, SortedHard_removeHr_pp, NoDupHrIds_ap_id, removeHr_xl, removeHr_xu, NoDupHrIds_removeHr_id_xp, SortedHard_removeHr_xq, removeHr_xz, NoDupHrIds_insertSorted_id_in, SortedHard_tail_sq, SortedHard_dropLast_sq] | (simp [ValidHr, initHr, hasHrId, NoDupHrIds, SortedHard, insertSorted, removeHr, insertSorted_ins_len, insertSorted_ins, hasHrId_ex_id, hasHrId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasHrId_app_or, removeHr_pm, removeHr_pl, removeHr_pf, SortedHard_removeHr_pp, NoDupHrIds_ap_id, removeHr_xl, removeHr_xu, NoDupHrIds_removeHr_id_xp, SortedHard_removeHr_xq, removeHr_xz, NoDupHrIds_insertSorted_id_in, SortedHard_tail_sq, SortedHard_dropLast_sq]; omega)
theorem reach_ok  (ops : List HrOp) : ValidHr (runHr (initHr ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runHr (initHr ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidHr, initHr, hasHrId, NoDupHrIds, SortedHard, insertSorted, removeHr, insertSorted_ins_len, insertSorted_ins, hasHrId_ex_id, hasHrId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasHrId_app_or, removeHr_pm, removeHr_pl, removeHr_pf, SortedHard_removeHr_pp, NoDupHrIds_ap_id, removeHr_xl, removeHr_xu, NoDupHrIds_removeHr_id_xp, SortedHard_removeHr_xq, removeHr_xz, NoDupHrIds_insertSorted_id_in, SortedHard_tail_sq, SortedHard_dropLast_sq]; done) | grind [ValidHr, initHr, hasHrId, NoDupHrIds, SortedHard, insertSorted, removeHr, insertSorted_ins_len, insertSorted_ins, hasHrId_ex_id, hasHrId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasHrId_app_or, removeHr_pm, removeHr_pl, removeHr_pf, SortedHard_removeHr_pp, NoDupHrIds_ap_id, removeHr_xl, removeHr_xu, NoDupHrIds_removeHr_id_xp, SortedHard_removeHr_xq, removeHr_xz, NoDupHrIds_insertSorted_id_in, SortedHard_tail_sq, SortedHard_dropLast_sq] | (simp [ValidHr, initHr, hasHrId, NoDupHrIds, SortedHard, insertSorted, removeHr, insertSorted_ins_len, insertSorted_ins, hasHrId_ex_id, hasHrId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasHrId_app_or, removeHr_pm, removeHr_pl, removeHr_pf, SortedHard_removeHr_pp, NoDupHrIds_ap_id, removeHr_xl, removeHr_xu, NoDupHrIds_removeHr_id_xp, SortedHard_removeHr_xq, removeHr_xz, NoDupHrIds_insertSorted_id_in, SortedHard_tail_sq, SortedHard_dropLast_sq]; omega))
  · grind [ValidHr, stepHr, hasHrId, NoDupHrIds, SortedHard, insertSorted, removeHr, insertSorted_ins_len, insertSorted_ins, hasHrId_ex_id, hasHrId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasHrId_app_or, removeHr_pm, removeHr_pl, removeHr_pf, SortedHard_removeHr_pp, NoDupHrIds_ap_id, removeHr_xl, removeHr_xu, NoDupHrIds_removeHr_id_xp, SortedHard_removeHr_xq, removeHr_xz, NoDupHrIds_insertSorted_id_in, SortedHard_tail_sq, SortedHard_dropLast_sq]
  · grind [ValidHr, stepHr, hasHrId, NoDupHrIds, SortedHard, insertSorted, removeHr, insertSorted_ins_len, insertSorted_ins, hasHrId_ex_id, hasHrId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasHrId_app_or, removeHr_pm, removeHr_pl, removeHr_pf, SortedHard_removeHr_pp, NoDupHrIds_ap_id, removeHr_xl, removeHr_xu, NoDupHrIds_removeHr_id_xp, SortedHard_removeHr_xq, removeHr_xz, NoDupHrIds_insertSorted_id_in, SortedHard_tail_sq, SortedHard_dropLast_sq]
  · grind [ValidHr, stepHr, hasHrId, NoDupHrIds, SortedHard, insertSorted, removeHr, insertSorted_ins_len, insertSorted_ins, hasHrId_ex_id, hasHrId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasHrId_app_or, removeHr_pm, removeHr_pl, removeHr_pf, SortedHard_removeHr_pp, NoDupHrIds_ap_id, removeHr_xl, removeHr_xu, NoDupHrIds_removeHr_id_xp, SortedHard_removeHr_xq, removeHr_xz, NoDupHrIds_insertSorted_id_in, SortedHard_tail_sq, SortedHard_dropLast_sq]
  · grind [ValidHr, stepHr, hasHrId, NoDupHrIds, SortedHard, insertSorted, removeHr, insertSorted_ins_len, insertSorted_ins, hasHrId_ex_id, hasHrId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasHrId_app_or, removeHr_pm, removeHr_pl, removeHr_pf, SortedHard_removeHr_pp, NoDupHrIds_ap_id, removeHr_xl, removeHr_xu, NoDupHrIds_removeHr_id_xp, SortedHard_removeHr_xq, removeHr_xz, NoDupHrIds_insertSorted_id_in, SortedHard_tail_sq, SortedHard_dropLast_sq]
  · grind [ValidHr, stepHr, hasHrId, NoDupHrIds, SortedHard, insertSorted, removeHr, insertSorted_ins_len, insertSorted_ins, hasHrId_ex_id, hasHrId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasHrId_app_or, removeHr_pm, removeHr_pl, removeHr_pf, SortedHard_removeHr_pp, NoDupHrIds_ap_id, removeHr_xl, removeHr_xu, NoDupHrIds_removeHr_id_xp, SortedHard_removeHr_xq, removeHr_xz, NoDupHrIds_insertSorted_id_in, SortedHard_tail_sq, SortedHard_dropLast_sq]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasHrId, NoDupHrIds, SortedHard, insertSorted, removeHr, insertSorted_ins_len, insertSorted_ins, hasHrId_ex_id, hasHrId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasHrId_app_or, removeHr_pm, removeHr_pl, removeHr_pf, SortedHard_removeHr_pp, NoDupHrIds_ap_id, removeHr_xl, removeHr_xu, NoDupHrIds_removeHr_id_xp, SortedHard_removeHr_xq, removeHr_xz, NoDupHrIds_insertSorted_id_in, SortedHard_tail_sq, SortedHard_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | rfl | grind [hasHrId, NoDupHrIds, SortedHard, insertSorted, removeHr, insertSorted_ins_len, insertSorted_ins, hasHrId_ex_id, hasHrId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasHrId_app_or, removeHr_pm, removeHr_pl, removeHr_pf, SortedHard_removeHr_pp, NoDupHrIds_ap_id, removeHr_xl, removeHr_xu, NoDupHrIds_removeHr_id_xp, SortedHard_removeHr_xq, removeHr_xz, NoDupHrIds_insertSorted_id_in, SortedHard_tail_sq, SortedHard_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasHrId, NoDupHrIds, SortedHard, insertSorted, removeHr, insertSorted_ins_len, insertSorted_ins, hasHrId_ex_id, hasHrId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasHrId_app_or, removeHr_pm, removeHr_pl, removeHr_pf, SortedHard_removeHr_pp, NoDupHrIds_ap_id, removeHr_xl, removeHr_xu, NoDupHrIds_removeHr_id_xp, SortedHard_removeHr_xq, removeHr_xz, NoDupHrIds_insertSorted_id_in, SortedHard_tail_sq, SortedHard_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | rfl | grind [hasHrId, NoDupHrIds, SortedHard, insertSorted, removeHr, insertSorted_ins_len, insertSorted_ins, hasHrId_ex_id, hasHrId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasHrId_app_or, removeHr_pm, removeHr_pl, removeHr_pf, SortedHard_removeHr_pp, NoDupHrIds_ap_id, removeHr_xl, removeHr_xu, NoDupHrIds_removeHr_id_xp, SortedHard_removeHr_xq, removeHr_xz, NoDupHrIds_insertSorted_id_in, SortedHard_tail_sq, SortedHard_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasHrId, NoDupHrIds, SortedHard, insertSorted, removeHr, insertSorted_ins_len, insertSorted_ins, hasHrId_ex_id, hasHrId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasHrId_app_or, removeHr_pm, removeHr_pl, removeHr_pf, SortedHard_removeHr_pp, NoDupHrIds_ap_id, removeHr_xl, removeHr_xu, NoDupHrIds_removeHr_id_xp, SortedHard_removeHr_xq, removeHr_xz, NoDupHrIds_insertSorted_id_in, SortedHard_tail_sq, SortedHard_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | rfl | grind [hasHrId, NoDupHrIds, SortedHard, insertSorted, removeHr, insertSorted_ins_len, insertSorted_ins, hasHrId_ex_id, hasHrId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasHrId_app_or, removeHr_pm, removeHr_pl, removeHr_pf, SortedHard_removeHr_pp, NoDupHrIds_ap_id, removeHr_xl, removeHr_xu, NoDupHrIds_removeHr_id_xp, SortedHard_removeHr_xq, removeHr_xz, NoDupHrIds_insertSorted_id_in, SortedHard_tail_sq, SortedHard_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasHrId, NoDupHrIds, SortedHard, insertSorted, removeHr, insertSorted_ins_len, insertSorted_ins, hasHrId_ex_id, hasHrId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasHrId_app_or, removeHr_pm, removeHr_pl, removeHr_pf, SortedHard_removeHr_pp, NoDupHrIds_ap_id, removeHr_xl, removeHr_xu, NoDupHrIds_removeHr_id_xp, SortedHard_removeHr_xq, removeHr_xz, NoDupHrIds_insertSorted_id_in, SortedHard_tail_sq, SortedHard_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | rfl | grind [hasHrId, NoDupHrIds, SortedHard, insertSorted, removeHr, insertSorted_ins_len, insertSorted_ins, hasHrId_ex_id, hasHrId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasHrId_app_or, removeHr_pm, removeHr_pl, removeHr_pf, SortedHard_removeHr_pp, NoDupHrIds_ap_id, removeHr_xl, removeHr_xu, NoDupHrIds_removeHr_id_xp, SortedHard_removeHr_xq, removeHr_xz, NoDupHrIds_insertSorted_id_in, SortedHard_tail_sq, SortedHard_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasHrId, NoDupHrIds, SortedHard, insertSorted, removeHr, insertSorted_ins_len, insertSorted_ins, hasHrId_ex_id, hasHrId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasHrId_app_or, removeHr_pm, removeHr_pl, removeHr_pf, SortedHard_removeHr_pp, NoDupHrIds_ap_id, removeHr_xl, removeHr_xu, NoDupHrIds_removeHr_id_xp, SortedHard_removeHr_xq, removeHr_xz, NoDupHrIds_insertSorted_id_in, SortedHard_tail_sq, SortedHard_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | rfl | grind [hasHrId, NoDupHrIds, SortedHard, insertSorted, removeHr, insertSorted_ins_len, insertSorted_ins, hasHrId_ex_id, hasHrId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasHrId_app_or, removeHr_pm, removeHr_pl, removeHr_pf, SortedHard_removeHr_pp, NoDupHrIds_ap_id, removeHr_xl, removeHr_xu, NoDupHrIds_removeHr_id_xp, SortedHard_removeHr_xq, removeHr_xz, NoDupHrIds_insertSorted_id_in, SortedHard_tail_sq, SortedHard_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasHrId, NoDupHrIds, SortedHard, insertSorted, removeHr, insertSorted_ins_len, insertSorted_ins, hasHrId_ex_id, hasHrId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasHrId_app_or, removeHr_pm, removeHr_pl, removeHr_pf, SortedHard_removeHr_pp, NoDupHrIds_ap_id, removeHr_xl, removeHr_xu, NoDupHrIds_removeHr_id_xp, SortedHard_removeHr_xq, removeHr_xz, NoDupHrIds_insertSorted_id_in, SortedHard_tail_sq, SortedHard_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | rfl | grind [hasHrId, NoDupHrIds, SortedHard, insertSorted, removeHr, insertSorted_ins_len, insertSorted_ins, hasHrId_ex_id, hasHrId_gx, SortedHard_so, SortedHard_st, SortedHard_sa, insertSorted_mem, insertSorted_SortedHard_si, hasHrId_app_or, removeHr_pm, removeHr_pl, removeHr_pf, SortedHard_removeHr_pp, NoDupHrIds_ap_id, removeHr_xl, removeHr_xu, NoDupHrIds_removeHr_id_xp, SortedHard_removeHr_xq, removeHr_xz, NoDupHrIds_insertSorted_id_in, SortedHard_tail_sq, SortedHard_dropLast_sq]))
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
