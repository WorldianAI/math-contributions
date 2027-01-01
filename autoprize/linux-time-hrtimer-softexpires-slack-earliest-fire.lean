/-
  AutoPrize (autoprize.org), problem linux-time-hrtimer-softexpires-slack-earliest-fire
  Accepted 2026-12-31, proof id 60033, first solver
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
theorem insertByExpires_ins_len (t : HrTimer) (l : List HrTimer) : (insertByExpires t l).length = l.length + 1 := by
  induction l <;> first | grind [insertByExpires] | grind (splits := 20) [insertByExpires, Option.isSome]
theorem insertByExpires_ins (t : HrTimer) (l : List HrTimer) (x : HrTimer) : x ∈ insertByExpires t l ↔ x = t ∨ x ∈ l := by
  induction l <;> first | grind [insertByExpires] | grind (splits := 20) [insertByExpires, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem SortedNat_so (a : Nat) (l : List Nat) : SortedNat (a :: l) ↔ (∀ x ∈ l, a ≤ x) ∧ SortedNat l := by
  induction l generalizing a <;> first | grind [SortedNat] | grind (splits := 20) [SortedNat, Option.isSome]
theorem SortedNat_st (a : Nat) (l : List Nat) (h : SortedNat (a :: l)) : SortedNat l := by
  induction l <;> first | grind [SortedNat] | grind (splits := 20) [SortedNat, Option.isSome]
theorem SortedNat_sa (b : Nat) (l : List Nat) (h : SortedNat l) (h2 : ∀ x ∈ l, x ≤ b) : SortedNat (l ++ [b]) := by
  induction l <;> first | grind [SortedNat, SortedNat_so] | grind (splits := 20) [SortedNat, SortedNat_so, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem removeTimer_pm (k : Nat) (l : List HrTimer) (x : HrTimer) (h : x ∈ (removeTimer k l).1) : x ∈ l := by
  induction l <;> first | grind [removeTimer] | grind (splits := 20) [removeTimer, Option.isSome]
theorem removeTimer_pl (k : Nat) (l : List HrTimer) (h : (removeTimer k l).2 = true) : (removeTimer k l).1.length + 1 = l.length := by
  induction l <;> first | grind [removeTimer] | grind (splits := 20) [removeTimer, Option.isSome]
theorem removeTimer_pf (k : Nat) (l : List HrTimer) (h : (removeTimer k l).2 = false) : (removeTimer k l).1 = l := by
  induction l <;> first | grind [removeTimer] | grind (splits := 20) [removeTimer, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_tid_ap_id (a : HrTimer) (l : List HrTimer) (h : NoDupNat (l.map (·.tid))) (h2 : ∀ x ∈ l, x.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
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
theorem NoDupNat_HrTimer_tid_uq_hh (l : List HrTimer) (hn : NoDupNat (l.map (·.tid))) (x y : HrTimer) (hx : x ∈ l) (hy : y ∈ l) (e : x.tid = y.tid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_HrTimer_tid_ax_hh (l : List HrTimer) (a : HrTimer) (hn : NoDupNat (l.map (·.tid))) (h : ∀ y ∈ l, y.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_HrTimer_expires_uq_hh (l : List HrTimer) (hn : NoDupNat (l.map (·.expires))) (x y : HrTimer) (hx : x ∈ l) (hy : y ∈ l) (e : x.expires = y.expires) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_HrTimer_expires_ax_hh (l : List HrTimer) (a : HrTimer) (hn : NoDupNat (l.map (·.expires))) (h : ∀ y ∈ l, y.expires ≠ a.expires) : NoDupNat ((l ++ [a]).map (·.expires)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem removeTimer_xs_hh (tid0 : Nat) (l : List HrTimer) (h : (removeTimer tid0 l).2 = true) : ∃ x a b, l = a ++ x :: b ∧ (removeTimer tid0 l).1 = a ++ b ∧ (x.tid == tid0) := by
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
theorem removeTimer_xl (tid0 : Nat) (l : List HrTimer) (h : (removeTimer tid0 l).2 = true) : (removeTimer tid0 l).1.length + 1 = l.length := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeTimer_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem removeTimer_xu (tid0 : Nat) (l : List HrTimer) (h : (removeTimer tid0 l).2 = true) (y : HrTimer) (hy : y ∈ (removeTimer tid0 l).1) : y ∈ l := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeTimer_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem removeTimer_tid_xn_hh (tid0 : Nat) (l : List HrTimer) (h : (removeTimer tid0 l).2 = true) (hn : (l.map (·.tid)).Nodup) : ((removeTimer tid0 l).1.map (·.tid)).Nodup := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeTimer_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem NoDupNat_removeTimer_tid_xp (tid0 : Nat) (l : List HrTimer) (h : (removeTimer tid0 l).2 = true) (hn : NoDupNat (l.map (·.tid))) : NoDupNat ((removeTimer tid0 l).1.map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; exact removeTimer_tid_xn_hh (h := h) (hn := hn)
theorem removeTimer_expires_xn_hh (tid0 : Nat) (l : List HrTimer) (h : (removeTimer tid0 l).2 = true) (hn : (l.map (·.expires)).Nodup) : ((removeTimer tid0 l).1.map (·.expires)).Nodup := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeTimer_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem NoDupNat_removeTimer_expires_xp (tid0 : Nat) (l : List HrTimer) (h : (removeTimer tid0 l).2 = true) (hn : NoDupNat (l.map (·.expires))) : NoDupNat ((removeTimer tid0 l).1.map (·.expires)) := by
  rw [NoDupNat_n_hh] at hn ⊢; exact removeTimer_expires_xn_hh (h := h) (hn := hn)
theorem removeTimer_xz (tid0 : Nat) (l : List HrTimer) (h : (removeTimer tid0 l).2 = false) : (removeTimer tid0 l).1 = l := by
  induction l with
  | nil => simp [removeTimer]
  | cons a0 t ih => simp only [removeTimer] at h ⊢; split <;> simp_all
theorem insertByExpires_ip_hh (t0 : HrTimer) (l : List HrTimer) : (insertByExpires t0 l).Perm (t0 :: l) := by
  induction l with
  | nil => simp [insertByExpires]
  | cons a0 t ih => simp only [insertByExpires]; split <;> first | exact List.Perm.refl _ | exact (ih.cons a0).trans (List.Perm.swap _ _ _)
theorem insertByExpires_im_hh (t0 : HrTimer) (l : List HrTimer) (x : HrTimer) : x ∈ insertByExpires t0 l ↔ x = t0 ∨ x ∈ l := by
  rw [(insertByExpires_ip_hh t0 l).mem_iff, List.mem_cons]
grind_pattern insertByExpires_im_hh => x ∈ insertByExpires t0 l
theorem insertByExpires_il_hh (t0 : HrTimer) (l : List HrTimer) : (insertByExpires t0 l).length = l.length + 1 := by
  rw [(insertByExpires_ip_hh t0 l).length_eq, List.length_cons]
grind_pattern insertByExpires_il_hh => (insertByExpires t0 l).length
theorem NoDupNat_insertByExpires_tid_in (t0 : HrTimer) (l : List HrTimer) (hn : NoDupNat (l.map (·.tid))) (h : ∀ y ∈ l, y.tid ≠ t0.tid) : NoDupNat ((insertByExpires t0 l).map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; refine ((insertByExpires_ip_hh t0 l).map (·.tid)).nodup_iff.2 ?_; rw [List.map_cons, List.nodup_cons]; exact ⟨by simpa using h, hn⟩
theorem NoDupNat_insertByExpires_expires_in (t0 : HrTimer) (l : List HrTimer) (hn : NoDupNat (l.map (·.expires))) (h : ∀ y ∈ l, y.expires ≠ t0.expires) : NoDupNat ((insertByExpires t0 l).map (·.expires)) := by
  rw [NoDupNat_n_hh] at hn ⊢; refine ((insertByExpires_ip_hh t0 l).map (·.expires)).nodup_iff.2 ?_; rw [List.map_cons, List.nodup_cons]; exact ⟨by simpa using h, hn⟩
theorem SortedNat_pw_hh (l : List Nat) : SortedNat l ↔ l.Pairwise (fun uu vv => uu ≤ vv) := by
  induction l with
  | nil => simp [SortedNat]
  | cons a t ih => first | (simp only [SortedNat, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [SortedNat]
    | cons c u =>
      simp only [SortedNat] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem SortedNat_sl_hh (l m : List Nat) (h : m.Sublist l) (h2 : SortedNat l) : SortedNat m := by
  rw [SortedNat_pw_hh] at *; exact h2.sublist h
theorem SortedNat_tail_sq (l : List Nat) (h : SortedNat l) : SortedNat l.tail := SortedNat_sl_hh _ _ (List.tail_sublist _) h
theorem SortedNat_dropLast_sq (l : List Nat) (h : SortedNat l) : SortedNat l.dropLast := SortedNat_sl_hh _ _ (List.dropLast_sublist _) h
--auto
theorem sn (l : List HrTimer) : SortedNat (l.map (fun t => t.expires)) ↔ l.Pairwise (fun a b => a.expires ≤ b.expires) := by
  induction l with
  | nil => simp [SortedNat]
  | cons a t ih => cases t with
    | nil => simp [SortedNat]
    | cons c u =>
      simp only [List.map_cons, SortedNat] at ih ⊢; rw [List.pairwise_cons, ← ih]; constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩; rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · exact Nat.le_trans h.1 ((List.pairwise_cons.1 (ih.1 h.2)).1 y g)
      · intro h; exact ⟨h.1 c (by simp), h.2⟩
theorem si (t : HrTimer) (l : List HrTimer) (h : SortedNat (l.map (fun t => t.expires))) : SortedNat ((insertByExpires t l).map (fun t => t.expires)) := by
  rw [sn] at *; induction l with
  | nil => simp [insertByExpires]
  | cons a r ih => rw [List.pairwise_cons] at h; simp only [insertByExpires]; split
                   · rename_i c; simp at c; rw [List.pairwise_cons, List.pairwise_cons]; refine ⟨fun y hy => ?_, h⟩; rcases List.mem_cons.1 hy with g | g
                     · rw [g]; exact c
                     · exact Nat.le_trans c (h.1 y g)
                   · rename_i c; simp at c; rw [List.pairwise_cons]; refine ⟨fun y hy => ?_, ih h.2⟩; rcases (insertByExpires_im_hh _ _ _).1 hy with g | g
                     · rw [g]; omega
                     · exact h.1 y g
theorem sr (k : Nat) (l : List HrTimer) : ((removeTimer k l).1).Sublist l := by
  induction l with
  | nil => simp [removeTimer]
  | cons a t ih => simp only [removeTimer]; split
                   · exact List.sublist_cons_self _ _
                   · exact ih.cons₂ _
theorem sq (k : Nat) (l : List HrTimer) (h : SortedNat (l.map (fun t => t.expires))) : SortedNat ((removeTimer k l).1.map (fun t => t.expires)) := by
  rw [sn] at *; exact h.sublist (sr k l)
theorem sh (l r : List HrTimer) (t x : HrTimer) (h : SortedNat (l.map (fun t => t.expires))) (e : l = t :: r) (hx : x ∈ l) : t.expires ≤ x.expires := by
  subst e; rw [sn, List.pairwise_cons] at h; rcases List.mem_cons.1 hx with g | g
  · rw [g]; exact Nat.le_refl _
  · exact h.1 x g
--nohint sn
--nohint si
--nohint sr
--nohint sq
--nohint sh

set_option maxHeartbeats 0 in
theorem step_ok (s : HrState) (op : HrOp) (h : ValidHr s) : ValidHr (stepHr s op) := by
  simp only [ValidHr] at h
  cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidHr]); (repeat' apply And.intro)))
  · grind [NoDupNat, insertByExpires, NoDupNat_append, insertByExpires_ins_len, insertByExpires_ins, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_insertByExpires_tid_in, NoDupNat_insertByExpires_expires_in]
  · exact si _ _ h.2.1
  · grind [insertByExpires, insertByExpires_ins_len, insertByExpires_ins]
  · grind [insertByExpires, insertByExpires_ins_len, insertByExpires_ins]
  · grind [NoDupNat, removeTimer, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_expires_xp, removeTimer_xz]
  · exact sq _ _ h.2.1
  · grind [removeTimer, removeTimer_pm, removeTimer_pl, removeTimer_pf, removeTimer_xl, removeTimer_xu, removeTimer_xz]
  · grind [removeTimer, removeTimer_pm, removeTimer_pl, removeTimer_pf, removeTimer_xl, removeTimer_xu, removeTimer_xz]
  · grind [NoDupNat, insertByExpires, NoDupNat_append, insertByExpires_ins_len, insertByExpires_ins, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_insertByExpires_tid_in, NoDupNat_insertByExpires_expires_in]
  · apply si; have q := h.2.1; rw [‹s.armed = _›] at q; rw [sn] at *; exact (List.pairwise_cons.1 q).2
  · grind [insertByExpires, insertByExpires_ins_len, insertByExpires_ins]
  · grind [insertByExpires, insertByExpires_ins_len, insertByExpires_ins]
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]
  · grind [SortedNat, SortedNat_so, SortedNat_st, SortedNat_sa, SortedNat_tail_sq, SortedNat_dropLast_sq]
  · grind []
  · grind []
theorem run_ok (ops : List HrOp) : ∀ s, ValidHr s → ValidHr (runHr s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidHr (initHr ) := by
  first | (simp [ValidHr, initHr, NoDupNat, SortedNat, insertByExpires, removeTimer, NoDupNat_append, insertByExpires_ins_len, insertByExpires_ins, NoDupNat_app, NoDupNat_cat, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_expires_xp, removeTimer_xz, NoDupNat_insertByExpires_tid_in, NoDupNat_insertByExpires_expires_in, SortedNat_tail_sq, SortedNat_dropLast_sq]; done) | grind [ValidHr, initHr, NoDupNat, SortedNat, insertByExpires, removeTimer, NoDupNat_append, insertByExpires_ins_len, insertByExpires_ins, NoDupNat_app, NoDupNat_cat, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_expires_xp, removeTimer_xz, NoDupNat_insertByExpires_tid_in, NoDupNat_insertByExpires_expires_in, SortedNat_tail_sq, SortedNat_dropLast_sq] | (simp [ValidHr, initHr, NoDupNat, SortedNat, insertByExpires, removeTimer, NoDupNat_append, insertByExpires_ins_len, insertByExpires_ins, NoDupNat_app, NoDupNat_cat, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_expires_xp, removeTimer_xz, NoDupNat_insertByExpires_tid_in, NoDupNat_insertByExpires_expires_in, SortedNat_tail_sq, SortedNat_dropLast_sq]; omega)
theorem reach_ok  (ops : List HrOp) : ValidHr (runHr (initHr ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runHr (initHr ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidHr, initHr, NoDupNat, SortedNat, insertByExpires, removeTimer, NoDupNat_append, insertByExpires_ins_len, insertByExpires_ins, NoDupNat_app, NoDupNat_cat, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_expires_xp, removeTimer_xz, NoDupNat_insertByExpires_tid_in, NoDupNat_insertByExpires_expires_in, SortedNat_tail_sq, SortedNat_dropLast_sq]; done) | grind [ValidHr, initHr, NoDupNat, SortedNat, insertByExpires, removeTimer, NoDupNat_append, insertByExpires_ins_len, insertByExpires_ins, NoDupNat_app, NoDupNat_cat, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_expires_xp, removeTimer_xz, NoDupNat_insertByExpires_tid_in, NoDupNat_insertByExpires_expires_in, SortedNat_tail_sq, SortedNat_dropLast_sq] | (simp [ValidHr, initHr, NoDupNat, SortedNat, insertByExpires, removeTimer, NoDupNat_append, insertByExpires_ins_len, insertByExpires_ins, NoDupNat_app, NoDupNat_cat, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_expires_xp, removeTimer_xz, NoDupNat_insertByExpires_tid_in, NoDupNat_insertByExpires_expires_in, SortedNat_tail_sq, SortedNat_dropLast_sq]; omega))
  · exact sh _ _ _ _ (by assumption) (by assumption) (by assumption)
  · grind [ValidHr, stepHr, NoDupNat, SortedNat, insertByExpires, removeTimer, NoDupNat_append, insertByExpires_ins_len, insertByExpires_ins, NoDupNat_app, NoDupNat_cat, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_expires_xp, removeTimer_xz, NoDupNat_insertByExpires_tid_in, NoDupNat_insertByExpires_expires_in, SortedNat_tail_sq, SortedNat_dropLast_sq]
  · grind [ValidHr, stepHr, NoDupNat, SortedNat, insertByExpires, removeTimer, NoDupNat_append, insertByExpires_ins_len, insertByExpires_ins, NoDupNat_app, NoDupNat_cat, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_expires_xp, removeTimer_xz, NoDupNat_insertByExpires_tid_in, NoDupNat_insertByExpires_expires_in, SortedNat_tail_sq, SortedNat_dropLast_sq]
  · grind [ValidHr, stepHr, NoDupNat, SortedNat, insertByExpires, removeTimer, NoDupNat_append, insertByExpires_ins_len, insertByExpires_ins, NoDupNat_app, NoDupNat_cat, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_expires_xp, removeTimer_xz, NoDupNat_insertByExpires_tid_in, NoDupNat_insertByExpires_expires_in, SortedNat_tail_sq, SortedNat_dropLast_sq]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, SortedNat, insertByExpires, removeTimer, NoDupNat_append, insertByExpires_ins_len, insertByExpires_ins, NoDupNat_app, NoDupNat_cat, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_expires_xp, removeTimer_xz, NoDupNat_insertByExpires_tid_in, NoDupNat_insertByExpires_expires_in, SortedNat_tail_sq, SortedNat_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, SortedNat, insertByExpires, removeTimer, NoDupNat_append, insertByExpires_ins_len, insertByExpires_ins, NoDupNat_app, NoDupNat_cat, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_expires_xp, removeTimer_xz, NoDupNat_insertByExpires_tid_in, NoDupNat_insertByExpires_expires_in, SortedNat_tail_sq, SortedNat_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, SortedNat, insertByExpires, removeTimer, NoDupNat_append, insertByExpires_ins_len, insertByExpires_ins, NoDupNat_app, NoDupNat_cat, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_expires_xp, removeTimer_xz, NoDupNat_insertByExpires_tid_in, NoDupNat_insertByExpires_expires_in, SortedNat_tail_sq, SortedNat_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, SortedNat, insertByExpires, removeTimer, NoDupNat_append, insertByExpires_ins_len, insertByExpires_ins, NoDupNat_app, NoDupNat_cat, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_expires_xp, removeTimer_xz, NoDupNat_insertByExpires_tid_in, NoDupNat_insertByExpires_expires_in, SortedNat_tail_sq, SortedNat_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, SortedNat, insertByExpires, removeTimer, NoDupNat_append, insertByExpires_ins_len, insertByExpires_ins, NoDupNat_app, NoDupNat_cat, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_expires_xp, removeTimer_xz, NoDupNat_insertByExpires_tid_in, NoDupNat_insertByExpires_expires_in, SortedNat_tail_sq, SortedNat_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, SortedNat, insertByExpires, removeTimer, NoDupNat_append, insertByExpires_ins_len, insertByExpires_ins, NoDupNat_app, NoDupNat_cat, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_expires_xp, removeTimer_xz, NoDupNat_insertByExpires_tid_in, NoDupNat_insertByExpires_expires_in, SortedNat_tail_sq, SortedNat_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, SortedNat, insertByExpires, removeTimer, NoDupNat_append, insertByExpires_ins_len, insertByExpires_ins, NoDupNat_app, NoDupNat_cat, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_expires_xp, removeTimer_xz, NoDupNat_insertByExpires_tid_in, NoDupNat_insertByExpires_expires_in, SortedNat_tail_sq, SortedNat_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, SortedNat, insertByExpires, removeTimer, NoDupNat_append, insertByExpires_ins_len, insertByExpires_ins, NoDupNat_app, NoDupNat_cat, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_expires_xp, removeTimer_xz, NoDupNat_insertByExpires_tid_in, NoDupNat_insertByExpires_expires_in, SortedNat_tail_sq, SortedNat_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, SortedNat, insertByExpires, removeTimer, NoDupNat_append, insertByExpires_ins_len, insertByExpires_ins, NoDupNat_app, NoDupNat_cat, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_expires_xp, removeTimer_xz, NoDupNat_insertByExpires_tid_in, NoDupNat_insertByExpires_expires_in, SortedNat_tail_sq, SortedNat_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, SortedNat, insertByExpires, removeTimer, NoDupNat_append, insertByExpires_ins_len, insertByExpires_ins, NoDupNat_app, NoDupNat_cat, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_expires_xp, removeTimer_xz, NoDupNat_insertByExpires_tid_in, NoDupNat_insertByExpires_expires_in, SortedNat_tail_sq, SortedNat_dropLast_sq]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
