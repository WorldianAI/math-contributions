/-
  AutoPrize (autoprize.org), problem linux-mm-workingset-shadow-refault-distance-age-monotonicity
  Accepted 2026-12-31, proof id 60239, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem remSlot_mem (k : Nat) (l : List XaSlot) (x : XaSlot) (h : x ∈ remSlot k l) : x ∈ l := by
  induction l <;> first | grind [remSlot] | grind (splits := 20) [remSlot, Option.isSome]
theorem NoDupSlots_remSlot (k : Nat) (l : List XaSlot) (h : NoDupSlots l) : NoDupSlots (remSlot k l) := by
  induction l <;> first | grind [remSlot, NoDupSlots, remSlot_mem] | grind (splits := 20) [remSlot, NoDupSlots, remSlot_mem, Option.isSome]
theorem remSlot_ne (k : Nat) (l : List XaSlot) (x : XaSlot) (hn : NoDupSlots l) (h : x ∈ remSlot k l) : x.idx ≠ k := by
  induction l <;> first | grind [remSlot, NoDupSlots, remSlot_mem] | grind (splits := 20) [remSlot, NoDupSlots, remSlot_mem, Option.isSome]
theorem countActive_append (l m : List XaSlot) : countActive (l ++ m) = countActive l + countActive m := by
  induction l <;> first | grind [countActive] | grind (splits := 20) [countActive, Option.isSome]
theorem NoDupSlots_append (l : List XaSlot) (a : XaSlot) (h : NoDupSlots l) (h2 : ∀ x ∈ l, x.idx ≠ a.idx) : NoDupSlots (l ++ [a]) := by
  induction l <;> first | grind [NoDupSlots] | grind (splits := 20) [NoDupSlots, Option.isSome]
theorem updSlot_len_le (idx : Nat) (e : XaEntry) (l : List XaSlot) : (updSlot idx e l).length ≤ l.length := by
  induction l <;> first | grind [updSlot] | grind (splits := 20) [updSlot, Option.isSome]
theorem updSlot_len_eq (idx : Nat) (e : XaEntry) (l : List XaSlot) : (updSlot idx e l).length = l.length := by
  induction l <;> first | grind [updSlot] | grind (splits := 20) [updSlot, Option.isSome]
theorem updSlot_key (idx : Nat) (e : XaEntry) (l : List XaSlot) (x : XaSlot) (h : x ∈ updSlot idx e l) : ∃ y ∈ l, y.idx = x.idx := by
  induction l <;> first | grind [updSlot] | grind (splits := 20) [updSlot, Option.isSome]
theorem NoDupSlots_updSlot_p (idx : Nat) (e : XaEntry) (l : List XaSlot) (h : NoDupSlots l) : NoDupSlots (updSlot idx e l) := by
  induction l <;> first | grind [updSlot, NoDupSlots, updSlot_key] | grind (splits := 20) [updSlot, NoDupSlots, updSlot_key, Option.isSome]
theorem NoDupSlots_cat_idx (l m : List XaSlot) : NoDupSlots (l ++ m) ↔ NoDupSlots l ∧ NoDupSlots m ∧ ∀ x ∈ l, ∀ y ∈ m, x.idx ≠ y.idx := by
  induction l <;> first | grind [NoDupSlots] | grind (splits := 20) [NoDupSlots, Option.isSome]
theorem remSlot_gm (idx : Nat) (l : List XaSlot) (x : XaSlot) (h : x ∈ remSlot idx l) : x ∈ l := by
  induction l <;> first | grind [remSlot] | grind (splits := 20) [remSlot, Option.isSome]
theorem remSlot_gi (idx : Nat) (l : List XaSlot) (x : XaSlot) : x ∈ remSlot idx l ↔ x ∈ l ∧ ¬(x.idx == idx) := by
  induction l <;> first | grind [remSlot] | grind (splits := 20) [remSlot, Option.isSome]
theorem countActive_app_add  (l m : List XaSlot) : countActive  (l ++ m) = countActive  l + countActive  m := by
  induction l <;> first | grind [countActive] | grind (splits := 20) [countActive, Option.isSome]
theorem remSlot_idn (k : Nat) (l : List XaSlot) (h : ∀ e ∈ l, e.idx ≠ k) : remSlot k l = l := by
  induction l <;> first | grind [remSlot] | grind (splits := 20) [remSlot, Option.isSome]
theorem NoDupSlots_n_hh (l : List XaSlot) : (NoDupSlots l) ↔ (l.map (·.idx)).Nodup := by
  induction l with
  | nil => simp [NoDupSlots]
  | cons a0 t ih => simp only [NoDupSlots, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupSlots_ap_id (a : XaSlot) (l : List XaSlot) (h : NoDupSlots l) (h2 : ∀ x ∈ l, x.idx ≠ a.idx) : NoDupSlots (l ++ [a]) := by
  rw [NoDupSlots_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updSlot_idx_s_hh (idx : Nat) (e : XaEntry) (l : List XaSlot) : ((updSlot idx e l).map (·.idx)).Sublist (l.map (·.idx)) := by
  induction l with
  | nil => simp [updSlot]
  | cons a0 t ih =>
    simp only [updSlot, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupSlots_updSlot_id (idx : Nat) (e : XaEntry) (l : List XaSlot) (h : NoDupSlots l) : NoDupSlots (updSlot idx e l) := by
  rw [NoDupSlots_n_hh] at h ⊢; exact h.sublist (updSlot_idx_s_hh idx e l)
theorem remSlot_idx_s_hh (idx : Nat) (l : List XaSlot) : ((remSlot idx l).map (·.idx)).Sublist (l.map (·.idx)) := by
  induction l with
  | nil => simp [remSlot]
  | cons a0 t ih =>
    simp only [remSlot, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupSlots_remSlot_id (idx : Nat) (l : List XaSlot) (h : NoDupSlots l) : NoDupSlots (remSlot idx l) := by
  rw [NoDupSlots_n_hh] at h ⊢; exact h.sublist (remSlot_idx_s_hh idx l)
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
theorem NoDupSlots_XaSlot_idx_uq_hh (l : List XaSlot) (hn : NoDupSlots l) (x y : XaSlot) (hx : x ∈ l) (hy : y ∈ l) (e : x.idx = y.idx) : x = y := by
  rw [NoDupSlots_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updSlot_yw (idx0 : Nat) (e0 : XaEntry) (l : List XaSlot) (x : XaSlot) (h : x ∈ updSlot idx0 e0 l) : x ∈ l ∨ ∃ y ∈ l, y.idx = idx0 ∧ x = (fun w1 : XaSlot => { w1 with entry := e0 }) y := by
  induction l with
  | nil => simp [updSlot] at h
  | cons a0 t ih => simp only [updSlot] at h; grind
theorem updSlot_yz_hh (idx0 : Nat) (e0 : XaEntry) (l : List XaSlot) (h : ∀ y ∈ l, y.idx ≠ idx0) : updSlot idx0 e0 l = l := by
  induction l with
  | nil => simp [updSlot]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updSlot, *]
theorem updSlot_idx_yk_hh (idx0 : Nat) (e0 : XaEntry) (l : List XaSlot) (hf : ∀ y, ((fun w1 : XaSlot => { w1 with entry := e0 }) y).idx = y.idx) (hn : (l.map (·.idx)).Nodup) (x : XaSlot) (h : x ∈ updSlot idx0 e0 l) : (x ∈ l ∧ x.idx ≠ idx0) ∨ ∃ y ∈ l, y.idx = idx0 ∧ x = (fun w1 : XaSlot => { w1 with entry := e0 }) y := by
  induction l with
  | nil => simp [updSlot] at h
  | cons a0 t ih => have hz := updSlot_yz_hh idx0 e0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updSlot] at h; grind
theorem countActive_updSlot_ym_hh  (idx0 : Nat) (e0 : XaEntry) (l : List XaSlot) (e : XaSlot) (hn : (l.map (·.idx)).Nodup) (hm : e ∈ l) (hk : e.idx = idx0) : countActive  (updSlot idx0 e0 l) + countActive  [e] = countActive  l + countActive  [(fun w1 : XaSlot => { w1 with entry := e0 }) e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updSlot_yz_hh idx0 e0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updSlot, countActive, w, hk]; try omega
    · have := i g; have c : ¬ (a0.idx = idx0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updSlot, countActive, c] at *; omega
theorem countActive_updSlot_NoDupSlots_yp_hh  (idx0 : Nat) (e0 : XaEntry) (l : List XaSlot) (e : XaSlot) (hn : NoDupSlots l) (hm : e ∈ l) (hk : e.idx = idx0) : countActive  (updSlot idx0 e0 l) + countActive  [e] = countActive  l + countActive  [(fun w1 : XaSlot => { w1 with entry := e0 }) e] := by
  rw [NoDupSlots_n_hh] at hn; exact countActive_updSlot_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countActive_updSlot_NoDupSlots_yp_hh => countActive  (updSlot idx0 e0 l), e ∈ l
theorem updSlot_NoDupSlots_yi_hh (idx0 : Nat) (e0 : XaEntry) (l : List XaSlot) (y : XaSlot) (hn : NoDupSlots l) (h : y ∈ l) : (y ∈ updSlot idx0 e0 l ∧ y.idx ≠ idx0) ∨ ((fun w1 : XaSlot => { w1 with entry := e0 }) y ∈ updSlot idx0 e0 l ∧ y.idx = idx0) := by
  rw [NoDupSlots_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updSlot_yz_hh idx0 e0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.idx = idx0
      · exact Or.inr ⟨by simp [updSlot, c], c⟩
      · exact Or.inl ⟨by simp [updSlot, c], c⟩
    · by_cases c : a0.idx = idx0
      · have e : y.idx ≠ idx0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updSlot, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updSlot, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updSlot, c, q.1], q.2⟩
grind_pattern updSlot_NoDupSlots_yi_hh => updSlot idx0 e0 l, y ∈ l
theorem updSlot_NoDupSlots_ye_hh (idx0 : Nat) (e0 : XaEntry) (l : List XaSlot) (e x : XaSlot) (hf : ∀ y, ((fun w1 : XaSlot => { w1 with entry := e0 }) y).idx = y.idx) (hn : NoDupSlots l) (hm : e ∈ l) (hk : e.idx = idx0) (h : x ∈ updSlot idx0 e0 l) : (x ∈ l ∧ x.idx ≠ idx0) ∨ x = (fun w1 : XaSlot => { w1 with entry := e0 }) e := by
  have q := hn; rw [NoDupSlots_n_hh] at q
  rcases updSlot_idx_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupSlots_XaSlot_idx_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updSlot_NoDupSlots_ye_hh => x ∈ updSlot idx0 e0 l, e ∈ l
theorem updSlot_NoDupSlots_yk (idx0 : Nat) (e0 : XaEntry) (l : List XaSlot) (hf : ∀ y, ((fun w1 : XaSlot => { w1 with entry := e0 }) y).idx = y.idx) (hn : NoDupSlots l) (x : XaSlot) (h : x ∈ updSlot idx0 e0 l) : (x ∈ l ∧ x.idx ≠ idx0) ∨ ∃ y ∈ l, y.idx = idx0 ∧ x = (fun w1 : XaSlot => { w1 with entry := e0 }) y := by
  rw [NoDupSlots_n_hh] at hn; exact updSlot_idx_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem countActive_ml_hh  (l : List XaSlot) (e : XaSlot) (h : e ∈ l) : countActive  [e] ≤ countActive  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countActive]; omega
                    · have := ih g; simp only [countActive] at *; omega
grind_pattern countActive_ml_hh => countActive  l, e ∈ l
theorem remSlot_rz_hh (idx0 : Nat) (l : List XaSlot) (h : ∀ y ∈ l, y.idx ≠ idx0) : remSlot idx0 l = l := by
  induction l with
  | nil => simp [remSlot]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [remSlot, *]
theorem remSlot_rk_hh (idx0 : Nat) (l : List XaSlot) (hn : (l.map (·.idx)).Nodup) (x : XaSlot) : x ∈ remSlot idx0 l ↔ x ∈ l ∧ x.idx ≠ idx0 := by
  induction l with
  | nil => simp [remSlot]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := remSlot_rz_hh idx0 t; have hm : ∀ y ∈ t, y.idx ≠ a0.idx := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.idx = idx0
    · have w := hz (by rw [← c]; exact hm); simp [remSlot, c, w]; grind
    · simp [remSlot, c, i]; grind
theorem countActive_remSlot_rm_hh  (idx0 : Nat) (l : List XaSlot) (e : XaSlot) (hn : (l.map (·.idx)).Nodup) (hm : e ∈ l) (hk : e.idx = idx0) : countActive  (remSlot idx0 l) + countActive  [e] = countActive  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := remSlot_rz_hh idx0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [remSlot, countActive, w, hk]; try omega
    · have := i g; have c : ¬ (a0.idx = idx0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [remSlot, countActive, c] at *; omega
theorem List_length_remSlot_rm_hh  (idx0 : Nat) (l : List XaSlot) (e : XaSlot) (hn : (l.map (·.idx)).Nodup) (hm : e ∈ l) (hk : e.idx = idx0) : List.length  (remSlot idx0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := remSlot_rz_hh idx0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [remSlot, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.idx = idx0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [remSlot, List.length_cons, c] at *; omega
theorem remSlot_NoDupSlots_ri (idx0 : Nat) (l : List XaSlot) (hn : NoDupSlots l) (x : XaSlot) (h : x ∈ remSlot idx0 l) : x ∈ l ∧ x.idx ≠ idx0 := by
  rw [NoDupSlots_n_hh] at hn; exact (remSlot_rk_hh _ l hn x).1 h
theorem countActive_remSlot_NoDupSlots_rp_hh  (idx0 : Nat) (l : List XaSlot) (e : XaSlot) (hn : NoDupSlots l) (hm : e ∈ l) (hk : e.idx = idx0) : countActive  (remSlot idx0 l) + countActive  [e] = countActive  l := by
  rw [NoDupSlots_n_hh] at hn; exact countActive_remSlot_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countActive_remSlot_NoDupSlots_rp_hh => countActive  (remSlot idx0 l), e ∈ l
theorem List_length_remSlot_NoDupSlots_rp_hh  (idx0 : Nat) (l : List XaSlot) (e : XaSlot) (hn : NoDupSlots l) (hm : e ∈ l) (hk : e.idx = idx0) : List.length  (remSlot idx0 l) + List.length  [e] = List.length  l := by
  rw [NoDupSlots_n_hh] at hn; exact List_length_remSlot_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_remSlot_NoDupSlots_rp_hh => List.length  (remSlot idx0 l), e ∈ l
theorem countActive_remSlot_lx_hh  (idx0 : Nat) (l : List XaSlot) : countActive  (remSlot idx0 l) ≤ countActive  l := by
  induction l with
  | nil => simp [remSlot, countActive]
  | cons a0 t ih => simp only [remSlot, countActive]; (repeat' split) <;> simp_all [countActive] <;> omega
grind_pattern countActive_remSlot_lx_hh => countActive  (remSlot idx0 l)
theorem NoDupSlots_pw_hh (l : List XaSlot) : NoDupSlots l ↔ l.Pairwise (fun uu vv => uu.idx ≠ vv.idx) := by
  induction l with
  | nil => simp [NoDupSlots]
  | cons a t ih => first | (simp only [NoDupSlots, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupSlots]
    | cons c u =>
      simp only [NoDupSlots] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupSlots_sl_hh (l m : List XaSlot) (h : m.Sublist l) (h2 : NoDupSlots l) : NoDupSlots m := by
  rw [NoDupSlots_pw_hh] at *; exact h2.sublist h
theorem NoDupSlots_tail_sq (l : List XaSlot) (h : NoDupSlots l) : NoDupSlots l.tail := NoDupSlots_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupSlots_dropLast_sq (l : List XaSlot) (h : NoDupSlots l) : NoDupSlots l.dropLast := NoDupSlots_sl_hh _ _ (List.dropLast_sublist _) h
theorem remSlot_sb_hh (idx0 : Nat) (l : List XaSlot) : (remSlot idx0 l).Sublist l := by
  induction l with
  | nil => simp [remSlot]
  | cons a0 t ih => simp only [remSlot]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | exact List.Sublist.refl _
theorem NoDupSlots_remSlot_sq (idx0 : Nat) (l : List XaSlot) (h : NoDupSlots l) : NoDupSlots (remSlot idx0 l) := NoDupSlots_sl_hh _ _ (remSlot_sb_hh idx0 l) h
--auto
def act (e : XaEntry) : Nat := if e == .resident true then 1 else 0
theorem fm (i : Nat) (l : List XaSlot) (e : XaEntry) (h : findSlot i l = some e) : ∃ x ∈ l, x.entry = e ∧ x.idx = i := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [findSlot] at h; split at h
                   · rename_i z; cases h; exact ⟨a, by simp, rfl, by simpa using z⟩
                   · obtain ⟨x, m, p⟩ := ih h; exact ⟨x, List.mem_cons_of_mem _ m, p⟩
theorem fn (i : Nat) (l : List XaSlot) (h : ¬ (findSlot i l).isSome = true) : ∀ y ∈ l, i ≠ y.idx := by
  induction l with
  | nil => intro y m; cases m
  | cons a t ih => simp only [findSlot] at h; split at h
                   · exact (h rfl).elim
                   · rename_i z; intro y m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; exact fun e => z (by simp [e])
                     · exact ih h y m
theorem uc (i : Nat) (e o : XaEntry) (l : List XaSlot) (h : findSlot i l = some o) : countActive (updSlot i e l) + act o = countActive l + act e := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [findSlot] at h; simp only [updSlot]; split at h
                   · rename_i z; cases h; rw [if_pos z]; show act e + countActive t + act a.entry = act a.entry + countActive t + act e; omega
                   · rename_i z; rw [if_neg z]; have := ih h; show act a.entry + countActive (updSlot i e t) + act o = act a.entry + countActive t + act e; omega
theorem um (i : Nat) (e : XaEntry) (l : List XaSlot) (x : XaSlot) (m : x ∈ updSlot i e l) : x ∈ l ∨ x.entry = e := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [updSlot] at m; split at m <;> rcases List.mem_cons.1 m with m | m
                   · exact Or.inr (by rw [m])
                   · exact Or.inl (List.mem_cons_of_mem _ m)
                   · exact Or.inl (by rw [m]; simp)
                   · exact (ih m).imp (List.mem_cons_of_mem _) id
theorem r0 (i : Nat) (l : List XaSlot) (h : ∀ y ∈ l, i ≠ y.idx) : remSlot i l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [remSlot]; rw [if_neg (by simpa using fun e => h a (by simp) (Eq.symm e)), ih (fun y m => h y (List.mem_cons_of_mem _ m))]
theorem rc (i : Nat) (o : XaEntry) (l : List XaSlot) (n : NoDupSlots l) (h : findSlot i l = some o) : countActive (remSlot i l) + act o = countActive l := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [findSlot] at h; simp only [remSlot]; split at h
                   · rename_i z; cases h; rw [if_pos z]; have z : a.idx = i := by simpa using z
                     rw [r0 i t (fun y m => z ▸ n.1 y m)]; show countActive t + act a.entry = act a.entry + countActive t; omega
                   · rename_i z; rw [if_neg z]; have := ih n.2 h; show act a.entry + countActive (remSlot i t) + act o = act a.entry + countActive t; omega
theorem fu (i : Nat) (e o : XaEntry) (l : List XaSlot) (h : findSlot i l = some o) : findSlot i (updSlot i e l) = some e := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [findSlot] at h; simp only [updSlot]; split at h
                   · rename_i z; rw [if_pos z]; simp only [findSlot]; rw [if_pos z]
                   · rename_i z; rw [if_neg z]; simp only [findSlot]; rw [if_neg z]; exact ih h
theorem fj (i j : Nat) (e : XaEntry) (l : List XaSlot) (h : j ≠ i) : findSlot j (updSlot i e l) = findSlot j l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updSlot]; split
                   · rename_i z; have z : a.idx = i := by simpa using z
                     have y : ¬ (a.idx == j) = true := by simp only [beq_iff_eq]; omega
                     simp only [findSlot]; rw [if_neg y, if_neg y]
                   · simp only [findSlot, ih]
theorem ag (s : WsState) (h : ValidWs s) (i a : Nat) (e : findSlot i s.slots = some (.shadow a)) : a < s.nonresidentAge := by
  obtain ⟨x, m, p, _⟩ := fm _ _ _ e; exact h.2.2 x a m p
theorem a1 : act (.resident true) = 1 := rfl
theorem a2 : act (.resident false) = 0 := rfl
theorem a3 (a : Nat) : act (.shadow a) = 0 := rfl
--nohint act
--nohint fm
--nohint fn
--nohint uc
--nohint um
--nohint r0
--nohint rc
--nohint fu
--nohint fj
--nohint ag
--nohint a1
--nohint a2
--nohint a3

set_option maxHeartbeats 0 in
theorem step_ok (s : WsState) (op : WsOp) (h : ValidWs s) : ValidWs (stepWs s op) := by
  have hv0 := h
  simp only [ValidWs] at h
  cases op <;> (try simp only [stepWs]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidWs]); (repeat' apply And.intro)))
  · rename_i z; exact fn _ _ z
  · grind [findSlot, NoDupSlots, NoDupSlots_append, NoDupSlots_cat_idx, NoDupSlots_ap_id, NoDupSlots_tail_sq, NoDupSlots_dropLast_sq]
  · grind [findSlot, countActive, countActive_append, countActive_app_add]
  · grind [findSlot]
  · grind [findSlot, updSlot, NoDupSlots, NoDupSlots_append, updSlot_len_le, updSlot_len_eq, updSlot_key, NoDupSlots_updSlot_p, NoDupSlots_cat_idx, NoDupSlots_ap_id, NoDupSlots_updSlot_id, updSlot_yw, updSlot_NoDupSlots_yk, NoDupSlots_tail_sq, NoDupSlots_dropLast_sq]
  · rename_i e; have := uc _ (.resident true) _ _ e; have := h.2.1; rw [a1, a2] at *; omega
  · intro x a m e; rcases um _ _ _ _ m with m | m
    · exact Nat.lt_succ_of_lt (h.2.2 x a m e)
    · rw [m] at e; cases e
  · grind [findSlot, updSlot, NoDupSlots, NoDupSlots_append, updSlot_len_le, updSlot_len_eq, updSlot_key, NoDupSlots_updSlot_p, NoDupSlots_cat_idx, NoDupSlots_ap_id, NoDupSlots_updSlot_id, updSlot_yw, updSlot_NoDupSlots_yk, NoDupSlots_tail_sq, NoDupSlots_dropLast_sq]
  · rename_i e; have := uc _ (.resident false) _ _ e; have := h.2.1; rw [a1, a2] at *; omega
  · intro x a m e; rcases um _ _ _ _ m with m | m
    · exact Nat.lt_succ_of_lt (h.2.2 x a m e)
    · rw [m] at e; cases e
  · grind [findSlot, updSlot, NoDupSlots, NoDupSlots_append, updSlot_len_le, updSlot_len_eq, updSlot_key, NoDupSlots_updSlot_p, NoDupSlots_cat_idx, NoDupSlots_ap_id, NoDupSlots_updSlot_id, updSlot_yw, updSlot_NoDupSlots_yk, NoDupSlots_tail_sq, NoDupSlots_dropLast_sq]
  · rename_i e; have := uc _ (.shadow s.nonresidentAge) _ _ e; have := h.2.1; rw [a2, a3] at *; omega
  · intro x a m e; rcases um _ _ _ _ m with m | m
    · exact Nat.lt_succ_of_lt (h.2.2 x a m e)
    · rw [m] at e; cases e; exact Nat.lt_succ_self _
  · grind [findSlot, updSlot, NoDupSlots, NoDupSlots_append, updSlot_len_le, updSlot_len_eq, updSlot_key, NoDupSlots_updSlot_p, NoDupSlots_cat_idx, NoDupSlots_ap_id, NoDupSlots_updSlot_id, updSlot_yw, updSlot_NoDupSlots_yk, NoDupSlots_tail_sq, NoDupSlots_dropLast_sq]
  · rename_i e _; have := uc _ (.resident true) _ _ e; have := h.2.1; rw [a1, a3] at *; omega
  · intro x a m e; rcases um _ _ _ _ m with m | m
    · exact Nat.lt_succ_of_lt (h.2.2 x a m e)
    · rw [m] at e; cases e
  · grind [findSlot, updSlot, NoDupSlots, NoDupSlots_append, updSlot_len_le, updSlot_len_eq, updSlot_key, NoDupSlots_updSlot_p, NoDupSlots_cat_idx, NoDupSlots_ap_id, NoDupSlots_updSlot_id, updSlot_yw, updSlot_NoDupSlots_yk, NoDupSlots_tail_sq, NoDupSlots_dropLast_sq]
  · rename_i e _; have := uc _ (.resident false) _ _ e; have := h.2.1; rw [a2, a3] at *; omega
  · intro x a m e; rcases um _ _ _ _ m with m | m
    · exact h.2.2 x a m e
    · rw [m] at e; cases e
  · grind [findSlot, remSlot, NoDupSlots, remSlot_mem, NoDupSlots_remSlot, remSlot_ne, NoDupSlots_append, NoDupSlots_cat_idx, remSlot_gm, remSlot_gi, remSlot_idn, NoDupSlots_ap_id, NoDupSlots_remSlot_id, remSlot_NoDupSlots_ri, NoDupSlots_tail_sq, NoDupSlots_dropLast_sq, NoDupSlots_remSlot_sq]
  · rename_i e; have := rc _ _ _ h.1 e; have := h.2.1; rw [a3] at *; omega
  · grind [findSlot, remSlot, remSlot_mem, remSlot_gm, remSlot_gi, remSlot_idn]
theorem run_ok (ops : List WsOp) : ∀ s, ValidWs s → ValidWs (runWs s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidWs (initWs ) := by
  first | (simp [ValidWs, initWs, findSlot, updSlot, remSlot, countActive, NoDupSlots, remSlot_mem, NoDupSlots_remSlot, remSlot_ne, countActive_append, NoDupSlots_append, updSlot_len_le, updSlot_len_eq, updSlot_key, NoDupSlots_updSlot_p, NoDupSlots_cat_idx, remSlot_gm, remSlot_gi, countActive_app_add, remSlot_idn, NoDupSlots_ap_id, NoDupSlots_updSlot_id, NoDupSlots_remSlot_id, updSlot_yw, updSlot_NoDupSlots_yk, remSlot_NoDupSlots_ri, NoDupSlots_tail_sq, NoDupSlots_dropLast_sq, NoDupSlots_remSlot_sq]; done) | grind [ValidWs, initWs, findSlot, updSlot, remSlot, countActive, NoDupSlots, remSlot_mem, NoDupSlots_remSlot, remSlot_ne, countActive_append, NoDupSlots_append, updSlot_len_le, updSlot_len_eq, updSlot_key, NoDupSlots_updSlot_p, NoDupSlots_cat_idx, remSlot_gm, remSlot_gi, countActive_app_add, remSlot_idn, NoDupSlots_ap_id, NoDupSlots_updSlot_id, NoDupSlots_remSlot_id, updSlot_yw, updSlot_NoDupSlots_yk, remSlot_NoDupSlots_ri, NoDupSlots_tail_sq, NoDupSlots_dropLast_sq, NoDupSlots_remSlot_sq] | (simp [ValidWs, initWs, findSlot, updSlot, remSlot, countActive, NoDupSlots, remSlot_mem, NoDupSlots_remSlot, remSlot_ne, countActive_append, NoDupSlots_append, updSlot_len_le, updSlot_len_eq, updSlot_key, NoDupSlots_updSlot_p, NoDupSlots_cat_idx, remSlot_gm, remSlot_gi, countActive_app_add, remSlot_idn, NoDupSlots_ap_id, NoDupSlots_updSlot_id, NoDupSlots_remSlot_id, updSlot_yw, updSlot_NoDupSlots_yk, remSlot_NoDupSlots_ri, NoDupSlots_tail_sq, NoDupSlots_dropLast_sq, NoDupSlots_remSlot_sq]; omega)
theorem reach_ok  (ops : List WsOp) : ValidWs (runWs (initWs ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runWs (initWs ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidWs, initWs, findSlot, updSlot, remSlot, countActive, NoDupSlots, remSlot_mem, NoDupSlots_remSlot, remSlot_ne, countActive_append, NoDupSlots_append, updSlot_len_le, updSlot_len_eq, updSlot_key, NoDupSlots_updSlot_p, NoDupSlots_cat_idx, remSlot_gm, remSlot_gi, countActive_app_add, remSlot_idn, NoDupSlots_ap_id, NoDupSlots_updSlot_id, NoDupSlots_remSlot_id, updSlot_yw, updSlot_NoDupSlots_yk, remSlot_NoDupSlots_ri, NoDupSlots_tail_sq, NoDupSlots_dropLast_sq, NoDupSlots_remSlot_sq]; done) | grind [ValidWs, initWs, findSlot, updSlot, remSlot, countActive, NoDupSlots, remSlot_mem, NoDupSlots_remSlot, remSlot_ne, countActive_append, NoDupSlots_append, updSlot_len_le, updSlot_len_eq, updSlot_key, NoDupSlots_updSlot_p, NoDupSlots_cat_idx, remSlot_gm, remSlot_gi, countActive_app_add, remSlot_idn, NoDupSlots_ap_id, NoDupSlots_updSlot_id, NoDupSlots_remSlot_id, updSlot_yw, updSlot_NoDupSlots_yk, remSlot_NoDupSlots_ri, NoDupSlots_tail_sq, NoDupSlots_dropLast_sq, NoDupSlots_remSlot_sq] | (simp [ValidWs, initWs, findSlot, updSlot, remSlot, countActive, NoDupSlots, remSlot_mem, NoDupSlots_remSlot, remSlot_ne, countActive_append, NoDupSlots_append, updSlot_len_le, updSlot_len_eq, updSlot_key, NoDupSlots_updSlot_p, NoDupSlots_cat_idx, remSlot_gm, remSlot_gi, countActive_app_add, remSlot_idn, NoDupSlots_ap_id, NoDupSlots_updSlot_id, NoDupSlots_remSlot_id, updSlot_yw, updSlot_NoDupSlots_yk, remSlot_NoDupSlots_ri, NoDupSlots_tail_sq, NoDupSlots_dropLast_sq, NoDupSlots_remSlot_sq]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWs]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findSlot, updSlot, remSlot, countActive, NoDupSlots, remSlot_mem, NoDupSlots_remSlot, remSlot_ne, countActive_append, NoDupSlots_append, updSlot_len_le, updSlot_len_eq, updSlot_key, NoDupSlots_updSlot_p, NoDupSlots_cat_idx, remSlot_gm, remSlot_gi, countActive_app_add, remSlot_idn, NoDupSlots_ap_id, NoDupSlots_updSlot_id, NoDupSlots_remSlot_id, updSlot_yw, updSlot_NoDupSlots_yk, remSlot_NoDupSlots_ri, NoDupSlots_tail_sq, NoDupSlots_dropLast_sq, NoDupSlots_remSlot_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWs]) <;> (repeat' split) <;> first | rfl | grind [findSlot, updSlot, remSlot, countActive, NoDupSlots, remSlot_mem, NoDupSlots_remSlot, remSlot_ne, countActive_append, NoDupSlots_append, updSlot_len_le, updSlot_len_eq, updSlot_key, NoDupSlots_updSlot_p, NoDupSlots_cat_idx, remSlot_gm, remSlot_gi, countActive_app_add, remSlot_idn, NoDupSlots_ap_id, NoDupSlots_updSlot_id, NoDupSlots_remSlot_id, updSlot_yw, updSlot_NoDupSlots_yk, remSlot_NoDupSlots_ri, NoDupSlots_tail_sq, NoDupSlots_dropLast_sq, NoDupSlots_remSlot_sq]))
  · rename_i s i h e; simp only [stepWs, e]; exact fu _ _ _ _ e
  · (simp_all [findSlot, updSlot, remSlot, countActive, initWs, stepWs, runWs, NoDupSlots, ValidWs, wsWitnessTrace, remSlot_mem, NoDupSlots_remSlot, remSlot_ne, countActive_append, NoDupSlots_append, updSlot_len_le, updSlot_len_eq, updSlot_key, NoDupSlots_updSlot_p, NoDupSlots_cat_idx, remSlot_gm, remSlot_gi, countActive_app_add, remSlot_idn, NoDupSlots_ap_id, NoDupSlots_updSlot_id, NoDupSlots_remSlot_id, updSlot_yw, updSlot_NoDupSlots_yk, remSlot_NoDupSlots_ri, NoDupSlots_tail_sq, NoDupSlots_dropLast_sq, NoDupSlots_remSlot_sq]; done)
  · (simp_all [findSlot, updSlot, remSlot, countActive, initWs, stepWs, runWs, NoDupSlots, ValidWs, wsWitnessTrace, remSlot_mem, NoDupSlots_remSlot, remSlot_ne, countActive_append, NoDupSlots_append, updSlot_len_le, updSlot_len_eq, updSlot_key, NoDupSlots_updSlot_p, NoDupSlots_cat_idx, remSlot_gm, remSlot_gi, countActive_app_add, remSlot_idn, NoDupSlots_ap_id, NoDupSlots_updSlot_id, NoDupSlots_remSlot_id, updSlot_yw, updSlot_NoDupSlots_yk, remSlot_NoDupSlots_ri, NoDupSlots_tail_sq, NoDupSlots_dropLast_sq, NoDupSlots_remSlot_sq]; done)
  · rename_i s i h e j n; simp only [stepWs, e]; exact fj _ _ _ _ n
  · rename_i s i a h e; exact Nat.sub_pos_of_lt (ag s h i a e)
  · rename_i s i a h e l; simp only [stepWs, e, if_pos l]; exact fu _ _ _ _ e
  · (simp_all [findSlot, updSlot, remSlot, countActive, initWs, stepWs, runWs, NoDupSlots, ValidWs, wsWitnessTrace, remSlot_mem, NoDupSlots_remSlot, remSlot_ne, countActive_append, NoDupSlots_append, updSlot_len_le, updSlot_len_eq, updSlot_key, NoDupSlots_updSlot_p, NoDupSlots_cat_idx, remSlot_gm, remSlot_gi, countActive_app_add, remSlot_idn, NoDupSlots_ap_id, NoDupSlots_updSlot_id, NoDupSlots_remSlot_id, updSlot_yw, updSlot_NoDupSlots_yk, remSlot_NoDupSlots_ri, NoDupSlots_tail_sq, NoDupSlots_dropLast_sq, NoDupSlots_remSlot_sq]; done)
  · (simp_all [findSlot, updSlot, remSlot, countActive, initWs, stepWs, runWs, NoDupSlots, ValidWs, wsWitnessTrace, remSlot_mem, NoDupSlots_remSlot, remSlot_ne, countActive_append, NoDupSlots_append, updSlot_len_le, updSlot_len_eq, updSlot_key, NoDupSlots_updSlot_p, NoDupSlots_cat_idx, remSlot_gm, remSlot_gi, countActive_app_add, remSlot_idn, NoDupSlots_ap_id, NoDupSlots_updSlot_id, NoDupSlots_remSlot_id, updSlot_yw, updSlot_NoDupSlots_yk, remSlot_NoDupSlots_ri, NoDupSlots_tail_sq, NoDupSlots_dropLast_sq, NoDupSlots_remSlot_sq]; done)
  · rename_i s i a h e l; simp only [stepWs, e, if_neg (Nat.not_le_of_lt l)]; exact fu _ _ _ _ e
  · grind [ValidWs, stepWs, findSlot, updSlot, remSlot, countActive, NoDupSlots, remSlot_mem, NoDupSlots_remSlot, remSlot_ne, countActive_append, NoDupSlots_append, updSlot_len_le, updSlot_len_eq, updSlot_key, NoDupSlots_updSlot_p, NoDupSlots_cat_idx, remSlot_gm, remSlot_gi, countActive_app_add, remSlot_idn, NoDupSlots_ap_id, NoDupSlots_updSlot_id, NoDupSlots_remSlot_id, updSlot_yw, updSlot_NoDupSlots_yk, remSlot_NoDupSlots_ri, NoDupSlots_tail_sq, NoDupSlots_dropLast_sq, NoDupSlots_remSlot_sq]
  · grind [ValidWs, stepWs, findSlot, updSlot, remSlot, countActive, NoDupSlots, remSlot_mem, NoDupSlots_remSlot, remSlot_ne, countActive_append, NoDupSlots_append, updSlot_len_le, updSlot_len_eq, updSlot_key, NoDupSlots_updSlot_p, NoDupSlots_cat_idx, remSlot_gm, remSlot_gi, countActive_app_add, remSlot_idn, NoDupSlots_ap_id, NoDupSlots_updSlot_id, NoDupSlots_remSlot_id, updSlot_yw, updSlot_NoDupSlots_yk, remSlot_NoDupSlots_ri, NoDupSlots_tail_sq, NoDupSlots_dropLast_sq, NoDupSlots_remSlot_sq]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
