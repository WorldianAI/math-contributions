/-
  AutoPrize (autoprize.org), problem linux-alarmtimer-earliest-suspend-margin
  Accepted 2026-12-31, proof id 61172, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getAlarm_mem (k : Nat) (l : List AlarmTimer) (e : AlarmTimer) (h : getAlarm k l = some e) : e ∈ l ∧ e.aid = k := by
  induction l <;> first | grind [getAlarm] | grind (splits := 20) [getAlarm, Option.isSome]
theorem getAlarm_none (k : Nat) (l : List AlarmTimer) (h : getAlarm k l = none) : ∀ e ∈ l, e.aid ≠ k := by
  induction l <;> first | grind [getAlarm] | grind (splits := 20) [getAlarm, Option.isSome]
theorem getAlarm_isNone (k : Nat) (l : List AlarmTimer) (h : (getAlarm k l).isSome = false) : getAlarm k l = none := by
  induction l <;> first | grind [getAlarm, Option.isSome] | grind (splits := 20) [getAlarm, Option.isSome, Option.isSome]
theorem removeAlarm_len (k : Nat) (l : List AlarmTimer) (e : AlarmTimer) (h : getAlarm k l = some e) : (removeAlarm k l).length + 1 = l.length := by
  induction l <;> first | grind [getAlarm, removeAlarm] | grind (splits := 20) [getAlarm, removeAlarm, Option.isSome]
theorem removeAlarm_mem (k : Nat) (l : List AlarmTimer) (x : AlarmTimer) (h : x ∈ removeAlarm k l) : x ∈ l := by
  induction l <;> first | grind [removeAlarm] | grind (splits := 20) [removeAlarm, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem insertSorted_ins_len (a : AlarmTimer) (l : List AlarmTimer) : (insertSorted a l).length = l.length + 1 := by
  induction l <;> first | grind [insertSorted] | grind (splits := 20) [insertSorted, Option.isSome]
theorem insertSorted_ins (a : AlarmTimer) (l : List AlarmTimer) (x : AlarmTimer) : x ∈ insertSorted a l ↔ x = a ∨ x ∈ l := by
  induction l <;> first | grind [insertSorted] | grind (splits := 20) [insertSorted, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getAlarm_gs (aid : Nat) (l : List AlarmTimer) (x : AlarmTimer) (h : getAlarm aid l = some x) : x ∈ l ∧ (x.aid == aid) := by
  induction l <;> first | grind [getAlarm] | grind (splits := 20) [getAlarm, Option.isSome]
theorem getAlarm_gn (aid : Nat) (l : List AlarmTimer) (h : getAlarm aid l = none) : ∀ x ∈ l, ¬(x.aid == aid) := by
  induction l <;> first | grind [getAlarm] | grind (splits := 20) [getAlarm, Option.isSome]
theorem removeAlarm_gm (aid : Nat) (l : List AlarmTimer) (x : AlarmTimer) (h : x ∈ removeAlarm aid l) : x ∈ l := by
  induction l <;> first | grind [removeAlarm] | grind (splits := 20) [removeAlarm, Option.isSome]
theorem removeAlarm_gk (aid : Nat) (l : List AlarmTimer) (x : AlarmTimer) (h : x ∈ l) (hc : ¬(x.aid == aid)) : x ∈ removeAlarm aid l := by
  induction l <;> first | grind [removeAlarm] | grind (splits := 20) [removeAlarm, Option.isSome]
theorem removeAlarm_getAlarm_gl (aid : Nat) (l : List AlarmTimer) (h : (getAlarm aid l).isSome = true) : (removeAlarm aid l).length + 1 = l.length := by
  induction l <;> first | grind [removeAlarm, getAlarm, Option.isSome] | grind (splits := 20) [removeAlarm, getAlarm, Option.isSome, Option.isSome]
theorem SortedByExpiry_so (a : AlarmTimer) (l : List AlarmTimer) : SortedByExpiry (a :: l) ↔ (∀ x ∈ l, a.expiresNs ≤ x.expiresNs) ∧ SortedByExpiry l := by
  induction l generalizing a <;> first | grind [SortedByExpiry] | grind (splits := 20) [SortedByExpiry, Option.isSome]
theorem SortedByExpiry_st (a : AlarmTimer) (l : List AlarmTimer) (h : SortedByExpiry (a :: l)) : SortedByExpiry l := by
  induction l <;> first | grind [SortedByExpiry] | grind (splits := 20) [SortedByExpiry, Option.isSome]
theorem SortedByExpiry_sa (b : AlarmTimer) (l : List AlarmTimer) (h : SortedByExpiry l) (h2 : ∀ x ∈ l, x.expiresNs ≤ b.expiresNs) : SortedByExpiry (l ++ [b]) := by
  induction l <;> first | grind [SortedByExpiry, SortedByExpiry_so] | grind (splits := 20) [SortedByExpiry, SortedByExpiry_so, Option.isSome]
theorem insertSorted_mem (r x : AlarmTimer) (l : List AlarmTimer) (h : x ∈ insertSorted r l) : x = r ∨ x ∈ l := by
  induction l <;> first | grind [insertSorted] | grind (splits := 20) [insertSorted, Option.isSome]
theorem insertSorted_SortedByExpiry_si (r : AlarmTimer) (l : List AlarmTimer) (h : SortedByExpiry l) : SortedByExpiry (insertSorted r l) := by
  induction l <;> first | grind [insertSorted, SortedByExpiry, SortedByExpiry_so, insertSorted_mem] | grind (splits := 20) [insertSorted, SortedByExpiry, SortedByExpiry_so, insertSorted_mem, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_aid_ap_id (a : AlarmTimer) (l : List AlarmTimer) (h : NoDupNat (l.map (·.aid))) (h2 : ∀ x ∈ l, x.aid ≠ a.aid) : NoDupNat ((l ++ [a]).map (·.aid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeAlarm_aid_s_hh (aid : Nat) (l : List AlarmTimer) : ((removeAlarm aid l).map (·.aid)).Sublist (l.map (·.aid)) := by
  induction l with
  | nil => simp [removeAlarm]
  | cons a0 t ih =>
    simp only [removeAlarm, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_aid_removeAlarm_id (aid : Nat) (l : List AlarmTimer) (h : NoDupNat (l.map (·.aid))) : NoDupNat ((removeAlarm aid l).map (·.aid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (removeAlarm_aid_s_hh aid l)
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
theorem NoDupNat_AlarmTimer_aid_uq_hh (l : List AlarmTimer) (hn : NoDupNat (l.map (·.aid))) (x y : AlarmTimer) (hx : x ∈ l) (hy : y ∈ l) (e : x.aid = y.aid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_AlarmTimer_aid_ax_hh (l : List AlarmTimer) (a : AlarmTimer) (hn : NoDupNat (l.map (·.aid))) (h : ∀ y ∈ l, y.aid ≠ a.aid) : NoDupNat ((l ++ [a]).map (·.aid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem getAlarm_pk_hh (aid0 : Nat) (l : List AlarmTimer) (e : AlarmTimer) (h : getAlarm aid0 l = some e) : e ∈ l ∧ (e.aid == aid0) := by
  induction l generalizing e with
  | nil => simp [getAlarm] at h
  | cons a0 t ih => first | grind [getAlarm] | (simp only [getAlarm] at h; (repeat' split at h) <;> grind)
grind_pattern getAlarm_pk_hh => getAlarm aid0 l, some e
theorem getAlarm_pk (aid0 : Nat) (l : List AlarmTimer) (e : AlarmTimer) (h : getAlarm aid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getAlarm] at h
  | cons a0 t ih => first | grind [getAlarm] | (simp only [getAlarm] at h; (repeat' split at h) <;> grind)
theorem removeAlarm_rz_hh (aid0 : Nat) (l : List AlarmTimer) (h : ∀ y ∈ l, y.aid ≠ aid0) : removeAlarm aid0 l = l := by
  induction l with
  | nil => simp [removeAlarm]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeAlarm, *]
theorem removeAlarm_rk_hh (aid0 : Nat) (l : List AlarmTimer) (hn : (l.map (·.aid)).Nodup) (x : AlarmTimer) : x ∈ removeAlarm aid0 l ↔ x ∈ l ∧ x.aid ≠ aid0 := by
  induction l with
  | nil => simp [removeAlarm]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeAlarm_rz_hh aid0 t; have hm : ∀ y ∈ t, y.aid ≠ a0.aid := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.aid = aid0
    · have w := hz (by rw [← c]; exact hm); simp [removeAlarm, c, w]; grind
    · simp [removeAlarm, c, i]; grind
theorem List_length_removeAlarm_rm_hh  (aid0 : Nat) (l : List AlarmTimer) (e : AlarmTimer) (hn : (l.map (·.aid)).Nodup) (hm : e ∈ l) (hk : e.aid = aid0) : List.length  (removeAlarm aid0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeAlarm_rz_hh aid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeAlarm, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.aid = aid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeAlarm, List.length_cons, c] at *; omega
theorem removeAlarm_NoDupNat_ri (aid0 : Nat) (l : List AlarmTimer) (hn : NoDupNat (l.map (·.aid))) (x : AlarmTimer) (h : x ∈ removeAlarm aid0 l) : x ∈ l ∧ x.aid ≠ aid0 := by
  rw [NoDupNat_n_hh] at hn; exact (removeAlarm_rk_hh _ l hn x).1 h
theorem List_length_removeAlarm_NoDupNat_rp_hh  (aid0 : Nat) (l : List AlarmTimer) (e : AlarmTimer) (hn : NoDupNat (l.map (·.aid))) (hm : e ∈ l) (hk : e.aid = aid0) : List.length  (removeAlarm aid0 l) + List.length  [e] = List.length  l := by
  rw [NoDupNat_n_hh] at hn; exact List_length_removeAlarm_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeAlarm_NoDupNat_rp_hh => List.length  (removeAlarm aid0 l), e ∈ l
theorem insertSorted_ip_hh (a0 : AlarmTimer) (l : List AlarmTimer) : (insertSorted a0 l).Perm (a0 :: l) := by
  induction l with
  | nil => simp [insertSorted]
  | cons a0 t ih => simp only [insertSorted]; split <;> first | exact List.Perm.refl _ | exact (ih.cons a0).trans (List.Perm.swap _ _ _)
theorem insertSorted_im_hh (a0 : AlarmTimer) (l : List AlarmTimer) (x : AlarmTimer) : x ∈ insertSorted a0 l ↔ x = a0 ∨ x ∈ l := by
  rw [(insertSorted_ip_hh a0 l).mem_iff, List.mem_cons]
grind_pattern insertSorted_im_hh => x ∈ insertSorted a0 l
theorem insertSorted_il_hh (a0 : AlarmTimer) (l : List AlarmTimer) : (insertSorted a0 l).length = l.length + 1 := by
  rw [(insertSorted_ip_hh a0 l).length_eq, List.length_cons]
grind_pattern insertSorted_il_hh => (insertSorted a0 l).length
theorem NoDupNat_insertSorted_aid_in (a0 : AlarmTimer) (l : List AlarmTimer) (hn : NoDupNat (l.map (·.aid))) (h : ∀ y ∈ l, y.aid ≠ a0.aid) : NoDupNat ((insertSorted a0 l).map (·.aid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; refine ((insertSorted_ip_hh a0 l).map (·.aid)).nodup_iff.2 ?_; rw [List.map_cons, List.nodup_cons]; exact ⟨by simpa using h, hn⟩
theorem SortedByExpiry_pw_hh (l : List AlarmTimer) : SortedByExpiry l ↔ l.Pairwise (fun uu vv => uu.expiresNs ≤ vv.expiresNs) := by
  induction l with
  | nil => simp [SortedByExpiry]
  | cons a t ih => first | (simp only [SortedByExpiry, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [SortedByExpiry]
    | cons c u =>
      simp only [SortedByExpiry] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem SortedByExpiry_sl_hh (l m : List AlarmTimer) (h : m.Sublist l) (h2 : SortedByExpiry l) : SortedByExpiry m := by
  rw [SortedByExpiry_pw_hh] at *; exact h2.sublist h
theorem SortedByExpiry_tail_sq (l : List AlarmTimer) (h : SortedByExpiry l) : SortedByExpiry l.tail := SortedByExpiry_sl_hh _ _ (List.tail_sublist _) h
theorem SortedByExpiry_dropLast_sq (l : List AlarmTimer) (h : SortedByExpiry l) : SortedByExpiry l.dropLast := SortedByExpiry_sl_hh _ _ (List.dropLast_sublist _) h
theorem removeAlarm_sb_hh (aid0 : Nat) (l : List AlarmTimer) : (removeAlarm aid0 l).Sublist l := by
  induction l with
  | nil => simp [removeAlarm]
  | cons a0 t ih => simp only [removeAlarm]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | exact List.Sublist.refl _
theorem SortedByExpiry_removeAlarm_sq (aid0 : Nat) (l : List AlarmTimer) (h : SortedByExpiry l) : SortedByExpiry (removeAlarm aid0 l) := SortedByExpiry_sl_hh _ _ (removeAlarm_sb_hh aid0 l) h
--auto
theorem nd (l : List Nat) : NoDupNat l ↔ l.Pairwise (· ≠ ·) := by
  induction l with
  | nil => exact ⟨fun _ => List.Pairwise.nil, fun _ => trivial⟩
  | cons a r ih => exact ⟨fun h => List.Pairwise.cons (fun x m e => h.1 (by rw [e]; exact m)) (ih.1 h.2), fun h => by cases h with | cons a b => exact ⟨fun m => a _ m rfl, ih.2 b⟩⟩
theorem na (l : List Nat) (k : Nat) (h : NoDupNat l) (g : k ∉ l) : NoDupNat (l ++ [k]) :=
  (nd _).2 (List.pairwise_append.2 ⟨(nd _).1 h, List.pairwise_singleton _ _, fun a m b n e => g (by rw [← List.mem_singleton.1 n, ← e]; exact m)⟩)
theorem ns (l r : List Nat) (h : NoDupNat l) (g : r.Sublist l) : NoDupNat r := (nd _).2 (((nd _).1 h).sublist g)
theorem oi {α : Type} (o : Option α) (h : o.isSome = false) : o = none := by
  cases o with
  | none => rfl
  | some x => cases h
theorem gn (i : Nat) (l : List AlarmTimer) (h : getAlarm i l = none) : ∀ r ∈ l, r.aid ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getAlarm] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List AlarmTimer) (h : getAlarm i l = none) : i ∉ l.map (·.aid) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem rs (i : Nat) (l : List AlarmTimer) : (removeAlarm i l).Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a t ih => simp only [removeAlarm]; split
                   · exact List.sublist_cons_self _ _
                   · exact ih.cons₂ _
theorem ss (l : List AlarmTimer) : SortedByExpiry l ↔ l.Pairwise (fun a b => a.expiresNs ≤ b.expiresNs) := by
  induction l with
  | nil => exact ⟨fun _ => List.Pairwise.nil, fun _ => trivial⟩
  | cons a r ih =>
    cases r with
    | nil => exact ⟨fun _ => List.pairwise_singleton _ _, fun _ => trivial⟩
    | cons b t =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have q := ih.1 h.2; refine List.pairwise_cons.2 ⟨fun x m => ?_, q⟩; rcases List.mem_cons.1 m with m | m
        · rw [m]; exact h.1
        · exact Nat.le_trans h.1 ((List.pairwise_cons.1 q).1 x m)
      · have q := List.pairwise_cons.1 h; exact ⟨q.1 b (by simp), ih.2 q.2⟩
theorem pm (a : AlarmTimer) (l : List AlarmTimer) : (insertSorted a l).Perm (a :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons b t ih => simp only [insertSorted]; split
                   · exact List.Perm.refl _
                   · exact (ih.cons b).trans (List.Perm.swap _ _ _)
theorem ip (a : AlarmTimer) (l : List AlarmTimer) (h : l.Pairwise (fun a b => a.expiresNs ≤ b.expiresNs)) : (insertSorted a l).Pairwise (fun a b => a.expiresNs ≤ b.expiresNs) := by
  induction l with
  | nil => exact List.pairwise_singleton _ _
  | cons b t ih =>
    have q := List.pairwise_cons.1 h; simp only [insertSorted]; split
    · rename_i z; refine List.pairwise_cons.2 ⟨fun x m => ?_, h⟩; rcases List.mem_cons.1 m with m | m
      · rw [m]; exact z
      · exact Nat.le_trans z (q.1 x m)
    · rename_i z; refine List.pairwise_cons.2 ⟨fun x m => ?_, ih q.2⟩; rcases List.mem_cons.1 ((pm a t).mem_iff.1 m) with m | m
      · rw [m]; omega
      · exact q.1 x m
theorem fl (s : AlarmState) (n : Nat) (h : ValidAlarm s) : NoDupNat ((s.armed.filter (fun a => decide (n < a.expiresNs))).map (·.aid)) ∧ SortedByExpiry (s.armed.filter (fun a => decide (n < a.expiresNs))) ∧ ∀ a ∈ s.armed.filter (fun a => decide (n < a.expiresNs)), n < a.expiresNs :=
  ⟨ns _ _ h.2.1 (List.filter_sublist.map _), (ss _).2 (((ss _).1 h.2.2.1).sublist List.filter_sublist), fun a m => by simpa using (List.mem_filter.1 m).2⟩
theorem step_ok (s : AlarmState) (o : AlarmOp) (h : ValidAlarm s) : ValidAlarm (stepAlarm s o) := by
  have ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases o with
  | armAlarm i e =>
    simp only [stepAlarm]; split
    · exact h
    · rename_i y; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, decide_eq_false_iff_not] at y; have g := gk _ _ (oi _ y.1.2)
      refine ⟨h1, ?_, (ss _).2 (ip _ _ ((ss _).1 h3)), fun a m => ?_, h5, fun k => by dsimp only at k; rw [y.1.1] at k; cases k⟩
      · dsimp only; exact (nd _).2 ((((pm _ _).map _).pairwise_iff (fun h => Ne.symm h)).2 ((nd _).1 ⟨g, h2⟩))
      · rcases List.mem_cons.1 ((pm _ _).mem_iff.1 m) with m | m
        · rw [m]; dsimp only; omega
        · exact h4 a m
  | cancelAlarm i =>
    simp only [stepAlarm]; split
    · exact h
    · rename_i y; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at y; have q := rs i s.armed
      exact ⟨h1, ns _ _ h2 (q.map _), (ss _).2 (((ss _).1 h3).sublist q), fun a m => h4 a (q.subset m), h5, fun k => by dsimp only at k; rw [y.1] at k; cases k⟩
  | advanceTime d =>
    simp only [stepAlarm]; split
    · exact h
    · rename_i y; obtain ⟨a, b, c⟩ := fl s (s.nowNs + d) h; exact ⟨h1, a, b, c, h5, fun k => absurd k y⟩
  | trySuspend =>
    simp only [stepAlarm]; split
    · exact h
    · rename_i y; split
      · rename_i e; exact ⟨h1, h2, h3, h4, fun k => (by cases k), fun _ => by dsimp only; rw [e]⟩
      · rename_i f r e; split
        · exact h
        · refine ⟨h1, h2, h3, h4, fun k => (by cases k), fun _ => ?_⟩; dsimp only; rw [e]; exact ⟨rfl, by omega⟩
  | resumeFromRtc =>
    simp only [stepAlarm]; split
    · exact h
    · obtain ⟨a, b, c⟩ := fl s (match s.rtcWakeupNs with | none => s.nowNs | some w => if w > s.nowNs then w else s.nowNs) h
      exact ⟨h1, a, b, c, fun _ => rfl, fun k => (by cases k)⟩
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint gn
--nohint gk
--nohint rs
--nohint ss
--nohint pm
--nohint ip
--nohint fl



theorem run_ok (ops : List AlarmOp) : ∀ s, ValidAlarm s → ValidAlarm (runAlarm s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidAlarm, initAlarm, NoDupNat, SortedByExpiry, getAlarm, removeAlarm, insertSorted, rejAlarm, getAlarm_mem, getAlarm_none, getAlarm_isNone, removeAlarm_len, removeAlarm_mem, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, removeAlarm_gm, removeAlarm_gk, removeAlarm_getAlarm_gl, SortedByExpiry_so, SortedByExpiry_st, SortedByExpiry_sa, insertSorted_mem, insertSorted_SortedByExpiry_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_aid_ap_id, NoDupNat_aid_removeAlarm_id, getAlarm_pk, removeAlarm_NoDupNat_ri, NoDupNat_insertSorted_aid_in, SortedByExpiry_tail_sq, SortedByExpiry_dropLast_sq, SortedByExpiry_removeAlarm_sq]; done) | grind [ValidAlarm, initAlarm, NoDupNat, SortedByExpiry, getAlarm, removeAlarm, insertSorted, rejAlarm, getAlarm_mem, getAlarm_none, getAlarm_isNone, removeAlarm_len, removeAlarm_mem, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, removeAlarm_gm, removeAlarm_gk, removeAlarm_getAlarm_gl, SortedByExpiry_so, SortedByExpiry_st, SortedByExpiry_sa, insertSorted_mem, insertSorted_SortedByExpiry_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_aid_ap_id, NoDupNat_aid_removeAlarm_id, getAlarm_pk, removeAlarm_NoDupNat_ri, NoDupNat_insertSorted_aid_in, SortedByExpiry_tail_sq, SortedByExpiry_dropLast_sq, SortedByExpiry_removeAlarm_sq] | (simp [ValidAlarm, initAlarm, NoDupNat, SortedByExpiry, getAlarm, removeAlarm, insertSorted, rejAlarm, getAlarm_mem, getAlarm_none, getAlarm_isNone, removeAlarm_len, removeAlarm_mem, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, removeAlarm_gm, removeAlarm_gk, removeAlarm_getAlarm_gl, SortedByExpiry_so, SortedByExpiry_st, SortedByExpiry_sa, insertSorted_mem, insertSorted_SortedByExpiry_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_aid_ap_id, NoDupNat_aid_removeAlarm_id, getAlarm_pk, removeAlarm_NoDupNat_ri, NoDupNat_insertSorted_aid_in, SortedByExpiry_tail_sq, SortedByExpiry_dropLast_sq, SortedByExpiry_removeAlarm_sq]; omega))
  · grind [ValidAlarm, stepAlarm, NoDupNat, SortedByExpiry, getAlarm, removeAlarm, insertSorted, rejAlarm, getAlarm_mem, getAlarm_none, getAlarm_isNone, removeAlarm_len, removeAlarm_mem, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, removeAlarm_gm, removeAlarm_gk, removeAlarm_getAlarm_gl, SortedByExpiry_so, SortedByExpiry_st, SortedByExpiry_sa, insertSorted_mem, insertSorted_SortedByExpiry_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_aid_ap_id, NoDupNat_aid_removeAlarm_id, getAlarm_pk, removeAlarm_NoDupNat_ri, NoDupNat_insertSorted_aid_in, SortedByExpiry_tail_sq, SortedByExpiry_dropLast_sq, SortedByExpiry_removeAlarm_sq]
  · grind [ValidAlarm, stepAlarm, NoDupNat, SortedByExpiry, getAlarm, removeAlarm, insertSorted, rejAlarm, getAlarm_mem, getAlarm_none, getAlarm_isNone, removeAlarm_len, removeAlarm_mem, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, removeAlarm_gm, removeAlarm_gk, removeAlarm_getAlarm_gl, SortedByExpiry_so, SortedByExpiry_st, SortedByExpiry_sa, insertSorted_mem, insertSorted_SortedByExpiry_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_aid_ap_id, NoDupNat_aid_removeAlarm_id, getAlarm_pk, removeAlarm_NoDupNat_ri, NoDupNat_insertSorted_aid_in, SortedByExpiry_tail_sq, SortedByExpiry_dropLast_sq, SortedByExpiry_removeAlarm_sq]
  · grind [ValidAlarm, stepAlarm, NoDupNat, SortedByExpiry, getAlarm, removeAlarm, insertSorted, rejAlarm, getAlarm_mem, getAlarm_none, getAlarm_isNone, removeAlarm_len, removeAlarm_mem, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, removeAlarm_gm, removeAlarm_gk, removeAlarm_getAlarm_gl, SortedByExpiry_so, SortedByExpiry_st, SortedByExpiry_sa, insertSorted_mem, insertSorted_SortedByExpiry_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_aid_ap_id, NoDupNat_aid_removeAlarm_id, getAlarm_pk, removeAlarm_NoDupNat_ri, NoDupNat_insertSorted_aid_in, SortedByExpiry_tail_sq, SortedByExpiry_dropLast_sq, SortedByExpiry_removeAlarm_sq]
  · grind [ValidAlarm, stepAlarm, NoDupNat, SortedByExpiry, getAlarm, removeAlarm, insertSorted, rejAlarm, getAlarm_mem, getAlarm_none, getAlarm_isNone, removeAlarm_len, removeAlarm_mem, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, removeAlarm_gm, removeAlarm_gk, removeAlarm_getAlarm_gl, SortedByExpiry_so, SortedByExpiry_st, SortedByExpiry_sa, insertSorted_mem, insertSorted_SortedByExpiry_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_aid_ap_id, NoDupNat_aid_removeAlarm_id, getAlarm_pk, removeAlarm_NoDupNat_ri, NoDupNat_insertSorted_aid_in, SortedByExpiry_tail_sq, SortedByExpiry_dropLast_sq, SortedByExpiry_removeAlarm_sq]
  · grind [ValidAlarm, stepAlarm, NoDupNat, SortedByExpiry, getAlarm, removeAlarm, insertSorted, rejAlarm, getAlarm_mem, getAlarm_none, getAlarm_isNone, removeAlarm_len, removeAlarm_mem, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, removeAlarm_gm, removeAlarm_gk, removeAlarm_getAlarm_gl, SortedByExpiry_so, SortedByExpiry_st, SortedByExpiry_sa, insertSorted_mem, insertSorted_SortedByExpiry_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_aid_ap_id, NoDupNat_aid_removeAlarm_id, getAlarm_pk, removeAlarm_NoDupNat_ri, NoDupNat_insertSorted_aid_in, SortedByExpiry_tail_sq, SortedByExpiry_dropLast_sq, SortedByExpiry_removeAlarm_sq]
  · grind [ValidAlarm, stepAlarm, NoDupNat, SortedByExpiry, getAlarm, removeAlarm, insertSorted, rejAlarm, getAlarm_mem, getAlarm_none, getAlarm_isNone, removeAlarm_len, removeAlarm_mem, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, removeAlarm_gm, removeAlarm_gk, removeAlarm_getAlarm_gl, SortedByExpiry_so, SortedByExpiry_st, SortedByExpiry_sa, insertSorted_mem, insertSorted_SortedByExpiry_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_aid_ap_id, NoDupNat_aid_removeAlarm_id, getAlarm_pk, removeAlarm_NoDupNat_ri, NoDupNat_insertSorted_aid_in, SortedByExpiry_tail_sq, SortedByExpiry_dropLast_sq, SortedByExpiry_removeAlarm_sq]
  · grind [ValidAlarm, stepAlarm, NoDupNat, SortedByExpiry, getAlarm, removeAlarm, insertSorted, rejAlarm, getAlarm_mem, getAlarm_none, getAlarm_isNone, removeAlarm_len, removeAlarm_mem, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, removeAlarm_gm, removeAlarm_gk, removeAlarm_getAlarm_gl, SortedByExpiry_so, SortedByExpiry_st, SortedByExpiry_sa, insertSorted_mem, insertSorted_SortedByExpiry_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_aid_ap_id, NoDupNat_aid_removeAlarm_id, getAlarm_pk, removeAlarm_NoDupNat_ri, NoDupNat_insertSorted_aid_in, SortedByExpiry_tail_sq, SortedByExpiry_dropLast_sq, SortedByExpiry_removeAlarm_sq]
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
  · decide +kernel
