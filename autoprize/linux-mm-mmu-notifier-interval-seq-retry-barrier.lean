/-
  AutoPrize (autoprize.org), problem linux-mm-mmu-notifier-interval-seq-retry-barrier
  Accepted 2026-12-31, proof id 60103, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findNotif_mem (k : Nat) (l : List IntervalNotif) (e : IntervalNotif) (h : findNotif k l = some e) : e ∈ l ∧ e.nid = k := by
  induction l <;> first | grind [findNotif] | grind (splits := 20) [findNotif, Option.isSome]
theorem findNotif_none (k : Nat) (l : List IntervalNotif) (h : findNotif k l = none) : ∀ e ∈ l, e.nid ≠ k := by
  induction l <;> first | grind [findNotif] | grind (splits := 20) [findNotif, Option.isSome]
theorem findNotif_isNone (k : Nat) (l : List IntervalNotif) (h : (findNotif k l).isSome = false) : findNotif k l = none := by
  induction l <;> first | grind [findNotif, Option.isSome] | grind (splits := 20) [findNotif, Option.isSome, Option.isSome]
theorem findNotif_uniq (l : List IntervalNotif) (e : IntervalNotif) (hn : NoDupNotifs l) (h : e ∈ l) : findNotif e.nid l = some e := by
  induction l <;> first | grind [findNotif, NoDupNotifs] | grind (splits := 20) [findNotif, NoDupNotifs, Option.isSome]
theorem rmNotif_len (k : Nat) (l : List IntervalNotif) (e : IntervalNotif) (h : findNotif k l = some e) : (rmNotif k l).length + 1 = l.length := by
  induction l <;> first | grind [findNotif, rmNotif] | grind (splits := 20) [findNotif, rmNotif, Option.isSome]
theorem findInval_mem (k : Nat) (l : List ActiveInval) (e : ActiveInval) (h : findInval k l = some e) : e ∈ l ∧ e.iid = k := by
  induction l <;> first | grind [findInval] | grind (splits := 20) [findInval, Option.isSome]
theorem findInval_none (k : Nat) (l : List ActiveInval) (h : findInval k l = none) : ∀ e ∈ l, e.iid ≠ k := by
  induction l <;> first | grind [findInval] | grind (splits := 20) [findInval, Option.isSome]
theorem findInval_isNone (k : Nat) (l : List ActiveInval) (h : (findInval k l).isSome = false) : findInval k l = none := by
  induction l <;> first | grind [findInval, Option.isSome] | grind (splits := 20) [findInval, Option.isSome, Option.isSome]
theorem findInval_uniq (l : List ActiveInval) (e : ActiveInval) (hn : NoDupInvals l) (h : e ∈ l) : findInval e.iid l = some e := by
  induction l <;> first | grind [findInval, NoDupInvals] | grind (splits := 20) [findInval, NoDupInvals, Option.isSome]
theorem rmInval_len (k : Nat) (l : List ActiveInval) (e : ActiveInval) (h : findInval k l = some e) : (rmInval k l).length + 1 = l.length := by
  induction l <;> first | grind [findInval, rmInval] | grind (splits := 20) [findInval, rmInval, Option.isSome]
theorem rmNotif_mem (k : Nat) (l : List IntervalNotif) (x : IntervalNotif) (h : x ∈ rmNotif k l) : x ∈ l := by
  induction l <;> first | grind [rmNotif] | grind (splits := 20) [rmNotif, Option.isSome]
theorem NoDupNotifs_rmNotif (k : Nat) (l : List IntervalNotif) (h : NoDupNotifs l) : NoDupNotifs (rmNotif k l) := by
  induction l <;> first | grind [rmNotif, NoDupNotifs, rmNotif_mem] | grind (splits := 20) [rmNotif, NoDupNotifs, rmNotif_mem, Option.isSome]
theorem rmNotif_ne (k : Nat) (l : List IntervalNotif) (x : IntervalNotif) (hn : NoDupNotifs l) (h : x ∈ rmNotif k l) : x.nid ≠ k := by
  induction l <;> first | grind [rmNotif, NoDupNotifs, rmNotif_mem] | grind (splits := 20) [rmNotif, NoDupNotifs, rmNotif_mem, Option.isSome]
theorem rmInval_mem (k : Nat) (l : List ActiveInval) (x : ActiveInval) (h : x ∈ rmInval k l) : x ∈ l := by
  induction l <;> first | grind [rmInval] | grind (splits := 20) [rmInval, Option.isSome]
theorem NoDupInvals_rmInval (k : Nat) (l : List ActiveInval) (h : NoDupInvals l) : NoDupInvals (rmInval k l) := by
  induction l <;> first | grind [rmInval, NoDupInvals, rmInval_mem] | grind (splits := 20) [rmInval, NoDupInvals, rmInval_mem, Option.isSome]
theorem rmInval_ne (k : Nat) (l : List ActiveInval) (x : ActiveInval) (hn : NoDupInvals l) (h : x ∈ rmInval k l) : x.iid ≠ k := by
  induction l <;> first | grind [rmInval, NoDupInvals, rmInval_mem] | grind (splits := 20) [rmInval, NoDupInvals, rmInval_mem, Option.isSome]
theorem NoDupNotifs_append (l : List IntervalNotif) (a : IntervalNotif) (h : NoDupNotifs l) (h2 : ∀ x ∈ l, x.nid ≠ a.nid) : NoDupNotifs (l ++ [a]) := by
  induction l <;> first | grind [NoDupNotifs] | grind (splits := 20) [NoDupNotifs, Option.isSome]
theorem NoDupInvals_append (l : List ActiveInval) (a : ActiveInval) (h : NoDupInvals l) (h2 : ∀ x ∈ l, x.iid ≠ a.iid) : NoDupInvals (l ++ [a]) := by
  induction l <;> first | grind [NoDupInvals] | grind (splits := 20) [NoDupInvals, Option.isSome]
theorem bumpOverlapping_len_le (lo hi seq : Nat) (l : List IntervalNotif) : (bumpOverlapping lo hi seq l).length ≤ l.length := by
  induction l <;> first | grind [bumpOverlapping] | grind (splits := 20) [bumpOverlapping, Option.isSome]
theorem bumpOverlapping_len_eq (lo hi seq : Nat) (l : List IntervalNotif) : (bumpOverlapping lo hi seq l).length = l.length := by
  induction l <;> first | grind [bumpOverlapping] | grind (splits := 20) [bumpOverlapping, Option.isSome]
theorem bumpOverlapping_key (lo hi seq : Nat) (l : List IntervalNotif) (x : IntervalNotif) (h : x ∈ bumpOverlapping lo hi seq l) : ∃ y ∈ l, y.nid = x.nid := by
  induction l <;> first | grind [bumpOverlapping] | grind (splits := 20) [bumpOverlapping, Option.isSome]
theorem NoDupNotifs_bumpOverlapping_p (lo hi seq : Nat) (l : List IntervalNotif) (h : NoDupNotifs l) : NoDupNotifs (bumpOverlapping lo hi seq l) := by
  induction l <;> first | grind [bumpOverlapping, NoDupNotifs, bumpOverlapping_key] | grind (splits := 20) [bumpOverlapping, NoDupNotifs, bumpOverlapping_key, Option.isSome]
theorem NoDupNotifs_cat_nid (l m : List IntervalNotif) : NoDupNotifs (l ++ m) ↔ NoDupNotifs l ∧ NoDupNotifs m ∧ ∀ x ∈ l, ∀ y ∈ m, x.nid ≠ y.nid := by
  induction l <;> first | grind [NoDupNotifs] | grind (splits := 20) [NoDupNotifs, Option.isSome]
theorem NoDupInvals_cat_iid (l m : List ActiveInval) : NoDupInvals (l ++ m) ↔ NoDupInvals l ∧ NoDupInvals m ∧ ∀ x ∈ l, ∀ y ∈ m, x.iid ≠ y.iid := by
  induction l <;> first | grind [NoDupInvals] | grind (splits := 20) [NoDupInvals, Option.isSome]
theorem hasOverlap_gx (lo hi : Nat) (l : List ActiveInval) : hasOverlap lo hi l = true ↔ ∃ x ∈ l, (rangesOverlap lo hi x.startAddr x.endAddr) := by
  induction l <;> first | grind [hasOverlap] | grind (splits := 20) [hasOverlap, Option.isSome]
theorem findNotif_gs (nid : Nat) (l : List IntervalNotif) (x : IntervalNotif) (h : findNotif nid l = some x) : x ∈ l ∧ (x.nid == nid) := by
  induction l <;> first | grind [findNotif] | grind (splits := 20) [findNotif, Option.isSome]
theorem findNotif_gn (nid : Nat) (l : List IntervalNotif) (h : findNotif nid l = none) : ∀ x ∈ l, ¬(x.nid == nid) := by
  induction l <;> first | grind [findNotif] | grind (splits := 20) [findNotif, Option.isSome]
theorem findInval_gs (iid : Nat) (l : List ActiveInval) (x : ActiveInval) (h : findInval iid l = some x) : x ∈ l ∧ (x.iid == iid) := by
  induction l <;> first | grind [findInval] | grind (splits := 20) [findInval, Option.isSome]
theorem findInval_gn (iid : Nat) (l : List ActiveInval) (h : findInval iid l = none) : ∀ x ∈ l, ¬(x.iid == iid) := by
  induction l <;> first | grind [findInval] | grind (splits := 20) [findInval, Option.isSome]
theorem rmNotif_gm (nid : Nat) (l : List IntervalNotif) (x : IntervalNotif) (h : x ∈ rmNotif nid l) : x ∈ l := by
  induction l <;> first | grind [rmNotif] | grind (splits := 20) [rmNotif, Option.isSome]
theorem rmNotif_gk (nid : Nat) (l : List IntervalNotif) (x : IntervalNotif) (h : x ∈ l) (hc : ¬(x.nid == nid)) : x ∈ rmNotif nid l := by
  induction l <;> first | grind [rmNotif] | grind (splits := 20) [rmNotif, Option.isSome]
theorem rmNotif_findNotif_gl (nid : Nat) (l : List IntervalNotif) (h : (findNotif nid l).isSome = true) : (rmNotif nid l).length + 1 = l.length := by
  induction l <;> first | grind [rmNotif, findNotif, Option.isSome] | grind (splits := 20) [rmNotif, findNotif, Option.isSome, Option.isSome]
theorem rmInval_gm (iid : Nat) (l : List ActiveInval) (x : ActiveInval) (h : x ∈ rmInval iid l) : x ∈ l := by
  induction l <;> first | grind [rmInval] | grind (splits := 20) [rmInval, Option.isSome]
theorem rmInval_gk (iid : Nat) (l : List ActiveInval) (x : ActiveInval) (h : x ∈ l) (hc : ¬(x.iid == iid)) : x ∈ rmInval iid l := by
  induction l <;> first | grind [rmInval] | grind (splits := 20) [rmInval, Option.isSome]
theorem rmInval_findInval_gl (iid : Nat) (l : List ActiveInval) (h : (findInval iid l).isSome = true) : (rmInval iid l).length + 1 = l.length := by
  induction l <;> first | grind [rmInval, findInval, Option.isSome] | grind (splits := 20) [rmInval, findInval, Option.isSome, Option.isSome]
theorem hasOverlap_app_or (lo hi : Nat) (l m : List ActiveInval) : hasOverlap lo hi (l ++ m) = (hasOverlap lo hi l || hasOverlap lo hi m) := by
  induction l <;> first | grind [hasOverlap] | grind (splits := 20) [hasOverlap, Option.isSome]
theorem rmNotif_idn (k : Nat) (l : List IntervalNotif) (h : ∀ e ∈ l, e.nid ≠ k) : rmNotif k l = l := by
  induction l <;> first | grind [rmNotif] | grind (splits := 20) [rmNotif, Option.isSome]
theorem rmNotif_findNotif_l (k : Nat) (l : List IntervalNotif) (e : IntervalNotif) (h : NoDupNotifs l) (h2 : findNotif k l = some e) : (rmNotif k l).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNotifs, rmNotif, findNotif, rmNotif_idn] | grind (splits := 20) [NoDupNotifs, rmNotif, findNotif, rmNotif_idn, Option.isSome]
theorem rmInval_idn (k : Nat) (l : List ActiveInval) (h : ∀ e ∈ l, e.iid ≠ k) : rmInval k l = l := by
  induction l <;> first | grind [rmInval] | grind (splits := 20) [rmInval, Option.isSome]
theorem rmInval_findInval_l (k : Nat) (l : List ActiveInval) (e : ActiveInval) (h : NoDupInvals l) (h2 : findInval k l = some e) : (rmInval k l).length + 1 = l.length := by
  induction l <;> first | grind [NoDupInvals, rmInval, findInval, rmInval_idn] | grind (splits := 20) [NoDupInvals, rmInval, findInval, rmInval_idn, Option.isSome]
theorem NoDupNotifs_n_hh (l : List IntervalNotif) : (NoDupNotifs l) ↔ (l.map (·.nid)).Nodup := by
  induction l with
  | nil => simp [NoDupNotifs]
  | cons a0 t ih => simp only [NoDupNotifs, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupInvals_n_hh (l : List ActiveInval) : (NoDupInvals l) ↔ (l.map (·.iid)).Nodup := by
  induction l with
  | nil => simp [NoDupInvals]
  | cons a0 t ih => simp only [NoDupInvals, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupNotifs_ap_id (a : IntervalNotif) (l : List IntervalNotif) (h : NoDupNotifs l) (h2 : ∀ x ∈ l, x.nid ≠ a.nid) : NoDupNotifs (l ++ [a]) := by
  rw [NoDupNotifs_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem rmNotif_nid_s_hh (nid : Nat) (l : List IntervalNotif) : ((rmNotif nid l).map (·.nid)).Sublist (l.map (·.nid)) := by
  induction l with
  | nil => simp [rmNotif]
  | cons a0 t ih =>
    simp only [rmNotif, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNotifs_rmNotif_id (nid : Nat) (l : List IntervalNotif) (h : NoDupNotifs l) : NoDupNotifs (rmNotif nid l) := by
  rw [NoDupNotifs_n_hh] at h ⊢; exact h.sublist (rmNotif_nid_s_hh nid l)
theorem bumpOverlapping_nid_s_hh (lo hi seq : Nat) (l : List IntervalNotif) : ((bumpOverlapping lo hi seq l).map (·.nid)).Sublist (l.map (·.nid)) := by
  induction l with
  | nil => simp [bumpOverlapping]
  | cons a0 t ih =>
    simp only [bumpOverlapping, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNotifs_bumpOverlapping_id (lo hi seq : Nat) (l : List IntervalNotif) (h : NoDupNotifs l) : NoDupNotifs (bumpOverlapping lo hi seq l) := by
  rw [NoDupNotifs_n_hh] at h ⊢; exact h.sublist (bumpOverlapping_nid_s_hh lo hi seq l)
theorem NoDupInvals_ap_id (a : ActiveInval) (l : List ActiveInval) (h : NoDupInvals l) (h2 : ∀ x ∈ l, x.iid ≠ a.iid) : NoDupInvals (l ++ [a]) := by
  rw [NoDupInvals_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem rmInval_iid_s_hh (iid : Nat) (l : List ActiveInval) : ((rmInval iid l).map (·.iid)).Sublist (l.map (·.iid)) := by
  induction l with
  | nil => simp [rmInval]
  | cons a0 t ih =>
    simp only [rmInval, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupInvals_rmInval_id (iid : Nat) (l : List ActiveInval) (h : NoDupInvals l) : NoDupInvals (rmInval iid l) := by
  rw [NoDupInvals_n_hh] at h ⊢; exact h.sublist (rmInval_iid_s_hh iid l)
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
theorem NoDupNotifs_IntervalNotif_nid_uq_hh (l : List IntervalNotif) (hn : NoDupNotifs l) (x y : IntervalNotif) (hx : x ∈ l) (hy : y ∈ l) (e : x.nid = y.nid) : x = y := by
  rw [NoDupNotifs_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupInvals_ActiveInval_iid_uq_hh (l : List ActiveInval) (hn : NoDupInvals l) (x y : ActiveInval) (hx : x ∈ l) (hy : y ∈ l) (e : x.iid = y.iid) : x = y := by
  rw [NoDupInvals_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem findNotif_pk_hh (nid0 : Nat) (l : List IntervalNotif) (e : IntervalNotif) (h : findNotif nid0 l = some e) : e ∈ l ∧ (e.nid == nid0) := by
  induction l generalizing e with
  | nil => simp [findNotif] at h
  | cons a0 t ih => first | grind [findNotif] | (simp only [findNotif] at h; (repeat' split at h) <;> grind)
grind_pattern findNotif_pk_hh => findNotif nid0 l, some e
theorem findNotif_pk (nid0 : Nat) (l : List IntervalNotif) (e : IntervalNotif) (h : findNotif nid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findNotif] at h
  | cons a0 t ih => first | grind [findNotif] | (simp only [findNotif] at h; (repeat' split at h) <;> grind)
theorem findInval_pk_hh (iid0 : Nat) (l : List ActiveInval) (e : ActiveInval) (h : findInval iid0 l = some e) : e ∈ l ∧ (e.iid == iid0) := by
  induction l generalizing e with
  | nil => simp [findInval] at h
  | cons a0 t ih => first | grind [findInval] | (simp only [findInval] at h; (repeat' split at h) <;> grind)
grind_pattern findInval_pk_hh => findInval iid0 l, some e
theorem findInval_pk (iid0 : Nat) (l : List ActiveInval) (e : ActiveInval) (h : findInval iid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findInval] at h
  | cons a0 t ih => first | grind [findInval] | (simp only [findInval] at h; (repeat' split at h) <;> grind)
theorem rmNotif_rz_hh (nid0 : Nat) (l : List IntervalNotif) (h : ∀ y ∈ l, y.nid ≠ nid0) : rmNotif nid0 l = l := by
  induction l with
  | nil => simp [rmNotif]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [rmNotif, *]
theorem rmNotif_rk_hh (nid0 : Nat) (l : List IntervalNotif) (hn : (l.map (·.nid)).Nodup) (x : IntervalNotif) : x ∈ rmNotif nid0 l ↔ x ∈ l ∧ x.nid ≠ nid0 := by
  induction l with
  | nil => simp [rmNotif]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := rmNotif_rz_hh nid0 t; have hm : ∀ y ∈ t, y.nid ≠ a0.nid := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.nid = nid0
    · have w := hz (by rw [← c]; exact hm); simp [rmNotif, c, w]; grind
    · simp [rmNotif, c, i]; grind
theorem List_length_rmNotif_rm_hh  (nid0 : Nat) (l : List IntervalNotif) (e : IntervalNotif) (hn : (l.map (·.nid)).Nodup) (hm : e ∈ l) (hk : e.nid = nid0) : List.length  (rmNotif nid0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := rmNotif_rz_hh nid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [rmNotif, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.nid = nid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [rmNotif, List.length_cons, c] at *; omega
theorem rmNotif_NoDupNotifs_ri (nid0 : Nat) (l : List IntervalNotif) (hn : NoDupNotifs l) (x : IntervalNotif) (h : x ∈ rmNotif nid0 l) : x ∈ l ∧ x.nid ≠ nid0 := by
  rw [NoDupNotifs_n_hh] at hn; exact (rmNotif_rk_hh _ l hn x).1 h
theorem List_length_rmNotif_NoDupNotifs_rp_hh  (nid0 : Nat) (l : List IntervalNotif) (e : IntervalNotif) (hn : NoDupNotifs l) (hm : e ∈ l) (hk : e.nid = nid0) : List.length  (rmNotif nid0 l) + List.length  [e] = List.length  l := by
  rw [NoDupNotifs_n_hh] at hn; exact List_length_rmNotif_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_rmNotif_NoDupNotifs_rp_hh => List.length  (rmNotif nid0 l), e ∈ l
theorem rmInval_rz_hh (iid0 : Nat) (l : List ActiveInval) (h : ∀ y ∈ l, y.iid ≠ iid0) : rmInval iid0 l = l := by
  induction l with
  | nil => simp [rmInval]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [rmInval, *]
theorem rmInval_rk_hh (iid0 : Nat) (l : List ActiveInval) (hn : (l.map (·.iid)).Nodup) (x : ActiveInval) : x ∈ rmInval iid0 l ↔ x ∈ l ∧ x.iid ≠ iid0 := by
  induction l with
  | nil => simp [rmInval]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := rmInval_rz_hh iid0 t; have hm : ∀ y ∈ t, y.iid ≠ a0.iid := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.iid = iid0
    · have w := hz (by rw [← c]; exact hm); simp [rmInval, c, w]; grind
    · simp [rmInval, c, i]; grind
theorem List_length_rmInval_rm_hh  (iid0 : Nat) (l : List ActiveInval) (e : ActiveInval) (hn : (l.map (·.iid)).Nodup) (hm : e ∈ l) (hk : e.iid = iid0) : List.length  (rmInval iid0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := rmInval_rz_hh iid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [rmInval, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.iid = iid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [rmInval, List.length_cons, c] at *; omega
theorem rmInval_NoDupInvals_ri (iid0 : Nat) (l : List ActiveInval) (hn : NoDupInvals l) (x : ActiveInval) (h : x ∈ rmInval iid0 l) : x ∈ l ∧ x.iid ≠ iid0 := by
  rw [NoDupInvals_n_hh] at hn; exact (rmInval_rk_hh _ l hn x).1 h
theorem List_length_rmInval_NoDupInvals_rp_hh  (iid0 : Nat) (l : List ActiveInval) (e : ActiveInval) (hn : NoDupInvals l) (hm : e ∈ l) (hk : e.iid = iid0) : List.length  (rmInval iid0 l) + List.length  [e] = List.length  l := by
  rw [NoDupInvals_n_hh] at hn; exact List_length_rmInval_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_rmInval_NoDupInvals_rp_hh => List.length  (rmInval iid0 l), e ∈ l
theorem NoDupNotifs_pw_hh (l : List IntervalNotif) : NoDupNotifs l ↔ l.Pairwise (fun uu vv => uu.nid ≠ vv.nid) := by
  induction l with
  | nil => simp [NoDupNotifs]
  | cons a t ih => first | (simp only [NoDupNotifs, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupNotifs]
    | cons c u =>
      simp only [NoDupNotifs] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupNotifs_sl_hh (l m : List IntervalNotif) (h : m.Sublist l) (h2 : NoDupNotifs l) : NoDupNotifs m := by
  rw [NoDupNotifs_pw_hh] at *; exact h2.sublist h
theorem NoDupNotifs_tail_sq (l : List IntervalNotif) (h : NoDupNotifs l) : NoDupNotifs l.tail := NoDupNotifs_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupNotifs_dropLast_sq (l : List IntervalNotif) (h : NoDupNotifs l) : NoDupNotifs l.dropLast := NoDupNotifs_sl_hh _ _ (List.dropLast_sublist _) h
theorem NoDupInvals_pw_hh (l : List ActiveInval) : NoDupInvals l ↔ l.Pairwise (fun uu vv => uu.iid ≠ vv.iid) := by
  induction l with
  | nil => simp [NoDupInvals]
  | cons a t ih => first | (simp only [NoDupInvals, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupInvals]
    | cons c u =>
      simp only [NoDupInvals] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupInvals_sl_hh (l m : List ActiveInval) (h : m.Sublist l) (h2 : NoDupInvals l) : NoDupInvals m := by
  rw [NoDupInvals_pw_hh] at *; exact h2.sublist h
theorem NoDupInvals_tail_sq (l : List ActiveInval) (h : NoDupInvals l) : NoDupInvals l.tail := NoDupInvals_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupInvals_dropLast_sq (l : List ActiveInval) (h : NoDupInvals l) : NoDupInvals l.dropLast := NoDupInvals_sl_hh _ _ (List.dropLast_sublist _) h
theorem rmNotif_sb_hh (nid0 : Nat) (l : List IntervalNotif) : (rmNotif nid0 l).Sublist l := by
  induction l with
  | nil => simp [rmNotif]
  | cons a0 t ih => simp only [rmNotif]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | exact List.Sublist.refl _
theorem NoDupNotifs_rmNotif_sq (nid0 : Nat) (l : List IntervalNotif) (h : NoDupNotifs l) : NoDupNotifs (rmNotif nid0 l) := NoDupNotifs_sl_hh _ _ (rmNotif_sb_hh nid0 l) h
theorem rmInval_sb_hh (iid0 : Nat) (l : List ActiveInval) : (rmInval iid0 l).Sublist l := by
  induction l with
  | nil => simp [rmInval]
  | cons a0 t ih => simp only [rmInval]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | exact List.Sublist.refl _
theorem NoDupInvals_rmInval_sq (iid0 : Nat) (l : List ActiveInval) (h : NoDupInvals l) : NoDupInvals (rmInval iid0 l) := NoDupInvals_sl_hh _ _ (rmInval_sb_hh iid0 l) h
theorem bm (lo hi q : Nat) (l : List IntervalNotif) (x : IntervalNotif) (h : x ∈ bumpOverlapping lo hi q l) : ∃ y ∈ l, y.nid = x.nid ∧ y.startAddr = x.startAddr ∧ y.endAddr = x.endAddr := by
  induction l with
  | nil => simp [bumpOverlapping] at h
  | cons a t ih =>
    simp only [bumpOverlapping] at h; rcases List.mem_cons.1 h with h | h
    · refine ⟨a, by simp, ?_⟩; rw [h]; split <;> exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨y, h1, h2⟩ := ih h; exact ⟨y, by simp [h1], h2⟩
theorem bq (lo hi q b : Nat) (l : List IntervalNotif) (h : ∀ n ∈ l, n.startAddr < n.endAddr ∧ n.lastSeq ≤ b) (hb : b ≤ q) : ∀ n, n ∈ bumpOverlapping lo hi q l → n.startAddr < n.endAddr ∧ n.lastSeq ≤ q := by
  induction l with
  | nil => simp [bumpOverlapping]
  | cons a t ih => intro n hn; have c := h a (by simp); simp only [bumpOverlapping] at hn; rcases List.mem_cons.1 hn with g | g
                   · rw [g]; split
                     · exact ⟨c.1, Nat.le_refl _⟩
                     · exact ⟨c.1, Nat.le_trans c.2 hb⟩
                   · exact ih (fun x hx => h x (by simp [hx])) n g
--nohint bq

set_option maxHeartbeats 0 in
theorem step_ok (s : MmuNotifState) (op : MmuNotifOp) (h : ValidMmuNotif s) : ValidMmuNotif (stepMmuNotif s op) := by
  simp only [ValidMmuNotif] at h
  cases op <;> (try simp only [stepMmuNotif]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMmuNotif]); (repeat' apply And.intro)))
  · grind [findNotif, findNotif_mem, findNotif_none, findNotif_isNone, findNotif_gs, findNotif_gn, findNotif_pk]
  · grind [findNotif, NoDupNotifs, findNotif_mem, findNotif_none, findNotif_isNone, findNotif_uniq, NoDupNotifs_append, NoDupNotifs_cat_nid, findNotif_gs, findNotif_gn, NoDupNotifs_ap_id, findNotif_pk, NoDupNotifs_tail_sq, NoDupNotifs_dropLast_sq]
  · grind [findNotif, NoDupInvals, findNotif_mem, findNotif_none, findNotif_isNone, NoDupInvals_append, NoDupInvals_cat_iid, findNotif_gs, findNotif_gn, NoDupInvals_ap_id, findNotif_pk, NoDupInvals_tail_sq, NoDupInvals_dropLast_sq]
  · omega
  · omega
  · grind [findNotif, findNotif_mem, findNotif_none, findNotif_isNone, findNotif_gs, findNotif_gn, findNotif_pk]
  · grind [findNotif, findNotif_mem, findNotif_none, findNotif_isNone, findNotif_gs, findNotif_gn, findNotif_pk]
  · grind [hasOverlap, findNotif, rmNotif, NoDupNotifs, findNotif_mem, findNotif_none, findNotif_isNone, findNotif_uniq, rmNotif_len, rmNotif_mem, NoDupNotifs_rmNotif, rmNotif_ne, NoDupNotifs_append, NoDupNotifs_cat_nid, findNotif_gs, findNotif_gn, rmNotif_gm, rmNotif_gk, rmNotif_findNotif_gl, hasOverlap_app_or, rmNotif_idn, rmNotif_findNotif_l, NoDupNotifs_ap_id, NoDupNotifs_rmNotif_id, findNotif_pk, rmNotif_NoDupNotifs_ri, NoDupNotifs_tail_sq, NoDupNotifs_dropLast_sq, NoDupNotifs_rmNotif_sq]
  · grind [hasOverlap, findNotif, NoDupInvals, findNotif_mem, findNotif_none, findNotif_isNone, NoDupInvals_append, NoDupInvals_cat_iid, findNotif_gs, findNotif_gn, hasOverlap_app_or, NoDupInvals_ap_id, findNotif_pk, NoDupInvals_tail_sq, NoDupInvals_dropLast_sq]
  · omega
  · omega
  · grind [hasOverlap, findNotif, rmNotif, findNotif_mem, findNotif_none, findNotif_isNone, rmNotif_len, rmNotif_mem, findNotif_gs, findNotif_gn, rmNotif_gm, rmNotif_gk, rmNotif_findNotif_gl, hasOverlap_app_or, rmNotif_idn, findNotif_pk]
  · grind [hasOverlap, findNotif, findNotif_mem, findNotif_none, findNotif_isNone, findNotif_gs, findNotif_gn, hasOverlap_app_or, findNotif_pk]
  · grind [findInval, bumpOverlapping, NoDupNotifs, findInval_mem, findInval_none, findInval_isNone, NoDupNotifs_append, bumpOverlapping_len_le, bumpOverlapping_len_eq, bumpOverlapping_key, NoDupNotifs_bumpOverlapping_p, NoDupNotifs_cat_nid, findInval_gs, findInval_gn, NoDupNotifs_ap_id, NoDupNotifs_bumpOverlapping_id, findInval_pk, NoDupNotifs_tail_sq, NoDupNotifs_dropLast_sq, bm]
  · grind [findInval, findInval_mem, findInval_none, findInval_isNone, findInval_gs, findInval_gn, findInval_pk]
  · grind [findInval, NoDupInvals, findInval_mem, findInval_none, findInval_isNone, findInval_uniq, NoDupInvals_append, NoDupInvals_cat_iid, findInval_gs, findInval_gn, NoDupInvals_ap_id, findInval_pk, NoDupInvals_tail_sq, NoDupInvals_dropLast_sq]
  · grind [findInval, findInval_mem, findInval_none, findInval_isNone, findInval_gs, findInval_gn, findInval_pk]
  · grind [findInval, findInval_mem, findInval_none, findInval_isNone, findInval_gs, findInval_gn, findInval_pk]
  · exact bq _ _ _ _ _ h.2.2.2.2.1 (by omega)
  · grind [findInval, findInval_mem, findInval_none, findInval_isNone, findInval_gs, findInval_gn, findInval_pk]
  · grind [findInval, bumpOverlapping, NoDupNotifs, findInval_mem, findInval_none, findInval_isNone, NoDupNotifs_append, bumpOverlapping_len_le, bumpOverlapping_len_eq, bumpOverlapping_key, NoDupNotifs_bumpOverlapping_p, NoDupNotifs_cat_nid, findInval_gs, findInval_gn, NoDupNotifs_ap_id, NoDupNotifs_bumpOverlapping_id, findInval_pk, NoDupNotifs_tail_sq, NoDupNotifs_dropLast_sq, bm]
  · grind [findInval, findInval_mem, findInval_none, findInval_isNone, findInval_gs, findInval_gn, findInval_pk]
  · grind [findInval, NoDupInvals, findInval_mem, findInval_none, findInval_isNone, findInval_uniq, NoDupInvals_append, NoDupInvals_cat_iid, findInval_gs, findInval_gn, NoDupInvals_ap_id, findInval_pk, NoDupInvals_tail_sq, NoDupInvals_dropLast_sq]
  · grind [findInval, findInval_mem, findInval_none, findInval_isNone, findInval_gs, findInval_gn, findInval_pk]
  · grind [findInval, findInval_mem, findInval_none, findInval_isNone, findInval_gs, findInval_gn, findInval_pk]
  · exact bq _ _ _ _ _ h.2.2.2.2.1 (by omega)
  · grind [findInval, findInval_mem, findInval_none, findInval_isNone, findInval_gs, findInval_gn, findInval_pk]
  · grind [findInval, NoDupNotifs, findInval_mem, findInval_none, findInval_isNone, NoDupNotifs_append, NoDupNotifs_cat_nid, findInval_gs, findInval_gn, NoDupNotifs_ap_id, findInval_pk, NoDupNotifs_tail_sq, NoDupNotifs_dropLast_sq]
  · grind [findInval, rmInval, NoDupInvals, findInval_mem, findInval_none, findInval_isNone, findInval_uniq, rmInval_len, rmInval_mem, NoDupInvals_rmInval, rmInval_ne, NoDupInvals_append, NoDupInvals_cat_iid, findInval_gs, findInval_gn, rmInval_gm, rmInval_gk, rmInval_findInval_gl, rmInval_idn, rmInval_findInval_l, NoDupInvals_ap_id, NoDupInvals_rmInval_id, findInval_pk, rmInval_NoDupInvals_ri, NoDupInvals_tail_sq, NoDupInvals_dropLast_sq, NoDupInvals_rmInval_sq]
  · grind [findInval, rmInval, findInval_mem, findInval_none, findInval_isNone, rmInval_len, rmInval_mem, findInval_gs, findInval_gn, rmInval_gm, rmInval_gk, rmInval_findInval_gl, rmInval_idn, findInval_pk]
  · grind [findInval, findInval_mem, findInval_none, findInval_isNone, findInval_gs, findInval_gn, findInval_pk]
  · grind [findInval, findInval_mem, findInval_none, findInval_isNone, findInval_gs, findInval_gn, findInval_pk]
  · grind [findInval, rmInval, findInval_mem, findInval_none, findInval_isNone, rmInval_len, rmInval_mem, findInval_gs, findInval_gn, rmInval_gm, rmInval_gk, rmInval_findInval_gl, rmInval_idn, findInval_pk]
  · grind [findInval, NoDupNotifs, findInval_mem, findInval_none, findInval_isNone, NoDupNotifs_append, NoDupNotifs_cat_nid, findInval_gs, findInval_gn, NoDupNotifs_ap_id, findInval_pk, NoDupNotifs_tail_sq, NoDupNotifs_dropLast_sq]
  · grind [findInval, rmInval, NoDupInvals, findInval_mem, findInval_none, findInval_isNone, findInval_uniq, rmInval_len, rmInval_mem, NoDupInvals_rmInval, rmInval_ne, NoDupInvals_append, NoDupInvals_cat_iid, findInval_gs, findInval_gn, rmInval_gm, rmInval_gk, rmInval_findInval_gl, rmInval_idn, rmInval_findInval_l, NoDupInvals_ap_id, NoDupInvals_rmInval_id, findInval_pk, rmInval_NoDupInvals_ri, NoDupInvals_tail_sq, NoDupInvals_dropLast_sq, NoDupInvals_rmInval_sq]
  · grind [findInval, rmInval, findInval_mem, findInval_none, findInval_isNone, rmInval_len, rmInval_mem, findInval_gs, findInval_gn, rmInval_gm, rmInval_gk, rmInval_findInval_gl, rmInval_idn, findInval_pk]
  · grind [findInval, findInval_mem, findInval_none, findInval_isNone, findInval_gs, findInval_gn, findInval_pk]
  · grind [findInval, findInval_mem, findInval_none, findInval_isNone, findInval_gs, findInval_gn, findInval_pk]
  · grind [findInval, rmInval, findInval_mem, findInval_none, findInval_isNone, rmInval_len, rmInval_mem, findInval_gs, findInval_gn, rmInval_gm, rmInval_gk, rmInval_findInval_gl, rmInval_idn, findInval_pk]
theorem run_ok (ops : List MmuNotifOp) : ∀ s, ValidMmuNotif s → ValidMmuNotif (runMmuNotif s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidMmuNotif (initMmuNotif ) := by
  first | (simp [ValidMmuNotif, initMmuNotif, rangesOverlap, hasOverlap, findNotif, findInval, rmNotif, rmInval, bumpOverlapping, NoDupNotifs, NoDupInvals, findNotif_mem, findNotif_none, findNotif_isNone, findNotif_uniq, rmNotif_len, findInval_mem, findInval_none, findInval_isNone, findInval_uniq, rmInval_len, rmNotif_mem, NoDupNotifs_rmNotif, rmNotif_ne, rmInval_mem, NoDupInvals_rmInval, rmInval_ne, NoDupNotifs_append, NoDupInvals_append, bumpOverlapping_len_le, bumpOverlapping_len_eq, bumpOverlapping_key, NoDupNotifs_bumpOverlapping_p, NoDupNotifs_cat_nid, NoDupInvals_cat_iid, hasOverlap_gx, findNotif_gs, findNotif_gn, findInval_gs, findInval_gn, rmNotif_gm, rmNotif_gk, rmNotif_findNotif_gl, rmInval_gm, rmInval_gk, rmInval_findInval_gl, hasOverlap_app_or, rmNotif_idn, rmNotif_findNotif_l, rmInval_idn, rmInval_findInval_l, NoDupNotifs_ap_id, NoDupNotifs_rmNotif_id, NoDupNotifs_bumpOverlapping_id, NoDupInvals_ap_id, NoDupInvals_rmInval_id, findNotif_pk, findInval_pk, rmNotif_NoDupNotifs_ri, rmInval_NoDupInvals_ri, NoDupNotifs_tail_sq, NoDupNotifs_dropLast_sq, NoDupInvals_tail_sq, NoDupInvals_dropLast_sq, NoDupNotifs_rmNotif_sq, NoDupInvals_rmInval_sq, bm]; done) | grind [ValidMmuNotif, initMmuNotif, rangesOverlap, hasOverlap, findNotif, findInval, rmNotif, rmInval, bumpOverlapping, NoDupNotifs, NoDupInvals, findNotif_mem, findNotif_none, findNotif_isNone, findNotif_uniq, rmNotif_len, findInval_mem, findInval_none, findInval_isNone, findInval_uniq, rmInval_len, rmNotif_mem, NoDupNotifs_rmNotif, rmNotif_ne, rmInval_mem, NoDupInvals_rmInval, rmInval_ne, NoDupNotifs_append, NoDupInvals_append, bumpOverlapping_len_le, bumpOverlapping_len_eq, bumpOverlapping_key, NoDupNotifs_bumpOverlapping_p, NoDupNotifs_cat_nid, NoDupInvals_cat_iid, hasOverlap_gx, findNotif_gs, findNotif_gn, findInval_gs, findInval_gn, rmNotif_gm, rmNotif_gk, rmNotif_findNotif_gl, rmInval_gm, rmInval_gk, rmInval_findInval_gl, hasOverlap_app_or, rmNotif_idn, rmNotif_findNotif_l, rmInval_idn, rmInval_findInval_l, NoDupNotifs_ap_id, NoDupNotifs_rmNotif_id, NoDupNotifs_bumpOverlapping_id, NoDupInvals_ap_id, NoDupInvals_rmInval_id, findNotif_pk, findInval_pk, rmNotif_NoDupNotifs_ri, rmInval_NoDupInvals_ri, NoDupNotifs_tail_sq, NoDupNotifs_dropLast_sq, NoDupInvals_tail_sq, NoDupInvals_dropLast_sq, NoDupNotifs_rmNotif_sq, NoDupInvals_rmInval_sq, bm] | (simp [ValidMmuNotif, initMmuNotif, rangesOverlap, hasOverlap, findNotif, findInval, rmNotif, rmInval, bumpOverlapping, NoDupNotifs, NoDupInvals, findNotif_mem, findNotif_none, findNotif_isNone, findNotif_uniq, rmNotif_len, findInval_mem, findInval_none, findInval_isNone, findInval_uniq, rmInval_len, rmNotif_mem, NoDupNotifs_rmNotif, rmNotif_ne, rmInval_mem, NoDupInvals_rmInval, rmInval_ne, NoDupNotifs_append, NoDupInvals_append, bumpOverlapping_len_le, bumpOverlapping_len_eq, bumpOverlapping_key, NoDupNotifs_bumpOverlapping_p, NoDupNotifs_cat_nid, NoDupInvals_cat_iid, hasOverlap_gx, findNotif_gs, findNotif_gn, findInval_gs, findInval_gn, rmNotif_gm, rmNotif_gk, rmNotif_findNotif_gl, rmInval_gm, rmInval_gk, rmInval_findInval_gl, hasOverlap_app_or, rmNotif_idn, rmNotif_findNotif_l, rmInval_idn, rmInval_findInval_l, NoDupNotifs_ap_id, NoDupNotifs_rmNotif_id, NoDupNotifs_bumpOverlapping_id, NoDupInvals_ap_id, NoDupInvals_rmInval_id, findNotif_pk, findInval_pk, rmNotif_NoDupNotifs_ri, rmInval_NoDupInvals_ri, NoDupNotifs_tail_sq, NoDupNotifs_dropLast_sq, NoDupInvals_tail_sq, NoDupInvals_dropLast_sq, NoDupNotifs_rmNotif_sq, NoDupInvals_rmInval_sq, bm]; omega)
theorem reach_ok  (ops : List MmuNotifOp) : ValidMmuNotif (runMmuNotif (initMmuNotif ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runMmuNotif (initMmuNotif ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMmuNotif, initMmuNotif, rangesOverlap, hasOverlap, findNotif, findInval, rmNotif, rmInval, bumpOverlapping, NoDupNotifs, NoDupInvals, findNotif_mem, findNotif_none, findNotif_isNone, findNotif_uniq, rmNotif_len, findInval_mem, findInval_none, findInval_isNone, findInval_uniq, rmInval_len, rmNotif_mem, NoDupNotifs_rmNotif, rmNotif_ne, rmInval_mem, NoDupInvals_rmInval, rmInval_ne, NoDupNotifs_append, NoDupInvals_append, bumpOverlapping_len_le, bumpOverlapping_len_eq, bumpOverlapping_key, NoDupNotifs_bumpOverlapping_p, NoDupNotifs_cat_nid, NoDupInvals_cat_iid, hasOverlap_gx, findNotif_gs, findNotif_gn, findInval_gs, findInval_gn, rmNotif_gm, rmNotif_gk, rmNotif_findNotif_gl, rmInval_gm, rmInval_gk, rmInval_findInval_gl, hasOverlap_app_or, rmNotif_idn, rmNotif_findNotif_l, rmInval_idn, rmInval_findInval_l, NoDupNotifs_ap_id, NoDupNotifs_rmNotif_id, NoDupNotifs_bumpOverlapping_id, NoDupInvals_ap_id, NoDupInvals_rmInval_id, findNotif_pk, findInval_pk, rmNotif_NoDupNotifs_ri, rmInval_NoDupInvals_ri, NoDupNotifs_tail_sq, NoDupNotifs_dropLast_sq, NoDupInvals_tail_sq, NoDupInvals_dropLast_sq, NoDupNotifs_rmNotif_sq, NoDupInvals_rmInval_sq, bm]; done) | grind [ValidMmuNotif, initMmuNotif, rangesOverlap, hasOverlap, findNotif, findInval, rmNotif, rmInval, bumpOverlapping, NoDupNotifs, NoDupInvals, findNotif_mem, findNotif_none, findNotif_isNone, findNotif_uniq, rmNotif_len, findInval_mem, findInval_none, findInval_isNone, findInval_uniq, rmInval_len, rmNotif_mem, NoDupNotifs_rmNotif, rmNotif_ne, rmInval_mem, NoDupInvals_rmInval, rmInval_ne, NoDupNotifs_append, NoDupInvals_append, bumpOverlapping_len_le, bumpOverlapping_len_eq, bumpOverlapping_key, NoDupNotifs_bumpOverlapping_p, NoDupNotifs_cat_nid, NoDupInvals_cat_iid, hasOverlap_gx, findNotif_gs, findNotif_gn, findInval_gs, findInval_gn, rmNotif_gm, rmNotif_gk, rmNotif_findNotif_gl, rmInval_gm, rmInval_gk, rmInval_findInval_gl, hasOverlap_app_or, rmNotif_idn, rmNotif_findNotif_l, rmInval_idn, rmInval_findInval_l, NoDupNotifs_ap_id, NoDupNotifs_rmNotif_id, NoDupNotifs_bumpOverlapping_id, NoDupInvals_ap_id, NoDupInvals_rmInval_id, findNotif_pk, findInval_pk, rmNotif_NoDupNotifs_ri, rmInval_NoDupInvals_ri, NoDupNotifs_tail_sq, NoDupNotifs_dropLast_sq, NoDupInvals_tail_sq, NoDupInvals_dropLast_sq, NoDupNotifs_rmNotif_sq, NoDupInvals_rmInval_sq, bm] | (simp [ValidMmuNotif, initMmuNotif, rangesOverlap, hasOverlap, findNotif, findInval, rmNotif, rmInval, bumpOverlapping, NoDupNotifs, NoDupInvals, findNotif_mem, findNotif_none, findNotif_isNone, findNotif_uniq, rmNotif_len, findInval_mem, findInval_none, findInval_isNone, findInval_uniq, rmInval_len, rmNotif_mem, NoDupNotifs_rmNotif, rmNotif_ne, rmInval_mem, NoDupInvals_rmInval, rmInval_ne, NoDupNotifs_append, NoDupInvals_append, bumpOverlapping_len_le, bumpOverlapping_len_eq, bumpOverlapping_key, NoDupNotifs_bumpOverlapping_p, NoDupNotifs_cat_nid, NoDupInvals_cat_iid, hasOverlap_gx, findNotif_gs, findNotif_gn, findInval_gs, findInval_gn, rmNotif_gm, rmNotif_gk, rmNotif_findNotif_gl, rmInval_gm, rmInval_gk, rmInval_findInval_gl, hasOverlap_app_or, rmNotif_idn, rmNotif_findNotif_l, rmInval_idn, rmInval_findInval_l, NoDupNotifs_ap_id, NoDupNotifs_rmNotif_id, NoDupNotifs_bumpOverlapping_id, NoDupInvals_ap_id, NoDupInvals_rmInval_id, findNotif_pk, findInval_pk, rmNotif_NoDupNotifs_ri, rmInval_NoDupInvals_ri, NoDupNotifs_tail_sq, NoDupNotifs_dropLast_sq, NoDupInvals_tail_sq, NoDupInvals_dropLast_sq, NoDupNotifs_rmNotif_sq, NoDupInvals_rmInval_sq, bm]; omega))
  · (simp_all [rangesOverlap, hasOverlap, findNotif, findInval, rmNotif, rmInval, bumpOverlapping, initMmuNotif, stepMmuNotif, runMmuNotif, NoDupNotifs, NoDupInvals, ValidMmuNotif, mmuNotifWitnessTrace, findNotif_mem, findNotif_none, findNotif_isNone, findNotif_uniq, rmNotif_len, findInval_mem, findInval_none, findInval_isNone, findInval_uniq, rmInval_len, rmNotif_mem, NoDupNotifs_rmNotif, rmNotif_ne, rmInval_mem, NoDupInvals_rmInval, rmInval_ne, NoDupNotifs_append, NoDupInvals_append, bumpOverlapping_len_le, bumpOverlapping_len_eq, bumpOverlapping_key, NoDupNotifs_bumpOverlapping_p, NoDupNotifs_cat_nid, NoDupInvals_cat_iid, hasOverlap_gx, findNotif_gs, findNotif_gn, findInval_gs, findInval_gn, rmNotif_gm, rmNotif_gk, rmNotif_findNotif_gl, rmInval_gm, rmInval_gk, rmInval_findInval_gl, hasOverlap_app_or, rmNotif_idn, rmNotif_findNotif_l, rmInval_idn, rmInval_findInval_l, NoDupNotifs_ap_id, NoDupNotifs_rmNotif_id, NoDupNotifs_bumpOverlapping_id, NoDupInvals_ap_id, NoDupInvals_rmInval_id, findNotif_pk, findInval_pk, rmNotif_NoDupNotifs_ri, rmInval_NoDupInvals_ri, NoDupNotifs_tail_sq, NoDupNotifs_dropLast_sq, NoDupInvals_tail_sq, NoDupInvals_dropLast_sq, NoDupNotifs_rmNotif_sq, NoDupInvals_rmInval_sq, bm]; done)
  · (simp_all [rangesOverlap, hasOverlap, findNotif, findInval, rmNotif, rmInval, bumpOverlapping, initMmuNotif, stepMmuNotif, runMmuNotif, NoDupNotifs, NoDupInvals, ValidMmuNotif, mmuNotifWitnessTrace, findNotif_mem, findNotif_none, findNotif_isNone, findNotif_uniq, rmNotif_len, findInval_mem, findInval_none, findInval_isNone, findInval_uniq, rmInval_len, rmNotif_mem, NoDupNotifs_rmNotif, rmNotif_ne, rmInval_mem, NoDupInvals_rmInval, rmInval_ne, NoDupNotifs_append, NoDupInvals_append, bumpOverlapping_len_le, bumpOverlapping_len_eq, bumpOverlapping_key, NoDupNotifs_bumpOverlapping_p, NoDupNotifs_cat_nid, NoDupInvals_cat_iid, hasOverlap_gx, findNotif_gs, findNotif_gn, findInval_gs, findInval_gn, rmNotif_gm, rmNotif_gk, rmNotif_findNotif_gl, rmInval_gm, rmInval_gk, rmInval_findInval_gl, hasOverlap_app_or, rmNotif_idn, rmNotif_findNotif_l, rmInval_idn, rmInval_findInval_l, NoDupNotifs_ap_id, NoDupNotifs_rmNotif_id, NoDupNotifs_bumpOverlapping_id, NoDupInvals_ap_id, NoDupInvals_rmInval_id, findNotif_pk, findInval_pk, rmNotif_NoDupNotifs_ri, rmInval_NoDupInvals_ri, NoDupNotifs_tail_sq, NoDupNotifs_dropLast_sq, NoDupInvals_tail_sq, NoDupInvals_dropLast_sq, NoDupNotifs_rmNotif_sq, NoDupInvals_rmInval_sq, bm]; done)
  · grind [ValidMmuNotif, stepMmuNotif, rangesOverlap, hasOverlap, findNotif, findInval, rmNotif, rmInval, bumpOverlapping, NoDupNotifs, NoDupInvals, findNotif_mem, findNotif_none, findNotif_isNone, findNotif_uniq, rmNotif_len, findInval_mem, findInval_none, findInval_isNone, findInval_uniq, rmInval_len, rmNotif_mem, NoDupNotifs_rmNotif, rmNotif_ne, rmInval_mem, NoDupInvals_rmInval, rmInval_ne, NoDupNotifs_append, NoDupInvals_append, bumpOverlapping_len_le, bumpOverlapping_len_eq, bumpOverlapping_key, NoDupNotifs_bumpOverlapping_p, NoDupNotifs_cat_nid, NoDupInvals_cat_iid, hasOverlap_gx, findNotif_gs, findNotif_gn, findInval_gs, findInval_gn, rmNotif_gm, rmNotif_gk, rmNotif_findNotif_gl, rmInval_gm, rmInval_gk, rmInval_findInval_gl, hasOverlap_app_or, rmNotif_idn, rmNotif_findNotif_l, rmInval_idn, rmInval_findInval_l, NoDupNotifs_ap_id, NoDupNotifs_rmNotif_id, NoDupNotifs_bumpOverlapping_id, NoDupInvals_ap_id, NoDupInvals_rmInval_id, findNotif_pk, findInval_pk, rmNotif_NoDupNotifs_ri, rmInval_NoDupInvals_ri, NoDupNotifs_tail_sq, NoDupNotifs_dropLast_sq, NoDupInvals_tail_sq, NoDupInvals_dropLast_sq, NoDupNotifs_rmNotif_sq, NoDupInvals_rmInval_sq, bm]
  · grind [ValidMmuNotif, stepMmuNotif, rangesOverlap, hasOverlap, findNotif, findInval, rmNotif, rmInval, bumpOverlapping, NoDupNotifs, NoDupInvals, findNotif_mem, findNotif_none, findNotif_isNone, findNotif_uniq, rmNotif_len, findInval_mem, findInval_none, findInval_isNone, findInval_uniq, rmInval_len, rmNotif_mem, NoDupNotifs_rmNotif, rmNotif_ne, rmInval_mem, NoDupInvals_rmInval, rmInval_ne, NoDupNotifs_append, NoDupInvals_append, bumpOverlapping_len_le, bumpOverlapping_len_eq, bumpOverlapping_key, NoDupNotifs_bumpOverlapping_p, NoDupNotifs_cat_nid, NoDupInvals_cat_iid, hasOverlap_gx, findNotif_gs, findNotif_gn, findInval_gs, findInval_gn, rmNotif_gm, rmNotif_gk, rmNotif_findNotif_gl, rmInval_gm, rmInval_gk, rmInval_findInval_gl, hasOverlap_app_or, rmNotif_idn, rmNotif_findNotif_l, rmInval_idn, rmInval_findInval_l, NoDupNotifs_ap_id, NoDupNotifs_rmNotif_id, NoDupNotifs_bumpOverlapping_id, NoDupInvals_ap_id, NoDupInvals_rmInval_id, findNotif_pk, findInval_pk, rmNotif_NoDupNotifs_ri, rmInval_NoDupInvals_ri, NoDupNotifs_tail_sq, NoDupNotifs_dropLast_sq, NoDupInvals_tail_sq, NoDupInvals_dropLast_sq, NoDupNotifs_rmNotif_sq, NoDupInvals_rmInval_sq, bm]
  · (simp_all [rangesOverlap, hasOverlap, findNotif, findInval, rmNotif, rmInval, bumpOverlapping, initMmuNotif, stepMmuNotif, runMmuNotif, NoDupNotifs, NoDupInvals, ValidMmuNotif, mmuNotifWitnessTrace, findNotif_mem, findNotif_none, findNotif_isNone, findNotif_uniq, rmNotif_len, findInval_mem, findInval_none, findInval_isNone, findInval_uniq, rmInval_len, rmNotif_mem, NoDupNotifs_rmNotif, rmNotif_ne, rmInval_mem, NoDupInvals_rmInval, rmInval_ne, NoDupNotifs_append, NoDupInvals_append, bumpOverlapping_len_le, bumpOverlapping_len_eq, bumpOverlapping_key, NoDupNotifs_bumpOverlapping_p, NoDupNotifs_cat_nid, NoDupInvals_cat_iid, hasOverlap_gx, findNotif_gs, findNotif_gn, findInval_gs, findInval_gn, rmNotif_gm, rmNotif_gk, rmNotif_findNotif_gl, rmInval_gm, rmInval_gk, rmInval_findInval_gl, hasOverlap_app_or, rmNotif_idn, rmNotif_findNotif_l, rmInval_idn, rmInval_findInval_l, NoDupNotifs_ap_id, NoDupNotifs_rmNotif_id, NoDupNotifs_bumpOverlapping_id, NoDupInvals_ap_id, NoDupInvals_rmInval_id, findNotif_pk, findInval_pk, rmNotif_NoDupNotifs_ri, rmInval_NoDupInvals_ri, NoDupNotifs_tail_sq, NoDupNotifs_dropLast_sq, NoDupInvals_tail_sq, NoDupInvals_dropLast_sq, NoDupNotifs_rmNotif_sq, NoDupInvals_rmInval_sq, bm]; done)
  · (simp_all [rangesOverlap, hasOverlap, findNotif, findInval, rmNotif, rmInval, bumpOverlapping, initMmuNotif, stepMmuNotif, runMmuNotif, NoDupNotifs, NoDupInvals, ValidMmuNotif, mmuNotifWitnessTrace, findNotif_mem, findNotif_none, findNotif_isNone, findNotif_uniq, rmNotif_len, findInval_mem, findInval_none, findInval_isNone, findInval_uniq, rmInval_len, rmNotif_mem, NoDupNotifs_rmNotif, rmNotif_ne, rmInval_mem, NoDupInvals_rmInval, rmInval_ne, NoDupNotifs_append, NoDupInvals_append, bumpOverlapping_len_le, bumpOverlapping_len_eq, bumpOverlapping_key, NoDupNotifs_bumpOverlapping_p, NoDupNotifs_cat_nid, NoDupInvals_cat_iid, hasOverlap_gx, findNotif_gs, findNotif_gn, findInval_gs, findInval_gn, rmNotif_gm, rmNotif_gk, rmNotif_findNotif_gl, rmInval_gm, rmInval_gk, rmInval_findInval_gl, hasOverlap_app_or, rmNotif_idn, rmNotif_findNotif_l, rmInval_idn, rmInval_findInval_l, NoDupNotifs_ap_id, NoDupNotifs_rmNotif_id, NoDupNotifs_bumpOverlapping_id, NoDupInvals_ap_id, NoDupInvals_rmInval_id, findNotif_pk, findInval_pk, rmNotif_NoDupNotifs_ri, rmInval_NoDupInvals_ri, NoDupNotifs_tail_sq, NoDupNotifs_dropLast_sq, NoDupInvals_tail_sq, NoDupInvals_dropLast_sq, NoDupNotifs_rmNotif_sq, NoDupInvals_rmInval_sq, bm]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMmuNotif]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [rangesOverlap, hasOverlap, findNotif, findInval, rmNotif, rmInval, bumpOverlapping, NoDupNotifs, NoDupInvals, findNotif_mem, findNotif_none, findNotif_isNone, findNotif_uniq, rmNotif_len, findInval_mem, findInval_none, findInval_isNone, findInval_uniq, rmInval_len, rmNotif_mem, NoDupNotifs_rmNotif, rmNotif_ne, rmInval_mem, NoDupInvals_rmInval, rmInval_ne, NoDupNotifs_append, NoDupInvals_append, bumpOverlapping_len_le, bumpOverlapping_len_eq, bumpOverlapping_key, NoDupNotifs_bumpOverlapping_p, NoDupNotifs_cat_nid, NoDupInvals_cat_iid, hasOverlap_gx, findNotif_gs, findNotif_gn, findInval_gs, findInval_gn, rmNotif_gm, rmNotif_gk, rmNotif_findNotif_gl, rmInval_gm, rmInval_gk, rmInval_findInval_gl, hasOverlap_app_or, rmNotif_idn, rmNotif_findNotif_l, rmInval_idn, rmInval_findInval_l, NoDupNotifs_ap_id, NoDupNotifs_rmNotif_id, NoDupNotifs_bumpOverlapping_id, NoDupInvals_ap_id, NoDupInvals_rmInval_id, findNotif_pk, findInval_pk, rmNotif_NoDupNotifs_ri, rmInval_NoDupInvals_ri, NoDupNotifs_tail_sq, NoDupNotifs_dropLast_sq, NoDupInvals_tail_sq, NoDupInvals_dropLast_sq, NoDupNotifs_rmNotif_sq, NoDupInvals_rmInval_sq, bm])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMmuNotif]) <;> (repeat' split) <;> first | rfl | grind [rangesOverlap, hasOverlap, findNotif, findInval, rmNotif, rmInval, bumpOverlapping, NoDupNotifs, NoDupInvals, findNotif_mem, findNotif_none, findNotif_isNone, findNotif_uniq, rmNotif_len, findInval_mem, findInval_none, findInval_isNone, findInval_uniq, rmInval_len, rmNotif_mem, NoDupNotifs_rmNotif, rmNotif_ne, rmInval_mem, NoDupInvals_rmInval, rmInval_ne, NoDupNotifs_append, NoDupInvals_append, bumpOverlapping_len_le, bumpOverlapping_len_eq, bumpOverlapping_key, NoDupNotifs_bumpOverlapping_p, NoDupNotifs_cat_nid, NoDupInvals_cat_iid, hasOverlap_gx, findNotif_gs, findNotif_gn, findInval_gs, findInval_gn, rmNotif_gm, rmNotif_gk, rmNotif_findNotif_gl, rmInval_gm, rmInval_gk, rmInval_findInval_gl, hasOverlap_app_or, rmNotif_idn, rmNotif_findNotif_l, rmInval_idn, rmInval_findInval_l, NoDupNotifs_ap_id, NoDupNotifs_rmNotif_id, NoDupNotifs_bumpOverlapping_id, NoDupInvals_ap_id, NoDupInvals_rmInval_id, findNotif_pk, findInval_pk, rmNotif_NoDupNotifs_ri, rmInval_NoDupInvals_ri, NoDupNotifs_tail_sq, NoDupNotifs_dropLast_sq, NoDupInvals_tail_sq, NoDupInvals_dropLast_sq, NoDupNotifs_rmNotif_sq, NoDupInvals_rmInval_sq, bm]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMmuNotif]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [rangesOverlap, hasOverlap, findNotif, findInval, rmNotif, rmInval, bumpOverlapping, NoDupNotifs, NoDupInvals, findNotif_mem, findNotif_none, findNotif_isNone, findNotif_uniq, rmNotif_len, findInval_mem, findInval_none, findInval_isNone, findInval_uniq, rmInval_len, rmNotif_mem, NoDupNotifs_rmNotif, rmNotif_ne, rmInval_mem, NoDupInvals_rmInval, rmInval_ne, NoDupNotifs_append, NoDupInvals_append, bumpOverlapping_len_le, bumpOverlapping_len_eq, bumpOverlapping_key, NoDupNotifs_bumpOverlapping_p, NoDupNotifs_cat_nid, NoDupInvals_cat_iid, hasOverlap_gx, findNotif_gs, findNotif_gn, findInval_gs, findInval_gn, rmNotif_gm, rmNotif_gk, rmNotif_findNotif_gl, rmInval_gm, rmInval_gk, rmInval_findInval_gl, hasOverlap_app_or, rmNotif_idn, rmNotif_findNotif_l, rmInval_idn, rmInval_findInval_l, NoDupNotifs_ap_id, NoDupNotifs_rmNotif_id, NoDupNotifs_bumpOverlapping_id, NoDupInvals_ap_id, NoDupInvals_rmInval_id, findNotif_pk, findInval_pk, rmNotif_NoDupNotifs_ri, rmInval_NoDupInvals_ri, NoDupNotifs_tail_sq, NoDupNotifs_dropLast_sq, NoDupInvals_tail_sq, NoDupInvals_dropLast_sq, NoDupNotifs_rmNotif_sq, NoDupInvals_rmInval_sq, bm])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMmuNotif]) <;> (repeat' split) <;> first | rfl | grind [rangesOverlap, hasOverlap, findNotif, findInval, rmNotif, rmInval, bumpOverlapping, NoDupNotifs, NoDupInvals, findNotif_mem, findNotif_none, findNotif_isNone, findNotif_uniq, rmNotif_len, findInval_mem, findInval_none, findInval_isNone, findInval_uniq, rmInval_len, rmNotif_mem, NoDupNotifs_rmNotif, rmNotif_ne, rmInval_mem, NoDupInvals_rmInval, rmInval_ne, NoDupNotifs_append, NoDupInvals_append, bumpOverlapping_len_le, bumpOverlapping_len_eq, bumpOverlapping_key, NoDupNotifs_bumpOverlapping_p, NoDupNotifs_cat_nid, NoDupInvals_cat_iid, hasOverlap_gx, findNotif_gs, findNotif_gn, findInval_gs, findInval_gn, rmNotif_gm, rmNotif_gk, rmNotif_findNotif_gl, rmInval_gm, rmInval_gk, rmInval_findInval_gl, hasOverlap_app_or, rmNotif_idn, rmNotif_findNotif_l, rmInval_idn, rmInval_findInval_l, NoDupNotifs_ap_id, NoDupNotifs_rmNotif_id, NoDupNotifs_bumpOverlapping_id, NoDupInvals_ap_id, NoDupInvals_rmInval_id, findNotif_pk, findInval_pk, rmNotif_NoDupNotifs_ri, rmInval_NoDupInvals_ri, NoDupNotifs_tail_sq, NoDupNotifs_dropLast_sq, NoDupInvals_tail_sq, NoDupInvals_dropLast_sq, NoDupNotifs_rmNotif_sq, NoDupInvals_rmInval_sq, bm]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMmuNotif]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [rangesOverlap, hasOverlap, findNotif, findInval, rmNotif, rmInval, bumpOverlapping, NoDupNotifs, NoDupInvals, findNotif_mem, findNotif_none, findNotif_isNone, findNotif_uniq, rmNotif_len, findInval_mem, findInval_none, findInval_isNone, findInval_uniq, rmInval_len, rmNotif_mem, NoDupNotifs_rmNotif, rmNotif_ne, rmInval_mem, NoDupInvals_rmInval, rmInval_ne, NoDupNotifs_append, NoDupInvals_append, bumpOverlapping_len_le, bumpOverlapping_len_eq, bumpOverlapping_key, NoDupNotifs_bumpOverlapping_p, NoDupNotifs_cat_nid, NoDupInvals_cat_iid, hasOverlap_gx, findNotif_gs, findNotif_gn, findInval_gs, findInval_gn, rmNotif_gm, rmNotif_gk, rmNotif_findNotif_gl, rmInval_gm, rmInval_gk, rmInval_findInval_gl, hasOverlap_app_or, rmNotif_idn, rmNotif_findNotif_l, rmInval_idn, rmInval_findInval_l, NoDupNotifs_ap_id, NoDupNotifs_rmNotif_id, NoDupNotifs_bumpOverlapping_id, NoDupInvals_ap_id, NoDupInvals_rmInval_id, findNotif_pk, findInval_pk, rmNotif_NoDupNotifs_ri, rmInval_NoDupInvals_ri, NoDupNotifs_tail_sq, NoDupNotifs_dropLast_sq, NoDupInvals_tail_sq, NoDupInvals_dropLast_sq, NoDupNotifs_rmNotif_sq, NoDupInvals_rmInval_sq, bm])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMmuNotif]) <;> (repeat' split) <;> first | rfl | grind [rangesOverlap, hasOverlap, findNotif, findInval, rmNotif, rmInval, bumpOverlapping, NoDupNotifs, NoDupInvals, findNotif_mem, findNotif_none, findNotif_isNone, findNotif_uniq, rmNotif_len, findInval_mem, findInval_none, findInval_isNone, findInval_uniq, rmInval_len, rmNotif_mem, NoDupNotifs_rmNotif, rmNotif_ne, rmInval_mem, NoDupInvals_rmInval, rmInval_ne, NoDupNotifs_append, NoDupInvals_append, bumpOverlapping_len_le, bumpOverlapping_len_eq, bumpOverlapping_key, NoDupNotifs_bumpOverlapping_p, NoDupNotifs_cat_nid, NoDupInvals_cat_iid, hasOverlap_gx, findNotif_gs, findNotif_gn, findInval_gs, findInval_gn, rmNotif_gm, rmNotif_gk, rmNotif_findNotif_gl, rmInval_gm, rmInval_gk, rmInval_findInval_gl, hasOverlap_app_or, rmNotif_idn, rmNotif_findNotif_l, rmInval_idn, rmInval_findInval_l, NoDupNotifs_ap_id, NoDupNotifs_rmNotif_id, NoDupNotifs_bumpOverlapping_id, NoDupInvals_ap_id, NoDupInvals_rmInval_id, findNotif_pk, findInval_pk, rmNotif_NoDupNotifs_ri, rmInval_NoDupInvals_ri, NoDupNotifs_tail_sq, NoDupNotifs_dropLast_sq, NoDupInvals_tail_sq, NoDupInvals_dropLast_sq, NoDupNotifs_rmNotif_sq, NoDupInvals_rmInval_sq, bm]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMmuNotif]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [rangesOverlap, hasOverlap, findNotif, findInval, rmNotif, rmInval, bumpOverlapping, NoDupNotifs, NoDupInvals, findNotif_mem, findNotif_none, findNotif_isNone, findNotif_uniq, rmNotif_len, findInval_mem, findInval_none, findInval_isNone, findInval_uniq, rmInval_len, rmNotif_mem, NoDupNotifs_rmNotif, rmNotif_ne, rmInval_mem, NoDupInvals_rmInval, rmInval_ne, NoDupNotifs_append, NoDupInvals_append, bumpOverlapping_len_le, bumpOverlapping_len_eq, bumpOverlapping_key, NoDupNotifs_bumpOverlapping_p, NoDupNotifs_cat_nid, NoDupInvals_cat_iid, hasOverlap_gx, findNotif_gs, findNotif_gn, findInval_gs, findInval_gn, rmNotif_gm, rmNotif_gk, rmNotif_findNotif_gl, rmInval_gm, rmInval_gk, rmInval_findInval_gl, hasOverlap_app_or, rmNotif_idn, rmNotif_findNotif_l, rmInval_idn, rmInval_findInval_l, NoDupNotifs_ap_id, NoDupNotifs_rmNotif_id, NoDupNotifs_bumpOverlapping_id, NoDupInvals_ap_id, NoDupInvals_rmInval_id, findNotif_pk, findInval_pk, rmNotif_NoDupNotifs_ri, rmInval_NoDupInvals_ri, NoDupNotifs_tail_sq, NoDupNotifs_dropLast_sq, NoDupInvals_tail_sq, NoDupInvals_dropLast_sq, NoDupNotifs_rmNotif_sq, NoDupInvals_rmInval_sq, bm])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMmuNotif]) <;> (repeat' split) <;> first | rfl | grind [rangesOverlap, hasOverlap, findNotif, findInval, rmNotif, rmInval, bumpOverlapping, NoDupNotifs, NoDupInvals, findNotif_mem, findNotif_none, findNotif_isNone, findNotif_uniq, rmNotif_len, findInval_mem, findInval_none, findInval_isNone, findInval_uniq, rmInval_len, rmNotif_mem, NoDupNotifs_rmNotif, rmNotif_ne, rmInval_mem, NoDupInvals_rmInval, rmInval_ne, NoDupNotifs_append, NoDupInvals_append, bumpOverlapping_len_le, bumpOverlapping_len_eq, bumpOverlapping_key, NoDupNotifs_bumpOverlapping_p, NoDupNotifs_cat_nid, NoDupInvals_cat_iid, hasOverlap_gx, findNotif_gs, findNotif_gn, findInval_gs, findInval_gn, rmNotif_gm, rmNotif_gk, rmNotif_findNotif_gl, rmInval_gm, rmInval_gk, rmInval_findInval_gl, hasOverlap_app_or, rmNotif_idn, rmNotif_findNotif_l, rmInval_idn, rmInval_findInval_l, NoDupNotifs_ap_id, NoDupNotifs_rmNotif_id, NoDupNotifs_bumpOverlapping_id, NoDupInvals_ap_id, NoDupInvals_rmInval_id, findNotif_pk, findInval_pk, rmNotif_NoDupNotifs_ri, rmInval_NoDupInvals_ri, NoDupNotifs_tail_sq, NoDupNotifs_dropLast_sq, NoDupInvals_tail_sq, NoDupInvals_dropLast_sq, NoDupNotifs_rmNotif_sq, NoDupInvals_rmInval_sq, bm]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMmuNotif]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [rangesOverlap, hasOverlap, findNotif, findInval, rmNotif, rmInval, bumpOverlapping, NoDupNotifs, NoDupInvals, findNotif_mem, findNotif_none, findNotif_isNone, findNotif_uniq, rmNotif_len, findInval_mem, findInval_none, findInval_isNone, findInval_uniq, rmInval_len, rmNotif_mem, NoDupNotifs_rmNotif, rmNotif_ne, rmInval_mem, NoDupInvals_rmInval, rmInval_ne, NoDupNotifs_append, NoDupInvals_append, bumpOverlapping_len_le, bumpOverlapping_len_eq, bumpOverlapping_key, NoDupNotifs_bumpOverlapping_p, NoDupNotifs_cat_nid, NoDupInvals_cat_iid, hasOverlap_gx, findNotif_gs, findNotif_gn, findInval_gs, findInval_gn, rmNotif_gm, rmNotif_gk, rmNotif_findNotif_gl, rmInval_gm, rmInval_gk, rmInval_findInval_gl, hasOverlap_app_or, rmNotif_idn, rmNotif_findNotif_l, rmInval_idn, rmInval_findInval_l, NoDupNotifs_ap_id, NoDupNotifs_rmNotif_id, NoDupNotifs_bumpOverlapping_id, NoDupInvals_ap_id, NoDupInvals_rmInval_id, findNotif_pk, findInval_pk, rmNotif_NoDupNotifs_ri, rmInval_NoDupInvals_ri, NoDupNotifs_tail_sq, NoDupNotifs_dropLast_sq, NoDupInvals_tail_sq, NoDupInvals_dropLast_sq, NoDupNotifs_rmNotif_sq, NoDupInvals_rmInval_sq, bm])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMmuNotif]) <;> (repeat' split) <;> first | rfl | grind [rangesOverlap, hasOverlap, findNotif, findInval, rmNotif, rmInval, bumpOverlapping, NoDupNotifs, NoDupInvals, findNotif_mem, findNotif_none, findNotif_isNone, findNotif_uniq, rmNotif_len, findInval_mem, findInval_none, findInval_isNone, findInval_uniq, rmInval_len, rmNotif_mem, NoDupNotifs_rmNotif, rmNotif_ne, rmInval_mem, NoDupInvals_rmInval, rmInval_ne, NoDupNotifs_append, NoDupInvals_append, bumpOverlapping_len_le, bumpOverlapping_len_eq, bumpOverlapping_key, NoDupNotifs_bumpOverlapping_p, NoDupNotifs_cat_nid, NoDupInvals_cat_iid, hasOverlap_gx, findNotif_gs, findNotif_gn, findInval_gs, findInval_gn, rmNotif_gm, rmNotif_gk, rmNotif_findNotif_gl, rmInval_gm, rmInval_gk, rmInval_findInval_gl, hasOverlap_app_or, rmNotif_idn, rmNotif_findNotif_l, rmInval_idn, rmInval_findInval_l, NoDupNotifs_ap_id, NoDupNotifs_rmNotif_id, NoDupNotifs_bumpOverlapping_id, NoDupInvals_ap_id, NoDupInvals_rmInval_id, findNotif_pk, findInval_pk, rmNotif_NoDupNotifs_ri, rmInval_NoDupInvals_ri, NoDupNotifs_tail_sq, NoDupNotifs_dropLast_sq, NoDupInvals_tail_sq, NoDupInvals_dropLast_sq, NoDupNotifs_rmNotif_sq, NoDupInvals_rmInval_sq, bm]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
