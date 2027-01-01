/-
  AutoPrize (autoprize.org), problem linux-fs-posix-acl-mask-effective-permission-safety
  Accepted 2026-12-31, proof id 60026, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findAclEntry_mem (k : Nat) (l : List AclEntry) (e : AclEntry) (h : findAclEntry k l = some e) : e ∈ l ∧ e.eid = k := by
  induction l <;> first | grind [findAclEntry] | grind (splits := 20) [findAclEntry, Option.isSome]
theorem findAclEntry_none (k : Nat) (l : List AclEntry) (h : findAclEntry k l = none) : ∀ e ∈ l, e.eid ≠ k := by
  induction l <;> first | grind [findAclEntry] | grind (splits := 20) [findAclEntry, Option.isSome]
theorem findAclEntry_isNone (k : Nat) (l : List AclEntry) (h : (findAclEntry k l).isSome = false) : findAclEntry k l = none := by
  induction l <;> first | grind [findAclEntry, Option.isSome] | grind (splits := 20) [findAclEntry, Option.isSome, Option.isSome]
theorem findAclEntry_uniq (l : List AclEntry) (e : AclEntry) (hn : NoDupAcl l) (h : e ∈ l) : findAclEntry e.eid l = some e := by
  induction l <;> first | grind [findAclEntry, NoDupAcl] | grind (splits := 20) [findAclEntry, NoDupAcl, Option.isSome]
theorem rmAclEntry_len (k : Nat) (l : List AclEntry) (e : AclEntry) (h : findAclEntry k l = some e) : (rmAclEntry k l).length + 1 = l.length := by
  induction l <;> first | grind [findAclEntry, rmAclEntry] | grind (splits := 20) [findAclEntry, rmAclEntry, Option.isSome]
theorem rmAclEntry_mem (k : Nat) (l : List AclEntry) (x : AclEntry) (h : x ∈ rmAclEntry k l) : x ∈ l := by
  induction l <;> first | grind [rmAclEntry] | grind (splits := 20) [rmAclEntry, Option.isSome]
theorem NoDupAcl_rmAclEntry (k : Nat) (l : List AclEntry) (h : NoDupAcl l) : NoDupAcl (rmAclEntry k l) := by
  induction l <;> first | grind [rmAclEntry, NoDupAcl, rmAclEntry_mem] | grind (splits := 20) [rmAclEntry, NoDupAcl, rmAclEntry_mem, Option.isSome]
theorem rmAclEntry_ne (k : Nat) (l : List AclEntry) (x : AclEntry) (hn : NoDupAcl l) (h : x ∈ rmAclEntry k l) : x.eid ≠ k := by
  induction l <;> first | grind [rmAclEntry, NoDupAcl, rmAclEntry_mem] | grind (splits := 20) [rmAclEntry, NoDupAcl, rmAclEntry_mem, Option.isSome]
theorem NoDupAcl_append (l : List AclEntry) (a : AclEntry) (h : NoDupAcl l) (h2 : ∀ x ∈ l, x.eid ≠ a.eid) : NoDupAcl (l ++ [a]) := by
  induction l <;> first | grind [NoDupAcl] | grind (splits := 20) [NoDupAcl, Option.isSome]
theorem NoDupAcl_cat_eid (l m : List AclEntry) : NoDupAcl (l ++ m) ↔ NoDupAcl l ∧ NoDupAcl m ∧ ∀ x ∈ l, ∀ y ∈ m, x.eid ≠ y.eid := by
  induction l <;> first | grind [NoDupAcl] | grind (splits := 20) [NoDupAcl, Option.isSome]
theorem findAclEntry_gs (eid : Nat) (l : List AclEntry) (x : AclEntry) (h : findAclEntry eid l = some x) : x ∈ l ∧ (x.eid == eid) := by
  induction l <;> first | grind [findAclEntry] | grind (splits := 20) [findAclEntry, Option.isSome]
theorem findAclEntry_gn (eid : Nat) (l : List AclEntry) (h : findAclEntry eid l = none) : ∀ x ∈ l, ¬(x.eid == eid) := by
  induction l <;> first | grind [findAclEntry] | grind (splits := 20) [findAclEntry, Option.isSome]
theorem rmAclEntry_gm (eid : Nat) (l : List AclEntry) (x : AclEntry) (h : x ∈ rmAclEntry eid l) : x ∈ l := by
  induction l <;> first | grind [rmAclEntry] | grind (splits := 20) [rmAclEntry, Option.isSome]
theorem rmAclEntry_gk (eid : Nat) (l : List AclEntry) (x : AclEntry) (h : x ∈ l) (hc : ¬(x.eid == eid)) : x ∈ rmAclEntry eid l := by
  induction l <;> first | grind [rmAclEntry] | grind (splits := 20) [rmAclEntry, Option.isSome]
theorem rmAclEntry_findAclEntry_gl (eid : Nat) (l : List AclEntry) (h : (findAclEntry eid l).isSome = true) : (rmAclEntry eid l).length + 1 = l.length := by
  induction l <;> first | grind [rmAclEntry, findAclEntry, Option.isSome] | grind (splits := 20) [rmAclEntry, findAclEntry, Option.isSome, Option.isSome]
theorem rmAclEntry_idn (k : Nat) (l : List AclEntry) (h : ∀ e ∈ l, e.eid ≠ k) : rmAclEntry k l = l := by
  induction l <;> first | grind [rmAclEntry] | grind (splits := 20) [rmAclEntry, Option.isSome]
theorem rmAclEntry_findAclEntry_l (k : Nat) (l : List AclEntry) (e : AclEntry) (h : NoDupAcl l) (h2 : findAclEntry k l = some e) : (rmAclEntry k l).length + 1 = l.length := by
  induction l <;> first | grind [NoDupAcl, rmAclEntry, findAclEntry, rmAclEntry_idn] | grind (splits := 20) [NoDupAcl, rmAclEntry, findAclEntry, rmAclEntry_idn, Option.isSome]
theorem NoDupAcl_n_hh (l : List AclEntry) : (NoDupAcl l) ↔ (l.map (·.eid)).Nodup := by
  induction l with
  | nil => simp [NoDupAcl]
  | cons a0 t ih => simp only [NoDupAcl, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupAcl_ap_id (a : AclEntry) (l : List AclEntry) (h : NoDupAcl l) (h2 : ∀ x ∈ l, x.eid ≠ a.eid) : NoDupAcl (l ++ [a]) := by
  rw [NoDupAcl_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem upsertAclEntry_eid_up_hh (eid : Nat) (p : Perm) (l : List AclEntry) (x : Nat) (h : x ∈ (upsertAclEntry eid p l).map (·.eid)) : x = eid ∨ x ∈ l.map (·.eid) := by
  induction l with
  | nil => simpa [upsertAclEntry] using h
  | cons a0 t ih => simp only [upsertAclEntry] at h; (repeat' split at h) <;> simp only [List.map_cons, List.mem_cons] at h ⊢ <;> first | grind | (simp_all; done)
theorem upsertAclEntry_eid_un_hh (eid : Nat) (p : Perm) (l : List AclEntry) (h : (l.map (·.eid)).Nodup) : ((upsertAclEntry eid p l).map (·.eid)).Nodup := by
  induction l with
  | nil => simp [upsertAclEntry]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at h; have i := ih h.2
    have u := upsertAclEntry_eid_up_hh eid p t
    simp only [upsertAclEntry]; (repeat' split) <;> simp only [List.map_cons, List.nodup_cons] <;> grind
theorem NoDupAcl_upsertAclEntry_id (eid : Nat) (p : Perm) (l : List AclEntry) (h : NoDupAcl l) : NoDupAcl (upsertAclEntry eid p l) := by
  rw [NoDupAcl_n_hh] at h ⊢; exact upsertAclEntry_eid_un_hh eid p l h
theorem rmAclEntry_eid_s_hh (eid : Nat) (l : List AclEntry) : ((rmAclEntry eid l).map (·.eid)).Sublist (l.map (·.eid)) := by
  induction l with
  | nil => simp [rmAclEntry]
  | cons a0 t ih =>
    simp only [rmAclEntry, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupAcl_rmAclEntry_id (eid : Nat) (l : List AclEntry) (h : NoDupAcl l) : NoDupAcl (rmAclEntry eid l) := by
  rw [NoDupAcl_n_hh] at h ⊢; exact h.sublist (rmAclEntry_eid_s_hh eid l)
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
theorem NoDupAcl_AclEntry_eid_uq_hh (l : List AclEntry) (hn : NoDupAcl l) (x y : AclEntry) (hx : x ∈ l) (hy : y ∈ l) (e : x.eid = y.eid) : x = y := by
  rw [NoDupAcl_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem findAclEntry_pk_hh (eid0 : Nat) (l : List AclEntry) (e : AclEntry) (h : findAclEntry eid0 l = some e) : e ∈ l ∧ (e.eid == eid0) := by
  induction l generalizing e with
  | nil => simp [findAclEntry] at h
  | cons a0 t ih => first | grind [findAclEntry] | (simp only [findAclEntry] at h; (repeat' split at h) <;> grind)
grind_pattern findAclEntry_pk_hh => findAclEntry eid0 l, some e
theorem findAclEntry_pk (eid0 : Nat) (l : List AclEntry) (e : AclEntry) (h : findAclEntry eid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findAclEntry] at h
  | cons a0 t ih => first | grind [findAclEntry] | (simp only [findAclEntry] at h; (repeat' split at h) <;> grind)
theorem rmAclEntry_rz_hh (eid0 : Nat) (l : List AclEntry) (h : ∀ y ∈ l, y.eid ≠ eid0) : rmAclEntry eid0 l = l := by
  induction l with
  | nil => simp [rmAclEntry]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [rmAclEntry, *]
theorem rmAclEntry_rk_hh (eid0 : Nat) (l : List AclEntry) (hn : (l.map (·.eid)).Nodup) (x : AclEntry) : x ∈ rmAclEntry eid0 l ↔ x ∈ l ∧ x.eid ≠ eid0 := by
  induction l with
  | nil => simp [rmAclEntry]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := rmAclEntry_rz_hh eid0 t; have hm : ∀ y ∈ t, y.eid ≠ a0.eid := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.eid = eid0
    · have w := hz (by rw [← c]; exact hm); simp [rmAclEntry, c, w]; grind
    · simp [rmAclEntry, c, i]; grind
theorem List_length_rmAclEntry_rm_hh  (eid0 : Nat) (l : List AclEntry) (e : AclEntry) (hn : (l.map (·.eid)).Nodup) (hm : e ∈ l) (hk : e.eid = eid0) : List.length  (rmAclEntry eid0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := rmAclEntry_rz_hh eid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [rmAclEntry, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.eid = eid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [rmAclEntry, List.length_cons, c] at *; omega
theorem rmAclEntry_NoDupAcl_ri (eid0 : Nat) (l : List AclEntry) (hn : NoDupAcl l) (x : AclEntry) (h : x ∈ rmAclEntry eid0 l) : x ∈ l ∧ x.eid ≠ eid0 := by
  rw [NoDupAcl_n_hh] at hn; exact (rmAclEntry_rk_hh _ l hn x).1 h
theorem List_length_rmAclEntry_NoDupAcl_rp_hh  (eid0 : Nat) (l : List AclEntry) (e : AclEntry) (hn : NoDupAcl l) (hm : e ∈ l) (hk : e.eid = eid0) : List.length  (rmAclEntry eid0 l) + List.length  [e] = List.length  l := by
  rw [NoDupAcl_n_hh] at hn; exact List_length_rmAclEntry_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_rmAclEntry_NoDupAcl_rp_hh => List.length  (rmAclEntry eid0 l), e ∈ l
theorem NoDupAcl_pw_hh (l : List AclEntry) : NoDupAcl l ↔ l.Pairwise (fun uu vv => uu.eid ≠ vv.eid) := by
  induction l with
  | nil => simp [NoDupAcl]
  | cons a t ih => first | (simp only [NoDupAcl, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupAcl]
    | cons c u =>
      simp only [NoDupAcl] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupAcl_sl_hh (l m : List AclEntry) (h : m.Sublist l) (h2 : NoDupAcl l) : NoDupAcl m := by
  rw [NoDupAcl_pw_hh] at *; exact h2.sublist h
theorem NoDupAcl_tail_sq (l : List AclEntry) (h : NoDupAcl l) : NoDupAcl l.tail := NoDupAcl_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupAcl_dropLast_sq (l : List AclEntry) (h : NoDupAcl l) : NoDupAcl l.dropLast := NoDupAcl_sl_hh _ _ (List.dropLast_sublist _) h
theorem rmAclEntry_sb_hh (eid0 : Nat) (l : List AclEntry) : (rmAclEntry eid0 l).Sublist l := by
  induction l with
  | nil => simp [rmAclEntry]
  | cons a0 t ih => simp only [rmAclEntry]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | exact List.Sublist.refl _
theorem NoDupAcl_rmAclEntry_sq (eid0 : Nat) (l : List AclEntry) (h : NoDupAcl l) : NoDupAcl (rmAclEntry eid0 l) := NoDupAcl_sl_hh _ _ (rmAclEntry_sb_hh eid0 l) h
--auto


set_option maxHeartbeats 0 in
theorem step_ok (s : PosixAclState) (op : PosixAclOp) (h : ValidPosixAcl s) : ValidPosixAcl (stepPosixAcl s op) := by
  simp only [ValidPosixAcl] at h
  cases op <;> (try simp only [stepPosixAcl]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidPosixAcl]); (repeat' apply And.intro)))
  · grind [permLe, upsertAclEntry, NoDupAcl, NoDupAcl_append, NoDupAcl_cat_eid, NoDupAcl_ap_id, NoDupAcl_upsertAclEntry_id, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq]
  · grind [permLe, NoDupAcl, NoDupAcl_append, NoDupAcl_cat_eid, NoDupAcl_ap_id, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq]
  · grind [permLe, upsertAclEntry]
  · grind [permAnd, permLe, findAclEntry, upsertAclEntry, effGroupObj, effNamedUser, effNamedGroup, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_gs, findAclEntry_gn, findAclEntry_pk]
  · grind [permLe, upsertAclEntry, NoDupAcl, NoDupAcl_append, NoDupAcl_cat_eid, NoDupAcl_ap_id, NoDupAcl_upsertAclEntry_id, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq]
  · grind [permLe, NoDupAcl, NoDupAcl_append, NoDupAcl_cat_eid, NoDupAcl_ap_id, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq]
  · grind [permLe, upsertAclEntry]
  · grind [permAnd, permLe, findAclEntry, upsertAclEntry, effGroupObj, effNamedUser, effNamedGroup, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_gs, findAclEntry_gn, findAclEntry_pk]
  · grind [permLe, NoDupAcl, NoDupAcl_append, NoDupAcl_cat_eid, NoDupAcl_ap_id, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq]
  · grind [permLe, upsertAclEntry, NoDupAcl, NoDupAcl_append, NoDupAcl_cat_eid, NoDupAcl_ap_id, NoDupAcl_upsertAclEntry_id, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq]
  · grind [permLe, upsertAclEntry]
  · grind [permAnd, permLe, findAclEntry, upsertAclEntry, effGroupObj, effNamedUser, effNamedGroup, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_gs, findAclEntry_gn, findAclEntry_pk]
  · grind [permLe, NoDupAcl, NoDupAcl_append, NoDupAcl_cat_eid, NoDupAcl_ap_id, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq]
  · grind [permLe, upsertAclEntry, NoDupAcl, NoDupAcl_append, NoDupAcl_cat_eid, NoDupAcl_ap_id, NoDupAcl_upsertAclEntry_id, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq]
  · grind [permLe, upsertAclEntry]
  · grind [permAnd, permLe, findAclEntry, upsertAclEntry, effGroupObj, effNamedUser, effNamedGroup, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_gs, findAclEntry_gn, findAclEntry_pk]
  · grind [permLe, rmAclEntry, NoDupAcl, rmAclEntry_mem, NoDupAcl_rmAclEntry, rmAclEntry_ne, NoDupAcl_append, NoDupAcl_cat_eid, rmAclEntry_gm, rmAclEntry_gk, rmAclEntry_idn, NoDupAcl_ap_id, NoDupAcl_rmAclEntry_id, rmAclEntry_NoDupAcl_ri, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq, NoDupAcl_rmAclEntry_sq]
  · grind [permLe, NoDupAcl, NoDupAcl_append, NoDupAcl_cat_eid, NoDupAcl_ap_id, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq]
  · grind [permLe, rmAclEntry, rmAclEntry_mem, rmAclEntry_gm, rmAclEntry_gk, rmAclEntry_idn]
  · grind [permAnd, permLe, findAclEntry, rmAclEntry, effGroupObj, effNamedUser, effNamedGroup, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, rmAclEntry_len, rmAclEntry_mem, findAclEntry_gs, findAclEntry_gn, rmAclEntry_gm, rmAclEntry_gk, rmAclEntry_findAclEntry_gl, rmAclEntry_idn, findAclEntry_pk]
  · grind [permLe, NoDupAcl, NoDupAcl_append, NoDupAcl_cat_eid, NoDupAcl_ap_id, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq]
  · grind [permLe, rmAclEntry, NoDupAcl, rmAclEntry_mem, NoDupAcl_rmAclEntry, rmAclEntry_ne, NoDupAcl_append, NoDupAcl_cat_eid, rmAclEntry_gm, rmAclEntry_gk, rmAclEntry_idn, NoDupAcl_ap_id, NoDupAcl_rmAclEntry_id, rmAclEntry_NoDupAcl_ri, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq, NoDupAcl_rmAclEntry_sq]
  · grind [permLe, rmAclEntry, rmAclEntry_mem, rmAclEntry_gm, rmAclEntry_gk, rmAclEntry_idn]
  · grind [permAnd, permLe, findAclEntry, rmAclEntry, effGroupObj, effNamedUser, effNamedGroup, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, rmAclEntry_len, rmAclEntry_mem, findAclEntry_gs, findAclEntry_gn, rmAclEntry_gm, rmAclEntry_gk, rmAclEntry_findAclEntry_gl, rmAclEntry_idn, findAclEntry_pk]
  · grind [permLe, NoDupAcl, NoDupAcl_append, NoDupAcl_cat_eid, NoDupAcl_ap_id, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq]
  · grind [permLe, NoDupAcl, NoDupAcl_append, NoDupAcl_cat_eid, NoDupAcl_ap_id, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq]
  · grind [permLe]
  · grind (splits := 25) (ematch := 10) [Option.isSome, permAnd, permLe, findAclEntry, effGroupObj, effNamedUser, effNamedGroup, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_gs, findAclEntry_gn, findAclEntry_pk]
  · grind [permLe, NoDupAcl, NoDupAcl_append, NoDupAcl_cat_eid, NoDupAcl_ap_id, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq]
  · grind [permLe, NoDupAcl, NoDupAcl_append, NoDupAcl_cat_eid, NoDupAcl_ap_id, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq]
  · grind [permLe]
  · grind [permAnd, permLe, findAclEntry, effGroupObj, effNamedUser, effNamedGroup, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_gs, findAclEntry_gn, findAclEntry_pk]
  · grind [permLe, NoDupAcl, NoDupAcl_append, NoDupAcl_cat_eid, NoDupAcl_ap_id, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq]
  · grind [permLe, NoDupAcl, NoDupAcl_append, NoDupAcl_cat_eid, NoDupAcl_ap_id, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq]
  · grind [permLe]
  · grind [permAnd, permLe, findAclEntry, effGroupObj, effNamedUser, effNamedGroup, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_gs, findAclEntry_gn, findAclEntry_pk]
  · grind [permLe, NoDupAcl, NoDupAcl_append, NoDupAcl_cat_eid, NoDupAcl_ap_id, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq]
  · grind [permLe, NoDupAcl, NoDupAcl_append, NoDupAcl_cat_eid, NoDupAcl_ap_id, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq]
  · grind [permLe]
  · (simp_all [Option.isSome] <;> grind [permAnd, permLe, findAclEntry, effGroupObj, effNamedUser, effNamedGroup, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_gs, findAclEntry_gn, findAclEntry_pk])
theorem run_ok (ops : List PosixAclOp) : ∀ s, ValidPosixAcl s → ValidPosixAcl (runPosixAcl s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidPosixAcl (initPosixAcl ) := by
  first | (simp [ValidPosixAcl, initPosixAcl, permAnd, permLe, findAclEntry, upsertAclEntry, rmAclEntry, effOwner, effOther, effGroupObj, effNamedUser, effNamedGroup, pRwx, pRw, pRx, pR, pNone, NoDupAcl, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_uniq, rmAclEntry_len, rmAclEntry_mem, NoDupAcl_rmAclEntry, rmAclEntry_ne, NoDupAcl_append, NoDupAcl_cat_eid, findAclEntry_gs, findAclEntry_gn, rmAclEntry_gm, rmAclEntry_gk, rmAclEntry_findAclEntry_gl, rmAclEntry_idn, rmAclEntry_findAclEntry_l, NoDupAcl_ap_id, NoDupAcl_upsertAclEntry_id, NoDupAcl_rmAclEntry_id, findAclEntry_pk, rmAclEntry_NoDupAcl_ri, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq, NoDupAcl_rmAclEntry_sq]; done) | grind [ValidPosixAcl, initPosixAcl, permAnd, permLe, findAclEntry, upsertAclEntry, rmAclEntry, effOwner, effOther, effGroupObj, effNamedUser, effNamedGroup, pRwx, pRw, pRx, pR, pNone, NoDupAcl, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_uniq, rmAclEntry_len, rmAclEntry_mem, NoDupAcl_rmAclEntry, rmAclEntry_ne, NoDupAcl_append, NoDupAcl_cat_eid, findAclEntry_gs, findAclEntry_gn, rmAclEntry_gm, rmAclEntry_gk, rmAclEntry_findAclEntry_gl, rmAclEntry_idn, rmAclEntry_findAclEntry_l, NoDupAcl_ap_id, NoDupAcl_upsertAclEntry_id, NoDupAcl_rmAclEntry_id, findAclEntry_pk, rmAclEntry_NoDupAcl_ri, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq, NoDupAcl_rmAclEntry_sq] | (simp [ValidPosixAcl, initPosixAcl, permAnd, permLe, findAclEntry, upsertAclEntry, rmAclEntry, effOwner, effOther, effGroupObj, effNamedUser, effNamedGroup, pRwx, pRw, pRx, pR, pNone, NoDupAcl, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_uniq, rmAclEntry_len, rmAclEntry_mem, NoDupAcl_rmAclEntry, rmAclEntry_ne, NoDupAcl_append, NoDupAcl_cat_eid, findAclEntry_gs, findAclEntry_gn, rmAclEntry_gm, rmAclEntry_gk, rmAclEntry_findAclEntry_gl, rmAclEntry_idn, rmAclEntry_findAclEntry_l, NoDupAcl_ap_id, NoDupAcl_upsertAclEntry_id, NoDupAcl_rmAclEntry_id, findAclEntry_pk, rmAclEntry_NoDupAcl_ri, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq, NoDupAcl_rmAclEntry_sq]; omega)
theorem reach_ok  (ops : List PosixAclOp) : ValidPosixAcl (runPosixAcl (initPosixAcl ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runPosixAcl (initPosixAcl ) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPosixAcl, initPosixAcl, permAnd, permLe, findAclEntry, upsertAclEntry, rmAclEntry, effOwner, effOther, effGroupObj, effNamedUser, effNamedGroup, pRwx, pRw, pRx, pR, pNone, NoDupAcl, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_uniq, rmAclEntry_len, rmAclEntry_mem, NoDupAcl_rmAclEntry, rmAclEntry_ne, NoDupAcl_append, NoDupAcl_cat_eid, findAclEntry_gs, findAclEntry_gn, rmAclEntry_gm, rmAclEntry_gk, rmAclEntry_findAclEntry_gl, rmAclEntry_idn, rmAclEntry_findAclEntry_l, NoDupAcl_ap_id, NoDupAcl_upsertAclEntry_id, NoDupAcl_rmAclEntry_id, findAclEntry_pk, rmAclEntry_NoDupAcl_ri, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq, NoDupAcl_rmAclEntry_sq]; done) | grind [ValidPosixAcl, initPosixAcl, permAnd, permLe, findAclEntry, upsertAclEntry, rmAclEntry, effOwner, effOther, effGroupObj, effNamedUser, effNamedGroup, pRwx, pRw, pRx, pR, pNone, NoDupAcl, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_uniq, rmAclEntry_len, rmAclEntry_mem, NoDupAcl_rmAclEntry, rmAclEntry_ne, NoDupAcl_append, NoDupAcl_cat_eid, findAclEntry_gs, findAclEntry_gn, rmAclEntry_gm, rmAclEntry_gk, rmAclEntry_findAclEntry_gl, rmAclEntry_idn, rmAclEntry_findAclEntry_l, NoDupAcl_ap_id, NoDupAcl_upsertAclEntry_id, NoDupAcl_rmAclEntry_id, findAclEntry_pk, rmAclEntry_NoDupAcl_ri, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq, NoDupAcl_rmAclEntry_sq] | (simp [ValidPosixAcl, initPosixAcl, permAnd, permLe, findAclEntry, upsertAclEntry, rmAclEntry, effOwner, effOther, effGroupObj, effNamedUser, effNamedGroup, pRwx, pRw, pRx, pR, pNone, NoDupAcl, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_uniq, rmAclEntry_len, rmAclEntry_mem, NoDupAcl_rmAclEntry, rmAclEntry_ne, NoDupAcl_append, NoDupAcl_cat_eid, findAclEntry_gs, findAclEntry_gn, rmAclEntry_gm, rmAclEntry_gk, rmAclEntry_findAclEntry_gl, rmAclEntry_idn, rmAclEntry_findAclEntry_l, NoDupAcl_ap_id, NoDupAcl_upsertAclEntry_id, NoDupAcl_rmAclEntry_id, findAclEntry_pk, rmAclEntry_NoDupAcl_ri, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq, NoDupAcl_rmAclEntry_sq]; omega))
  · (simp_all [permAnd, permLe, findAclEntry, upsertAclEntry, rmAclEntry, effOwner, effOther, effGroupObj, effNamedUser, effNamedGroup, pRwx, pRw, pRx, pR, pNone, initPosixAcl, stepPosixAcl, runPosixAcl, NoDupAcl, ValidPosixAcl, posixAclWitnessTrace, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_uniq, rmAclEntry_len, rmAclEntry_mem, NoDupAcl_rmAclEntry, rmAclEntry_ne, NoDupAcl_append, NoDupAcl_cat_eid, findAclEntry_gs, findAclEntry_gn, rmAclEntry_gm, rmAclEntry_gk, rmAclEntry_findAclEntry_gl, rmAclEntry_idn, rmAclEntry_findAclEntry_l, NoDupAcl_ap_id, NoDupAcl_upsertAclEntry_id, NoDupAcl_rmAclEntry_id, findAclEntry_pk, rmAclEntry_NoDupAcl_ri, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq, NoDupAcl_rmAclEntry_sq]; done)
  · (simp_all [permAnd, permLe, findAclEntry, upsertAclEntry, rmAclEntry, effOwner, effOther, effGroupObj, effNamedUser, effNamedGroup, pRwx, pRw, pRx, pR, pNone, initPosixAcl, stepPosixAcl, runPosixAcl, NoDupAcl, ValidPosixAcl, posixAclWitnessTrace, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_uniq, rmAclEntry_len, rmAclEntry_mem, NoDupAcl_rmAclEntry, rmAclEntry_ne, NoDupAcl_append, NoDupAcl_cat_eid, findAclEntry_gs, findAclEntry_gn, rmAclEntry_gm, rmAclEntry_gk, rmAclEntry_findAclEntry_gl, rmAclEntry_idn, rmAclEntry_findAclEntry_l, NoDupAcl_ap_id, NoDupAcl_upsertAclEntry_id, NoDupAcl_rmAclEntry_id, findAclEntry_pk, rmAclEntry_NoDupAcl_ri, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq, NoDupAcl_rmAclEntry_sq]; done)
  · (simp_all [permAnd, permLe, findAclEntry, upsertAclEntry, rmAclEntry, effOwner, effOther, effGroupObj, effNamedUser, effNamedGroup, pRwx, pRw, pRx, pR, pNone, initPosixAcl, stepPosixAcl, runPosixAcl, NoDupAcl, ValidPosixAcl, posixAclWitnessTrace, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_uniq, rmAclEntry_len, rmAclEntry_mem, NoDupAcl_rmAclEntry, rmAclEntry_ne, NoDupAcl_append, NoDupAcl_cat_eid, findAclEntry_gs, findAclEntry_gn, rmAclEntry_gm, rmAclEntry_gk, rmAclEntry_findAclEntry_gl, rmAclEntry_idn, rmAclEntry_findAclEntry_l, NoDupAcl_ap_id, NoDupAcl_upsertAclEntry_id, NoDupAcl_rmAclEntry_id, findAclEntry_pk, rmAclEntry_NoDupAcl_ri, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq, NoDupAcl_rmAclEntry_sq]; done)
  · (simp_all [permAnd, permLe, findAclEntry, upsertAclEntry, rmAclEntry, effOwner, effOther, effGroupObj, effNamedUser, effNamedGroup, pRwx, pRw, pRx, pR, pNone, initPosixAcl, stepPosixAcl, runPosixAcl, NoDupAcl, ValidPosixAcl, posixAclWitnessTrace, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_uniq, rmAclEntry_len, rmAclEntry_mem, NoDupAcl_rmAclEntry, rmAclEntry_ne, NoDupAcl_append, NoDupAcl_cat_eid, findAclEntry_gs, findAclEntry_gn, rmAclEntry_gm, rmAclEntry_gk, rmAclEntry_findAclEntry_gl, rmAclEntry_idn, rmAclEntry_findAclEntry_l, NoDupAcl_ap_id, NoDupAcl_upsertAclEntry_id, NoDupAcl_rmAclEntry_id, findAclEntry_pk, rmAclEntry_NoDupAcl_ri, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq, NoDupAcl_rmAclEntry_sq]; done)
  · (simp_all [permAnd, permLe, findAclEntry, upsertAclEntry, rmAclEntry, effOwner, effOther, effGroupObj, effNamedUser, effNamedGroup, pRwx, pRw, pRx, pR, pNone, initPosixAcl, stepPosixAcl, runPosixAcl, NoDupAcl, ValidPosixAcl, posixAclWitnessTrace, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_uniq, rmAclEntry_len, rmAclEntry_mem, NoDupAcl_rmAclEntry, rmAclEntry_ne, NoDupAcl_append, NoDupAcl_cat_eid, findAclEntry_gs, findAclEntry_gn, rmAclEntry_gm, rmAclEntry_gk, rmAclEntry_findAclEntry_gl, rmAclEntry_idn, rmAclEntry_findAclEntry_l, NoDupAcl_ap_id, NoDupAcl_upsertAclEntry_id, NoDupAcl_rmAclEntry_id, findAclEntry_pk, rmAclEntry_NoDupAcl_ri, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq, NoDupAcl_rmAclEntry_sq]; done)
  · (simp_all [permAnd, permLe, findAclEntry, upsertAclEntry, rmAclEntry, effOwner, effOther, effGroupObj, effNamedUser, effNamedGroup, pRwx, pRw, pRx, pR, pNone, initPosixAcl, stepPosixAcl, runPosixAcl, NoDupAcl, ValidPosixAcl, posixAclWitnessTrace, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_uniq, rmAclEntry_len, rmAclEntry_mem, NoDupAcl_rmAclEntry, rmAclEntry_ne, NoDupAcl_append, NoDupAcl_cat_eid, findAclEntry_gs, findAclEntry_gn, rmAclEntry_gm, rmAclEntry_gk, rmAclEntry_findAclEntry_gl, rmAclEntry_idn, rmAclEntry_findAclEntry_l, NoDupAcl_ap_id, NoDupAcl_upsertAclEntry_id, NoDupAcl_rmAclEntry_id, findAclEntry_pk, rmAclEntry_NoDupAcl_ri, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq, NoDupAcl_rmAclEntry_sq]; done)
  · (simp_all [permAnd, permLe, findAclEntry, upsertAclEntry, rmAclEntry, effOwner, effOther, effGroupObj, effNamedUser, effNamedGroup, pRwx, pRw, pRx, pR, pNone, initPosixAcl, stepPosixAcl, runPosixAcl, NoDupAcl, ValidPosixAcl, posixAclWitnessTrace, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_uniq, rmAclEntry_len, rmAclEntry_mem, NoDupAcl_rmAclEntry, rmAclEntry_ne, NoDupAcl_append, NoDupAcl_cat_eid, findAclEntry_gs, findAclEntry_gn, rmAclEntry_gm, rmAclEntry_gk, rmAclEntry_findAclEntry_gl, rmAclEntry_idn, rmAclEntry_findAclEntry_l, NoDupAcl_ap_id, NoDupAcl_upsertAclEntry_id, NoDupAcl_rmAclEntry_id, findAclEntry_pk, rmAclEntry_NoDupAcl_ri, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq, NoDupAcl_rmAclEntry_sq]; done)
  · (simp_all [permAnd, permLe, findAclEntry, upsertAclEntry, rmAclEntry, effOwner, effOther, effGroupObj, effNamedUser, effNamedGroup, pRwx, pRw, pRx, pR, pNone, initPosixAcl, stepPosixAcl, runPosixAcl, NoDupAcl, ValidPosixAcl, posixAclWitnessTrace, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_uniq, rmAclEntry_len, rmAclEntry_mem, NoDupAcl_rmAclEntry, rmAclEntry_ne, NoDupAcl_append, NoDupAcl_cat_eid, findAclEntry_gs, findAclEntry_gn, rmAclEntry_gm, rmAclEntry_gk, rmAclEntry_findAclEntry_gl, rmAclEntry_idn, rmAclEntry_findAclEntry_l, NoDupAcl_ap_id, NoDupAcl_upsertAclEntry_id, NoDupAcl_rmAclEntry_id, findAclEntry_pk, rmAclEntry_NoDupAcl_ri, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq, NoDupAcl_rmAclEntry_sq]; done)
  · rfl
  · rfl
  · (simp_all [permAnd, permLe, findAclEntry, upsertAclEntry, rmAclEntry, effOwner, effOther, effGroupObj, effNamedUser, effNamedGroup, pRwx, pRw, pRx, pR, pNone, initPosixAcl, stepPosixAcl, runPosixAcl, NoDupAcl, ValidPosixAcl, posixAclWitnessTrace, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_uniq, rmAclEntry_len, rmAclEntry_mem, NoDupAcl_rmAclEntry, rmAclEntry_ne, NoDupAcl_append, NoDupAcl_cat_eid, findAclEntry_gs, findAclEntry_gn, rmAclEntry_gm, rmAclEntry_gk, rmAclEntry_findAclEntry_gl, rmAclEntry_idn, rmAclEntry_findAclEntry_l, NoDupAcl_ap_id, NoDupAcl_upsertAclEntry_id, NoDupAcl_rmAclEntry_id, findAclEntry_pk, rmAclEntry_NoDupAcl_ri, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq, NoDupAcl_rmAclEntry_sq]; done)
  · (simp_all [permAnd, permLe, findAclEntry, upsertAclEntry, rmAclEntry, effOwner, effOther, effGroupObj, effNamedUser, effNamedGroup, pRwx, pRw, pRx, pR, pNone, initPosixAcl, stepPosixAcl, runPosixAcl, NoDupAcl, ValidPosixAcl, posixAclWitnessTrace, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_uniq, rmAclEntry_len, rmAclEntry_mem, NoDupAcl_rmAclEntry, rmAclEntry_ne, NoDupAcl_append, NoDupAcl_cat_eid, findAclEntry_gs, findAclEntry_gn, rmAclEntry_gm, rmAclEntry_gk, rmAclEntry_findAclEntry_gl, rmAclEntry_idn, rmAclEntry_findAclEntry_l, NoDupAcl_ap_id, NoDupAcl_upsertAclEntry_id, NoDupAcl_rmAclEntry_id, findAclEntry_pk, rmAclEntry_NoDupAcl_ri, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq, NoDupAcl_rmAclEntry_sq]; done)
  · (simp_all [permAnd, permLe, findAclEntry, upsertAclEntry, rmAclEntry, effOwner, effOther, effGroupObj, effNamedUser, effNamedGroup, pRwx, pRw, pRx, pR, pNone, initPosixAcl, stepPosixAcl, runPosixAcl, NoDupAcl, ValidPosixAcl, posixAclWitnessTrace, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_uniq, rmAclEntry_len, rmAclEntry_mem, NoDupAcl_rmAclEntry, rmAclEntry_ne, NoDupAcl_append, NoDupAcl_cat_eid, findAclEntry_gs, findAclEntry_gn, rmAclEntry_gm, rmAclEntry_gk, rmAclEntry_findAclEntry_gl, rmAclEntry_idn, rmAclEntry_findAclEntry_l, NoDupAcl_ap_id, NoDupAcl_upsertAclEntry_id, NoDupAcl_rmAclEntry_id, findAclEntry_pk, rmAclEntry_NoDupAcl_ri, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq, NoDupAcl_rmAclEntry_sq]; done)
  · (simp only [stepPosixAcl]; grind (splits := 25) (ematch := 10) [Option.isSome, permAnd, permLe, findAclEntry, effGroupObj, effNamedUser, effNamedGroup, NoDupAcl, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_uniq, NoDupAcl_append, NoDupAcl_cat_eid, findAclEntry_gs, findAclEntry_gn, NoDupAcl_ap_id, findAclEntry_pk, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPosixAcl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [permAnd, permLe, findAclEntry, upsertAclEntry, rmAclEntry, effOwner, effOther, effGroupObj, effNamedUser, effNamedGroup, pRwx, pRw, pRx, pR, pNone, NoDupAcl, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_uniq, rmAclEntry_len, rmAclEntry_mem, NoDupAcl_rmAclEntry, rmAclEntry_ne, NoDupAcl_append, NoDupAcl_cat_eid, findAclEntry_gs, findAclEntry_gn, rmAclEntry_gm, rmAclEntry_gk, rmAclEntry_findAclEntry_gl, rmAclEntry_idn, rmAclEntry_findAclEntry_l, NoDupAcl_ap_id, NoDupAcl_upsertAclEntry_id, NoDupAcl_rmAclEntry_id, findAclEntry_pk, rmAclEntry_NoDupAcl_ri, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq, NoDupAcl_rmAclEntry_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPosixAcl]) <;> (repeat' split) <;> first | rfl | grind [permAnd, permLe, findAclEntry, upsertAclEntry, rmAclEntry, effOwner, effOther, effGroupObj, effNamedUser, effNamedGroup, pRwx, pRw, pRx, pR, pNone, NoDupAcl, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_uniq, rmAclEntry_len, rmAclEntry_mem, NoDupAcl_rmAclEntry, rmAclEntry_ne, NoDupAcl_append, NoDupAcl_cat_eid, findAclEntry_gs, findAclEntry_gn, rmAclEntry_gm, rmAclEntry_gk, rmAclEntry_findAclEntry_gl, rmAclEntry_idn, rmAclEntry_findAclEntry_l, NoDupAcl_ap_id, NoDupAcl_upsertAclEntry_id, NoDupAcl_rmAclEntry_id, findAclEntry_pk, rmAclEntry_NoDupAcl_ri, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq, NoDupAcl_rmAclEntry_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPosixAcl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [permAnd, permLe, findAclEntry, upsertAclEntry, rmAclEntry, effOwner, effOther, effGroupObj, effNamedUser, effNamedGroup, pRwx, pRw, pRx, pR, pNone, NoDupAcl, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_uniq, rmAclEntry_len, rmAclEntry_mem, NoDupAcl_rmAclEntry, rmAclEntry_ne, NoDupAcl_append, NoDupAcl_cat_eid, findAclEntry_gs, findAclEntry_gn, rmAclEntry_gm, rmAclEntry_gk, rmAclEntry_findAclEntry_gl, rmAclEntry_idn, rmAclEntry_findAclEntry_l, NoDupAcl_ap_id, NoDupAcl_upsertAclEntry_id, NoDupAcl_rmAclEntry_id, findAclEntry_pk, rmAclEntry_NoDupAcl_ri, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq, NoDupAcl_rmAclEntry_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPosixAcl]) <;> (repeat' split) <;> first | rfl | grind [permAnd, permLe, findAclEntry, upsertAclEntry, rmAclEntry, effOwner, effOther, effGroupObj, effNamedUser, effNamedGroup, pRwx, pRw, pRx, pR, pNone, NoDupAcl, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_uniq, rmAclEntry_len, rmAclEntry_mem, NoDupAcl_rmAclEntry, rmAclEntry_ne, NoDupAcl_append, NoDupAcl_cat_eid, findAclEntry_gs, findAclEntry_gn, rmAclEntry_gm, rmAclEntry_gk, rmAclEntry_findAclEntry_gl, rmAclEntry_idn, rmAclEntry_findAclEntry_l, NoDupAcl_ap_id, NoDupAcl_upsertAclEntry_id, NoDupAcl_rmAclEntry_id, findAclEntry_pk, rmAclEntry_NoDupAcl_ri, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq, NoDupAcl_rmAclEntry_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPosixAcl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [permAnd, permLe, findAclEntry, upsertAclEntry, rmAclEntry, effOwner, effOther, effGroupObj, effNamedUser, effNamedGroup, pRwx, pRw, pRx, pR, pNone, NoDupAcl, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_uniq, rmAclEntry_len, rmAclEntry_mem, NoDupAcl_rmAclEntry, rmAclEntry_ne, NoDupAcl_append, NoDupAcl_cat_eid, findAclEntry_gs, findAclEntry_gn, rmAclEntry_gm, rmAclEntry_gk, rmAclEntry_findAclEntry_gl, rmAclEntry_idn, rmAclEntry_findAclEntry_l, NoDupAcl_ap_id, NoDupAcl_upsertAclEntry_id, NoDupAcl_rmAclEntry_id, findAclEntry_pk, rmAclEntry_NoDupAcl_ri, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq, NoDupAcl_rmAclEntry_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPosixAcl]) <;> (repeat' split) <;> first | rfl | grind [permAnd, permLe, findAclEntry, upsertAclEntry, rmAclEntry, effOwner, effOther, effGroupObj, effNamedUser, effNamedGroup, pRwx, pRw, pRx, pR, pNone, NoDupAcl, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_uniq, rmAclEntry_len, rmAclEntry_mem, NoDupAcl_rmAclEntry, rmAclEntry_ne, NoDupAcl_append, NoDupAcl_cat_eid, findAclEntry_gs, findAclEntry_gn, rmAclEntry_gm, rmAclEntry_gk, rmAclEntry_findAclEntry_gl, rmAclEntry_idn, rmAclEntry_findAclEntry_l, NoDupAcl_ap_id, NoDupAcl_upsertAclEntry_id, NoDupAcl_rmAclEntry_id, findAclEntry_pk, rmAclEntry_NoDupAcl_ri, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq, NoDupAcl_rmAclEntry_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPosixAcl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [permAnd, permLe, findAclEntry, upsertAclEntry, rmAclEntry, effOwner, effOther, effGroupObj, effNamedUser, effNamedGroup, pRwx, pRw, pRx, pR, pNone, NoDupAcl, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_uniq, rmAclEntry_len, rmAclEntry_mem, NoDupAcl_rmAclEntry, rmAclEntry_ne, NoDupAcl_append, NoDupAcl_cat_eid, findAclEntry_gs, findAclEntry_gn, rmAclEntry_gm, rmAclEntry_gk, rmAclEntry_findAclEntry_gl, rmAclEntry_idn, rmAclEntry_findAclEntry_l, NoDupAcl_ap_id, NoDupAcl_upsertAclEntry_id, NoDupAcl_rmAclEntry_id, findAclEntry_pk, rmAclEntry_NoDupAcl_ri, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq, NoDupAcl_rmAclEntry_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPosixAcl]) <;> (repeat' split) <;> first | rfl | grind [permAnd, permLe, findAclEntry, upsertAclEntry, rmAclEntry, effOwner, effOther, effGroupObj, effNamedUser, effNamedGroup, pRwx, pRw, pRx, pR, pNone, NoDupAcl, findAclEntry_mem, findAclEntry_none, findAclEntry_isNone, findAclEntry_uniq, rmAclEntry_len, rmAclEntry_mem, NoDupAcl_rmAclEntry, rmAclEntry_ne, NoDupAcl_append, NoDupAcl_cat_eid, findAclEntry_gs, findAclEntry_gn, rmAclEntry_gm, rmAclEntry_gk, rmAclEntry_findAclEntry_gl, rmAclEntry_idn, rmAclEntry_findAclEntry_l, NoDupAcl_ap_id, NoDupAcl_upsertAclEntry_id, NoDupAcl_rmAclEntry_id, findAclEntry_pk, rmAclEntry_NoDupAcl_ri, NoDupAcl_tail_sq, NoDupAcl_dropLast_sq, NoDupAcl_rmAclEntry_sq]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
