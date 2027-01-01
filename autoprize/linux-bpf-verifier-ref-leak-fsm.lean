/-
  AutoPrize (autoprize.org), problem linux-bpf-verifier-ref-leak-fsm
  Accepted 2026-12-31, proof id 60196, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findRef_mem (k : Nat) (l : List RefEntry) (e : RefEntry) (h : findRef k l = some e) : e ∈ l ∧ e.id = k := by
  induction l <;> first | grind [findRef] | grind (splits := 20) [findRef, Option.isSome]
theorem findRef_none (k : Nat) (l : List RefEntry) (h : findRef k l = none) : ∀ e ∈ l, e.id ≠ k := by
  induction l <;> first | grind [findRef] | grind (splits := 20) [findRef, Option.isSome]
theorem findRef_isNone (k : Nat) (l : List RefEntry) (h : (findRef k l).isSome = false) : findRef k l = none := by
  induction l <;> first | grind [findRef, Option.isSome] | grind (splits := 20) [findRef, Option.isSome, Option.isSome]
theorem countSpinLocks_findRef_le (k : Nat) (l : List RefEntry) (e : RefEntry) (h : findRef k l = some e) : ((if e.kind == .spinLockRef then 1 else 0)) ≤ countSpinLocks l := by
  induction l <;> first | grind [findRef, countSpinLocks] | grind (splits := 20) [findRef, countSpinLocks, Option.isSome]
theorem countSpinLocks_removeRef (k : Nat) (l : List RefEntry) (e : RefEntry) (h : findRef k l = some e) : countSpinLocks (removeRef k l) + ((if e.kind == .spinLockRef then 1 else 0)) = countSpinLocks l := by
  induction l <;> first | grind [findRef, removeRef, countSpinLocks] | grind (splits := 20) [findRef, removeRef, countSpinLocks, Option.isSome]
theorem removeRef_len (k : Nat) (l : List RefEntry) (e : RefEntry) (h : findRef k l = some e) : (removeRef k l).length + 1 = l.length := by
  induction l <;> first | grind [findRef, removeRef] | grind (splits := 20) [findRef, removeRef, Option.isSome]
theorem removeRef_mem (k : Nat) (l : List RefEntry) (x : RefEntry) (h : x ∈ removeRef k l) : x ∈ l := by
  induction l <;> first | grind [removeRef] | grind (splits := 20) [removeRef, Option.isSome]
theorem hasNat_iff (k : Nat) (l : List Nat) : hasNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_f (k : Nat) (l : List Nat) (h : hasNat k l = false) : k ∉ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_app (k : Nat) (l m : List Nat) : hasNat k (l ++ m) = (hasNat k l || hasNat k m) := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem countSpinLocks_append (l m : List RefEntry) : countSpinLocks (l ++ m) = countSpinLocks l + countSpinLocks m := by
  induction l <;> first | grind [countSpinLocks] | grind (splits := 20) [countSpinLocks, Option.isSome]
theorem noDupNat_cat (l m : List Nat) : noDupNat (l ++ m) ↔ noDupNat l ∧ noDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDupNat, hasNat_iff] | grind (splits := 20) [noDupNat, hasNat_iff, Option.isSome]
theorem allLtNat_cat (k : Nat) (l m : List Nat) : allLtNat k (l ++ m) ↔ allLtNat k l ∧ allLtNat k m := by
  induction l <;> first | grind [allLtNat] | grind (splits := 20) [allLtNat, Option.isSome]
theorem allLtNat_mono (k j : Nat) (l : List Nat) (h : allLtNat k l) (hj : k ≤ j) : allLtNat j l := by
  induction l <;> first | grind [allLtNat] | grind (splits := 20) [allLtNat, Option.isSome]
theorem allLtNat_lt (k : Nat) (l : List Nat) (e : Nat) (h : allLtNat k l) (hm : e ∈ l) : e < k := by
  induction l <;> first | grind [allLtNat] | grind (splits := 20) [allLtNat, Option.isSome]
theorem allLeNat_cat (k : Nat) (l m : List Nat) : allLeNat k (l ++ m) ↔ allLeNat k l ∧ allLeNat k m := by
  induction l <;> first | grind [allLeNat] | grind (splits := 20) [allLeNat, Option.isSome]
theorem allLeNat_mono (k j : Nat) (l : List Nat) (h : allLeNat k l) (hj : k ≤ j) : allLeNat j l := by
  induction l <;> first | grind [allLeNat] | grind (splits := 20) [allLeNat, Option.isSome]
theorem allLtNat_gp (bound : Nat) (l : List Nat) : allLtNat bound l ↔ ∀ x ∈ l, (x < bound) := by
  induction l <;> first | grind [allLtNat] | grind (splits := 20) [allLtNat, Option.isSome]
theorem allLeNat_gp (bound : Nat) (l : List Nat) : allLeNat bound l ↔ ∀ x ∈ l, (x ≤ bound) := by
  induction l <;> first | grind [allLeNat] | grind (splits := 20) [allLeNat, Option.isSome]
theorem findRef_gs (id : Nat) (l : List RefEntry) (x : RefEntry) (h : findRef id l = some x) : x ∈ l ∧ (x.id == id) := by
  induction l <;> first | grind [findRef] | grind (splits := 20) [findRef, Option.isSome]
theorem findRef_gn (id : Nat) (l : List RefEntry) (h : findRef id l = none) : ∀ x ∈ l, ¬(x.id == id) := by
  induction l <;> first | grind [findRef] | grind (splits := 20) [findRef, Option.isSome]
theorem removeRef_gm (id : Nat) (l : List RefEntry) (x : RefEntry) (h : x ∈ removeRef id l) : x ∈ l := by
  induction l <;> first | grind [removeRef] | grind (splits := 20) [removeRef, Option.isSome]
theorem removeRef_gk (id : Nat) (l : List RefEntry) (x : RefEntry) (h : x ∈ l) (hc : ¬(x.id == id)) : x ∈ removeRef id l := by
  induction l <;> first | grind [removeRef] | grind (splits := 20) [removeRef, Option.isSome]
theorem removeRef_findRef_gl (id : Nat) (l : List RefEntry) (h : (findRef id l).isSome = true) : (removeRef id l).length + 1 = l.length := by
  induction l <;> first | grind [removeRef, findRef, Option.isSome] | grind (splits := 20) [removeRef, findRef, Option.isSome, Option.isSome]
theorem hasNat_mt (k : Nat) (l : List Nat) : hasNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_app_or (x : Nat) (l m : List Nat) : hasNat x (l ++ m) = (hasNat x l || hasNat x m) := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem countSpinLocks_app_add  (l m : List RefEntry) : countSpinLocks  (l ++ m) = countSpinLocks  l + countSpinLocks  m := by
  induction l <;> first | grind [countSpinLocks] | grind (splits := 20) [countSpinLocks, Option.isSome]
theorem hasNat_m_hh (k : Nat) (l : List Nat) : hasNat k l = false ↔ k ∉ l := by
  induction l with
  | nil => simp [hasNat]
  | cons a0 t ih => simp only [hasNat]; first | grind | (split <;> grind)
theorem noDupNat_n_hh (l : List Nat) : (noDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons a0 t ih => first | (simp only [noDupNat, List.nodup_cons, ih, hasNat_m_hh]; done) | grind [noDupNat, List.nodup_cons, hasNat_m_hh]
theorem refIds_i_hh (l : List RefEntry) : refIds l = l.map (·.id) := by
  induction l <;> simp_all [refIds]
theorem noDupNat_refIds_ap_id (a : RefEntry) (l : List RefEntry) (h : noDupNat (refIds l)) (h2 : ∀ x ∈ l, x.id ≠ a.id) : noDupNat (refIds (l ++ [a])) := by
  rw [refIds_i_hh] at h ⊢; rw [noDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeRef_id_s_hh (id : Nat) (l : List RefEntry) : ((removeRef id l).map (·.id)).Sublist (l.map (·.id)) := by
  induction l with
  | nil => simp [removeRef]
  | cons a0 t ih =>
    simp only [removeRef, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupNat_refIds_removeRef_id (id : Nat) (l : List RefEntry) (h : noDupNat (refIds l)) : noDupNat (refIds (removeRef id l)) := by
  rw [refIds_i_hh] at h ⊢; rw [noDupNat_n_hh] at h ⊢; exact h.sublist (removeRef_id_s_hh id l)
theorem countSpinLocks_findRef_fle  (k0 : Nat) (l0 : List RefEntry) (e0 : RefEntry) (h : findRef k0 l0 = some e0) : (if e0.kind == .spinLockRef then 1 else 0) ≤ countSpinLocks l0 := by
  induction l0 with
  | nil => simp [findRef] at h
  | cons a0 t0 ih =>
    simp only [findRef] at h; split at h
    · cases h; simp only [countSpinLocks]; omega
    · have := ih h; simp only [countSpinLocks]; omega
theorem countSpinLocks_removeRef_frm  (k0 : Nat) (l0 : List RefEntry) (e0 : RefEntry) (h : findRef k0 l0 = some e0) : countSpinLocks (removeRef k0 l0) + (if e0.kind == .spinLockRef then 1 else 0) = countSpinLocks l0 := by
  induction l0 with
  | nil => simp [findRef] at h
  | cons a0 t0 ih =>
    simp only [findRef] at h; simp only [removeRef]; split at h
    · rename_i c; cases h; simp only [c, if_true, countSpinLocks]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, countSpinLocks]; omega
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
theorem noDupNat_RefEntry_id_uq_hh (l : List RefEntry) (hn : noDupNat (l.map (·.id))) (x y : RefEntry) (hx : x ∈ l) (hy : y ∈ l) (e : x.id = y.id) : x = y := by
  rw [noDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem noDupNat_RefEntry_id_ax_hh (l : List RefEntry) (a : RefEntry) (hn : noDupNat (l.map (·.id))) (h : ∀ y ∈ l, y.id ≠ a.id) : noDupNat ((l ++ [a]).map (·.id)) := by
  rw [noDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem findRef_pk_hh (id0 : Nat) (l : List RefEntry) (e : RefEntry) (h : findRef id0 l = some e) : e ∈ l ∧ (e.id == id0) := by
  induction l generalizing e with
  | nil => simp [findRef] at h
  | cons a0 t ih => first | grind [findRef] | (simp only [findRef] at h; (repeat' split at h) <;> grind)
grind_pattern findRef_pk_hh => findRef id0 l, some e
theorem findRef_pk (id0 : Nat) (l : List RefEntry) (e : RefEntry) (h : findRef id0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findRef] at h
  | cons a0 t ih => first | grind [findRef] | (simp only [findRef] at h; (repeat' split at h) <;> grind)
theorem countSpinLocks_ml_hh  (l : List RefEntry) (e : RefEntry) (h : e ∈ l) : countSpinLocks  [e] ≤ countSpinLocks  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countSpinLocks]; omega
                    · have := ih g; simp only [countSpinLocks] at *; omega
grind_pattern countSpinLocks_ml_hh => countSpinLocks  l, e ∈ l
theorem removeRef_rz_hh (id0 : Nat) (l : List RefEntry) (h : ∀ y ∈ l, y.id ≠ id0) : removeRef id0 l = l := by
  induction l with
  | nil => simp [removeRef]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeRef, *]
theorem removeRef_rk_hh (id0 : Nat) (l : List RefEntry) (hn : (l.map (·.id)).Nodup) (x : RefEntry) : x ∈ removeRef id0 l ↔ x ∈ l ∧ x.id ≠ id0 := by
  induction l with
  | nil => simp [removeRef]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeRef_rz_hh id0 t; have hm : ∀ y ∈ t, y.id ≠ a0.id := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.id = id0
    · have w := hz (by rw [← c]; exact hm); simp [removeRef, c, w]; grind
    · simp [removeRef, c, i]; grind
theorem countSpinLocks_removeRef_rm_hh  (id0 : Nat) (l : List RefEntry) (e : RefEntry) (hn : (l.map (·.id)).Nodup) (hm : e ∈ l) (hk : e.id = id0) : countSpinLocks  (removeRef id0 l) + countSpinLocks  [e] = countSpinLocks  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeRef_rz_hh id0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeRef, countSpinLocks, w, hk]; try omega
    · have := i g; have c : ¬ (a0.id = id0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeRef, countSpinLocks, c] at *; omega
theorem List_length_removeRef_rm_hh  (id0 : Nat) (l : List RefEntry) (e : RefEntry) (hn : (l.map (·.id)).Nodup) (hm : e ∈ l) (hk : e.id = id0) : List.length  (removeRef id0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeRef_rz_hh id0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeRef, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.id = id0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeRef, List.length_cons, c] at *; omega
theorem removeRef_noDupNat_ri (id0 : Nat) (l : List RefEntry) (hn : noDupNat (l.map (·.id))) (x : RefEntry) (h : x ∈ removeRef id0 l) : x ∈ l ∧ x.id ≠ id0 := by
  rw [noDupNat_n_hh] at hn; exact (removeRef_rk_hh _ l hn x).1 h
theorem countSpinLocks_removeRef_noDupNat_rp_hh  (id0 : Nat) (l : List RefEntry) (e : RefEntry) (hn : noDupNat (l.map (·.id))) (hm : e ∈ l) (hk : e.id = id0) : countSpinLocks  (removeRef id0 l) + countSpinLocks  [e] = countSpinLocks  l := by
  rw [noDupNat_n_hh] at hn; exact countSpinLocks_removeRef_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countSpinLocks_removeRef_noDupNat_rp_hh => countSpinLocks  (removeRef id0 l), e ∈ l
theorem List_length_removeRef_noDupNat_rp_hh  (id0 : Nat) (l : List RefEntry) (e : RefEntry) (hn : noDupNat (l.map (·.id))) (hm : e ∈ l) (hk : e.id = id0) : List.length  (removeRef id0 l) + List.length  [e] = List.length  l := by
  rw [noDupNat_n_hh] at hn; exact List_length_removeRef_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeRef_noDupNat_rp_hh => List.length  (removeRef id0 l), e ∈ l
theorem countSpinLocks_removeRef_lx_hh  (id0 : Nat) (l : List RefEntry) : countSpinLocks  (removeRef id0 l) ≤ countSpinLocks  l := by
  induction l with
  | nil => simp [removeRef, countSpinLocks]
  | cons a0 t ih => simp only [removeRef, countSpinLocks]; (repeat' split) <;> simp_all [countSpinLocks] <;> omega
grind_pattern countSpinLocks_removeRef_lx_hh => countSpinLocks  (removeRef id0 l)
--auto
theorem hm (x : Nat) (l : List Nat) : hasNat x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [hasNat]
  | cons a t ih => simp only [hasNat, List.mem_cons]; split
                   · rename_i c; have c : a = x := by simpa using c
                     simp [c]
                   · rename_i c; have c : ¬ a = x := by simpa using c
                     rw [ih]; exact ⟨Or.inr, fun z => z.resolve_left (fun e => c e.symm)⟩
theorem nn (l : List Nat) : noDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons a t ih => simp only [noDupNat, List.nodup_cons, ih, ← hm, Bool.not_eq_true]
theorem lt (n : Nat) (l : List Nat) : allLtNat n l ↔ ∀ x ∈ l, x < n := by
  induction l with
  | nil => simp [allLtNat]
  | cons a t ih => simp only [allLtNat, ih, List.forall_mem_cons]
theorem le (n : Nat) (l : List Nat) : allLeNat n l ↔ ∀ x ∈ l, x ≤ n := by
  induction l with
  | nil => simp [allLeNat]
  | cons a t ih => simp only [allLeNat, ih, List.forall_mem_cons]
theorem km (l : List (Nat × Nat)) : regKeys l = l.map Prod.fst := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [regKeys, ih, List.map_cons]
theorem im (l : List RefEntry) : refIds l = l.map (·.id) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [refIds, ih, List.map_cons]
theorem gm (r v : Nat) (l : List (Nat × Nat)) (h : getRegRef r l = some v) : (r, v) ∈ l := by
  induction l with
  | nil => cases h
  | cons a t ih => obtain ⟨k, u⟩ := a; simp only [getRegRef] at h; split at h
                   · rename_i c; cases h; have c : k = r := by simpa using c
                     rw [c]; simp
                   · exact List.mem_cons_of_mem _ (ih h)
theorem mg (r v : Nat) (l : List (Nat × Nat)) (n : (l.map Prod.fst).Nodup) (h : (r, v) ∈ l) : getRegRef r l = some v := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    obtain ⟨k, u⟩ := a; rw [List.map_cons, List.nodup_cons] at n; simp only [getRegRef]; rcases List.mem_cons.1 h with g | g
    · cases g; rw [if_pos (by simp)]
    · rw [if_neg (by simp only [beq_iff_eq]; exact fun e => n.1 (List.mem_map.2 ⟨_, g, e.symm⟩))]; exact ih n.2 g
theorem sb (r v : Nat) (m l : List (Nat × Nat)) (n : noDupNat (regKeys l)) (s : m.Sublist l) (h : getRegRef r m = some v) : getRegRef r l = some v :=
  mg _ _ _ (by rw [nn, km] at n; exact n) (s.subset (gm _ _ _ h))
theorem sn (m l : List (Nat × Nat)) (s : m.Sublist l) (n : noDupNat (regKeys l)) : noDupNat (regKeys m) := by rw [nn, km] at n ⊢; exact n.sublist (s.map _)
theorem sl (m l : List (Nat × Nat)) (s : m.Sublist l) (n : allLeNat 10 (regKeys l)) : allLeNat 10 (regKeys m) := by rw [le, km] at n ⊢; exact fun x h => n x ((s.map _).subset h)
theorem cs (r : Nat) (l : List (Nat × Nat)) : (clearReg r l).Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a t ih => obtain ⟨k, u⟩ := a; simp only [clearReg]; split
                   · exact List.sublist_cons_self _ _
                   · exact ih.cons₂ _
theorem iv (i : Nat) (l : List (Nat × Nat)) : (invalidateRefId i l).Sublist l ∧ hasRefIdInRegs i (invalidateRefId i l) = false ∧ ∀ p ∈ invalidateRefId i l, p.2 ≠ i := by
  induction l with
  | nil => exact ⟨List.Sublist.refl _, rfl, fun p m => (by cases m)⟩
  | cons a t ih => obtain ⟨k, u⟩ := a; simp only [invalidateRefId]; split
                   · exact ⟨ih.1.cons _, ih.2⟩
                   · rename_i c; refine ⟨ih.1.cons₂ _, ?_, List.forall_mem_cons.2 ⟨by simpa using c, ih.2.2⟩⟩
                     simp only [hasRefIdInRegs]; rw [if_neg c]; exact ih.2.1
theorem gs (r i q : Nat) (l : List (Nat × Nat)) : getRegRef q (setRegRef r i l) = if q = r then some i else getRegRef q l := by
  induction l with
  | nil =>
    simp only [setRegRef, getRegRef, beq_iff_eq]; by_cases z : q = r
    · rw [if_pos z.symm, if_pos z]
    · rw [if_neg (fun e => z e.symm), if_neg z]
  | cons a t ih =>
    obtain ⟨k, u⟩ := a; simp only [setRegRef]; split
    · rename_i c; have c : k = r := by simpa using c
      subst c; simp only [getRegRef, beq_iff_eq]; by_cases z : q = k
      · rw [if_pos z.symm, if_pos z]
      · rw [if_neg (fun e => z e.symm), if_neg z, if_neg (fun e => z e.symm)]
    · rename_i c; have c : ¬ k = r := by simpa using c
      simp only [getRegRef, ih, beq_iff_eq]; by_cases z : q = r
      · rw [if_pos z, if_pos z, if_neg (by omega)]
      · rw [if_neg z, if_neg z]
theorem ks (r i x : Nat) (l : List (Nat × Nat)) (h : x ∈ regKeys (setRegRef r i l)) : x ∈ regKeys l ∨ x = r := by
  induction l with
  | nil => simp [setRegRef, regKeys] at h; exact Or.inr h
  | cons a t ih =>
    obtain ⟨k, u⟩ := a; simp only [setRegRef] at h; split at h <;> simp only [regKeys, List.mem_cons] at h ⊢
    · exact h.elim Or.inr (fun g => Or.inl (Or.inr g))
    · exact h.elim (fun g => Or.inl (Or.inl g)) (fun g => (ih g).imp Or.inr id)
theorem sd (r i : Nat) (l : List (Nat × Nat)) (h : noDupNat (regKeys l)) : noDupNat (regKeys (setRegRef r i l)) := by
  rw [nn] at h ⊢; induction l with
  | nil => simp [setRegRef, regKeys]
  | cons a t ih =>
    obtain ⟨k, u⟩ := a; simp only [regKeys, List.nodup_cons] at h; simp only [setRegRef]; split
    · rename_i c; have c : k = r := by simpa using c
      simp only [regKeys, List.nodup_cons, ← c]; exact h
    · rename_i c; simp only [regKeys, List.nodup_cons]; exact ⟨fun m => (ks _ _ _ _ m).elim h.1 (fun e => c (by simpa using e)), ih h.2⟩
theorem s1 (r i : Nat) (l : List (Nat × Nat)) (h : allLeNat 10 (regKeys l)) (g : ¬ 10 < r) : allLeNat 10 (regKeys (setRegRef r i l)) := by
  rw [le] at h ⊢; exact fun x m => (ks _ _ _ _ m).elim (h x) (fun e => by omega)
theorem rr (i : Nat) (l : List RefEntry) : (removeRef i l).Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a t ih => simp only [removeRef]; split
                   · exact List.sublist_cons_self _ _
                   · exact ih.cons₂ _
theorem fn (i : Nat) (l : List RefEntry) (h : i ∉ l.map (·.id)) : findRef i l = none := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.map_cons, List.mem_cons, not_or] at h; simp only [findRef]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e))]; exact ih h.2
theorem fr (i : Nat) (l : List RefEntry) (n : noDupNat (refIds l)) : findRef i (removeRef i l) = none := by
  rw [nn, im] at n; induction l with
  | nil => rfl
  | cons a t ih => rw [List.map_cons, List.nodup_cons] at n; simp only [removeRef]; split
                   · rename_i c; have c : a.id = i := by simpa using c
                     exact fn _ _ (c ▸ n.1)
                   · rename_i c; simp only [findRef]; rw [if_neg c]; exact ih n.2
theorem fo (i j : Nat) (n : j ≠ i) (l : List RefEntry) (h : (findRef j l).isSome = true) : (findRef j (removeRef i l)).isSome = true := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [findRef] at h; simp only [removeRef]; split
                   · rename_i c; have c : a.id = i := by simpa using c
                     rw [if_neg (by simp only [beq_iff_eq]; omega)] at h; exact h
                   · simp only [findRef]; split
                     · rfl
                     · rename_i c; rw [if_neg c] at h; exact ih h
theorem rl (s : RefState) (r i : Nat) (e : RefEntry) (g : getRegRef r s.regRefs = some i) (f : findRef i s.refs = some e) : (stepRef s (.releaseRef r e.kind)).refs = removeRef i s.refs ∧ (stepRef s (.releaseRef r e.kind)).regRefs = invalidateRefId i s.regRefs := by
  have z : (e.kind != e.kind) = false := by cases e.kind <;> rfl
  simp only [stepRef, g, f, z, Bool.false_eq_true, if_false]; exact ⟨trivial, trivial⟩
--nohint hm
--nohint nn
--nohint lt
--nohint le
--nohint km
--nohint im
--nohint gm
--nohint mg
--nohint sb
--nohint sn
--nohint sl
--nohint cs
--nohint iv
--nohint gs
--nohint ks
--nohint sd
--nohint s1
--nohint rr
--nohint fn
--nohint fr
--nohint fo
--nohint rl

set_option maxHeartbeats 0 in
theorem step_ok (s : RefState) (op : RefOp) (h : ValidRefState s) : ValidRefState (stepRef s op) := by
  simp only [ValidRefState] at h
  cases op <;> (try simp only [stepRef]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRefState]); (repeat' apply And.intro)))
  · exact Bool.eq_false_iff.2 (fun m => Nat.lt_irrefl _ ((lt _ _).1 h.2.1 _ ((hm _ _).1 m)))
  · grind [noDupNat, refIds, countSpinLocks, regsPointToLive, countSpinLocks_append, noDupNat_cat, countSpinLocks_app_add, noDupNat_refIds_ap_id]
  · grind [countSpinLocks, regsPointToLive, countSpinLocks_append, countSpinLocks_app_add]
  · grind [allLtNat, refIds, countSpinLocks, regsPointToLive, countSpinLocks_append, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, countSpinLocks_app_add]
  · exact sd _ _ _ h.2.2.1
  · exact s1 _ _ _ h.2.2.2.1 (by assumption)
  · intro q v g; rw [gs] at g; simp only [findRef]; split at g
    · cases g; rw [if_pos (by simp)]; rfl
    · split
      · rfl
      · exact h.2.2.2.2.1 q v g
  · grind [countSpinLocks, regsPointToLive, countSpinLocks_append, countSpinLocks_app_add]
  · grind [countSpinLocks, regsPointToLive, countSpinLocks_append, countSpinLocks_app_add]
  · grind [noDupNat, refIds, getRegRef, regsPointToLive, noDupNat_cat, noDupNat_refIds_ap_id]
  · grind [allLtNat, refIds, getRegRef, regsPointToLive, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp]
  · exact sn _ _ (cs _ _) h.2.2.1
  · exact sl _ _ (cs _ _) h.2.2.2.1
  · exact fun q v g => h.2.2.2.2.1 q v (sb _ _ _ _ h.2.2.1 (cs _ _) g)
  · omega
  · omega
  · grind [noDupNat, refIds, getRegRef, regsPointToLive, noDupNat_cat, noDupNat_refIds_ap_id]
  · grind [allLtNat, refIds, getRegRef, regsPointToLive, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp]
  · exact sd _ _ _ h.2.2.1
  · rename_i c _ _ _; exact s1 _ _ _ h.2.2.2.1 (by simp at c; omega)
  · rename_i e; intro q v g; rw [gs] at g; split at g
    · cases g; exact h.2.2.2.2.1 _ _ e
    · exact h.2.2.2.2.1 q v g
  · omega
  · omega
  · grind [noDupNat, refIds, regsPointToLive, noDupNat_cat, noDupNat_refIds_ap_id]
  · grind [allLtNat, refIds, regsPointToLive, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp]
  · exact sn _ _ (cs _ _) h.2.2.1
  · exact sl _ _ (cs _ _) h.2.2.2.1
  · exact fun q v g => h.2.2.2.2.1 q v (sb _ _ _ _ h.2.2.1 (cs _ _) g)
  · omega
  · omega
  · grind [noDupNat, refIds, findRef, removeRef, getRegRef, regsPointToLive, findRef_mem, findRef_none, findRef_isNone, removeRef_len, removeRef_mem, noDupNat_cat, findRef_gs, findRef_gn, removeRef_gm, removeRef_gk, removeRef_findRef_gl, noDupNat_refIds_ap_id, noDupNat_refIds_removeRef_id, findRef_pk, removeRef_noDupNat_ri]
  · have a := h.2.1; rw [lt, im] at a ⊢; exact fun x m => a x (((rr _ _).map _).subset m)
  · exact sn _ _ (iv _ _).1 h.2.2.1
  · exact sl _ _ (iv _ _).1 h.2.2.2.1
  · exact fun q v g => fo _ _ ((iv _ _).2.2 _ (gm _ _ _ g)) _ (h.2.2.2.2.1 q v (sb _ _ _ _ h.2.2.1 (iv _ _).1 g))
  · grind [findRef, removeRef, countSpinLocks, getRegRef, regsPointToLive, findRef_mem, findRef_none, findRef_isNone, countSpinLocks_findRef_le, countSpinLocks_removeRef, removeRef_len, removeRef_mem, countSpinLocks_append, findRef_gs, findRef_gn, removeRef_gm, removeRef_gk, removeRef_findRef_gl, countSpinLocks_app_add, countSpinLocks_findRef_fle, countSpinLocks_removeRef_frm, findRef_pk]
  · grind [findRef, removeRef, getRegRef, regsPointToLive, findRef_mem, findRef_none, findRef_isNone, removeRef_len, removeRef_mem, findRef_gs, findRef_gn, removeRef_gm, removeRef_gk, removeRef_findRef_gl, findRef_pk]
theorem run_ok (ops : List RefOp) : ∀ s, ValidRefState s → ValidRefState (runRef s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidRefState (initRef ) := by
  first | (simp [ValidRefState, initRef, hasNat, noDupNat, allLtNat, allLeNat, refIds, findRef, removeRef, countSpinLocks, regKeys, getRegRef, setRegRef, clearReg, invalidateRefId, hasRefIdInRegs, regsPointToLive, canExit, findRef_mem, findRef_none, findRef_isNone, countSpinLocks_findRef_le, countSpinLocks_removeRef, removeRef_len, removeRef_mem, hasNat_iff, hasNat_f, hasNat_app, countSpinLocks_append, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLeNat_cat, allLeNat_mono, allLtNat_gp, allLeNat_gp, findRef_gs, findRef_gn, removeRef_gm, removeRef_gk, removeRef_findRef_gl, hasNat_mt, hasNat_app_or, countSpinLocks_app_add, noDupNat_refIds_ap_id, noDupNat_refIds_removeRef_id, countSpinLocks_findRef_fle, countSpinLocks_removeRef_frm, findRef_pk, removeRef_noDupNat_ri]; done) | grind [ValidRefState, initRef, hasNat, noDupNat, allLtNat, allLeNat, refIds, findRef, removeRef, countSpinLocks, regKeys, getRegRef, setRegRef, clearReg, invalidateRefId, hasRefIdInRegs, regsPointToLive, canExit, findRef_mem, findRef_none, findRef_isNone, countSpinLocks_findRef_le, countSpinLocks_removeRef, removeRef_len, removeRef_mem, hasNat_iff, hasNat_f, hasNat_app, countSpinLocks_append, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLeNat_cat, allLeNat_mono, allLtNat_gp, allLeNat_gp, findRef_gs, findRef_gn, removeRef_gm, removeRef_gk, removeRef_findRef_gl, hasNat_mt, hasNat_app_or, countSpinLocks_app_add, noDupNat_refIds_ap_id, noDupNat_refIds_removeRef_id, countSpinLocks_findRef_fle, countSpinLocks_removeRef_frm, findRef_pk, removeRef_noDupNat_ri] | (simp [ValidRefState, initRef, hasNat, noDupNat, allLtNat, allLeNat, refIds, findRef, removeRef, countSpinLocks, regKeys, getRegRef, setRegRef, clearReg, invalidateRefId, hasRefIdInRegs, regsPointToLive, canExit, findRef_mem, findRef_none, findRef_isNone, countSpinLocks_findRef_le, countSpinLocks_removeRef, removeRef_len, removeRef_mem, hasNat_iff, hasNat_f, hasNat_app, countSpinLocks_append, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLeNat_cat, allLeNat_mono, allLtNat_gp, allLeNat_gp, findRef_gs, findRef_gn, removeRef_gm, removeRef_gk, removeRef_findRef_gl, hasNat_mt, hasNat_app_or, countSpinLocks_app_add, noDupNat_refIds_ap_id, noDupNat_refIds_removeRef_id, countSpinLocks_findRef_fle, countSpinLocks_removeRef_frm, findRef_pk, removeRef_noDupNat_ri]; omega)
theorem reach_ok  (ops : List RefOp) : ValidRefState (runRef (initRef ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runRef (initRef ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRefState, initRef, hasNat, noDupNat, allLtNat, allLeNat, refIds, findRef, removeRef, countSpinLocks, regKeys, getRegRef, setRegRef, clearReg, invalidateRefId, hasRefIdInRegs, regsPointToLive, canExit, findRef_mem, findRef_none, findRef_isNone, countSpinLocks_findRef_le, countSpinLocks_removeRef, removeRef_len, removeRef_mem, hasNat_iff, hasNat_f, hasNat_app, countSpinLocks_append, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLeNat_cat, allLeNat_mono, allLtNat_gp, allLeNat_gp, findRef_gs, findRef_gn, removeRef_gm, removeRef_gk, removeRef_findRef_gl, hasNat_mt, hasNat_app_or, countSpinLocks_app_add, noDupNat_refIds_ap_id, noDupNat_refIds_removeRef_id, countSpinLocks_findRef_fle, countSpinLocks_removeRef_frm, findRef_pk, removeRef_noDupNat_ri]; done) | grind [ValidRefState, initRef, hasNat, noDupNat, allLtNat, allLeNat, refIds, findRef, removeRef, countSpinLocks, regKeys, getRegRef, setRegRef, clearReg, invalidateRefId, hasRefIdInRegs, regsPointToLive, canExit, findRef_mem, findRef_none, findRef_isNone, countSpinLocks_findRef_le, countSpinLocks_removeRef, removeRef_len, removeRef_mem, hasNat_iff, hasNat_f, hasNat_app, countSpinLocks_append, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLeNat_cat, allLeNat_mono, allLtNat_gp, allLeNat_gp, findRef_gs, findRef_gn, removeRef_gm, removeRef_gk, removeRef_findRef_gl, hasNat_mt, hasNat_app_or, countSpinLocks_app_add, noDupNat_refIds_ap_id, noDupNat_refIds_removeRef_id, countSpinLocks_findRef_fle, countSpinLocks_removeRef_frm, findRef_pk, removeRef_noDupNat_ri] | (simp [ValidRefState, initRef, hasNat, noDupNat, allLtNat, allLeNat, refIds, findRef, removeRef, countSpinLocks, regKeys, getRegRef, setRegRef, clearReg, invalidateRefId, hasRefIdInRegs, regsPointToLive, canExit, findRef_mem, findRef_none, findRef_isNone, countSpinLocks_findRef_le, countSpinLocks_removeRef, removeRef_len, removeRef_mem, hasNat_iff, hasNat_f, hasNat_app, countSpinLocks_append, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLeNat_cat, allLeNat_mono, allLtNat_gp, allLeNat_gp, findRef_gs, findRef_gn, removeRef_gm, removeRef_gk, removeRef_findRef_gl, hasNat_mt, hasNat_app_or, countSpinLocks_app_add, noDupNat_refIds_ap_id, noDupNat_refIds_removeRef_id, countSpinLocks_findRef_fle, countSpinLocks_removeRef_frm, findRef_pk, removeRef_noDupNat_ri]; omega))
  · rename_i s r i e h g f; rw [(rl s r i e g f).1]; exact fr _ _ h.1
  · rename_i s r i e h g f; rw [(rl s r i e g f).2]; exact (iv _ _).2.1
  · (simp_all [hasNat, noDupNat, allLtNat, allLeNat, refIds, findRef, removeRef, countSpinLocks, regKeys, getRegRef, setRegRef, clearReg, invalidateRefId, hasRefIdInRegs, regsPointToLive, initRef, stepRef, runRef, canExit, ValidRefState, refWitnessOps, findRef_mem, findRef_none, findRef_isNone, countSpinLocks_findRef_le, countSpinLocks_removeRef, removeRef_len, removeRef_mem, hasNat_iff, hasNat_f, hasNat_app, countSpinLocks_append, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLeNat_cat, allLeNat_mono, allLtNat_gp, allLeNat_gp, findRef_gs, findRef_gn, removeRef_gm, removeRef_gk, removeRef_findRef_gl, hasNat_mt, hasNat_app_or, countSpinLocks_app_add, noDupNat_refIds_ap_id, noDupNat_refIds_removeRef_id, countSpinLocks_findRef_fle, countSpinLocks_removeRef_frm, findRef_pk, removeRef_noDupNat_ri]; done)
  · (simp_all [hasNat, noDupNat, allLtNat, allLeNat, refIds, findRef, removeRef, countSpinLocks, regKeys, getRegRef, setRegRef, clearReg, invalidateRefId, hasRefIdInRegs, regsPointToLive, initRef, stepRef, runRef, canExit, ValidRefState, refWitnessOps, findRef_mem, findRef_none, findRef_isNone, countSpinLocks_findRef_le, countSpinLocks_removeRef, removeRef_len, removeRef_mem, hasNat_iff, hasNat_f, hasNat_app, countSpinLocks_append, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLeNat_cat, allLeNat_mono, allLtNat_gp, allLeNat_gp, findRef_gs, findRef_gn, removeRef_gm, removeRef_gk, removeRef_findRef_gl, hasNat_mt, hasNat_app_or, countSpinLocks_app_add, noDupNat_refIds_ap_id, noDupNat_refIds_removeRef_id, countSpinLocks_findRef_fle, countSpinLocks_removeRef_frm, findRef_pk, removeRef_noDupNat_ri]; done)
  · (simp_all [hasNat, noDupNat, allLtNat, allLeNat, refIds, findRef, removeRef, countSpinLocks, regKeys, getRegRef, setRegRef, clearReg, invalidateRefId, hasRefIdInRegs, regsPointToLive, initRef, stepRef, runRef, canExit, ValidRefState, refWitnessOps, findRef_mem, findRef_none, findRef_isNone, countSpinLocks_findRef_le, countSpinLocks_removeRef, removeRef_len, removeRef_mem, hasNat_iff, hasNat_f, hasNat_app, countSpinLocks_append, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLeNat_cat, allLeNat_mono, allLtNat_gp, allLeNat_gp, findRef_gs, findRef_gn, removeRef_gm, removeRef_gk, removeRef_findRef_gl, hasNat_mt, hasNat_app_or, countSpinLocks_app_add, noDupNat_refIds_ap_id, noDupNat_refIds_removeRef_id, countSpinLocks_findRef_fle, countSpinLocks_removeRef_frm, findRef_pk, removeRef_noDupNat_ri]; done)
  · (simp_all [hasNat, noDupNat, allLtNat, allLeNat, refIds, findRef, removeRef, countSpinLocks, regKeys, getRegRef, setRegRef, clearReg, invalidateRefId, hasRefIdInRegs, regsPointToLive, initRef, stepRef, runRef, canExit, ValidRefState, refWitnessOps, findRef_mem, findRef_none, findRef_isNone, countSpinLocks_findRef_le, countSpinLocks_removeRef, removeRef_len, removeRef_mem, hasNat_iff, hasNat_f, hasNat_app, countSpinLocks_append, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLeNat_cat, allLeNat_mono, allLtNat_gp, allLeNat_gp, findRef_gs, findRef_gn, removeRef_gm, removeRef_gk, removeRef_findRef_gl, hasNat_mt, hasNat_app_or, countSpinLocks_app_add, noDupNat_refIds_ap_id, noDupNat_refIds_removeRef_id, countSpinLocks_findRef_fle, countSpinLocks_removeRef_frm, findRef_pk, removeRef_noDupNat_ri]; done)
  · rename_i s h c; have c : s.refs = [] := by simpa [canExit] using c
    cases e : s.regRefs with
    | nil => rfl
    | cons a t => obtain ⟨k, v⟩ := a; have q := h.2.2.2.2.1 k v (by rw [e]; simp [getRegRef]); rw [c] at q; cases q
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRef]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, allLtNat, allLeNat, refIds, findRef, removeRef, countSpinLocks, regKeys, getRegRef, setRegRef, clearReg, invalidateRefId, hasRefIdInRegs, regsPointToLive, canExit, findRef_mem, findRef_none, findRef_isNone, countSpinLocks_findRef_le, countSpinLocks_removeRef, removeRef_len, removeRef_mem, hasNat_iff, hasNat_f, hasNat_app, countSpinLocks_append, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLeNat_cat, allLeNat_mono, allLtNat_gp, allLeNat_gp, findRef_gs, findRef_gn, removeRef_gm, removeRef_gk, removeRef_findRef_gl, hasNat_mt, hasNat_app_or, countSpinLocks_app_add, noDupNat_refIds_ap_id, noDupNat_refIds_removeRef_id, countSpinLocks_findRef_fle, countSpinLocks_removeRef_frm, findRef_pk, removeRef_noDupNat_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRef]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, allLtNat, allLeNat, refIds, findRef, removeRef, countSpinLocks, regKeys, getRegRef, setRegRef, clearReg, invalidateRefId, hasRefIdInRegs, regsPointToLive, canExit, findRef_mem, findRef_none, findRef_isNone, countSpinLocks_findRef_le, countSpinLocks_removeRef, removeRef_len, removeRef_mem, hasNat_iff, hasNat_f, hasNat_app, countSpinLocks_append, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLeNat_cat, allLeNat_mono, allLtNat_gp, allLeNat_gp, findRef_gs, findRef_gn, removeRef_gm, removeRef_gk, removeRef_findRef_gl, hasNat_mt, hasNat_app_or, countSpinLocks_app_add, noDupNat_refIds_ap_id, noDupNat_refIds_removeRef_id, countSpinLocks_findRef_fle, countSpinLocks_removeRef_frm, findRef_pk, removeRef_noDupNat_ri]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRef]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, allLtNat, allLeNat, refIds, findRef, removeRef, countSpinLocks, regKeys, getRegRef, setRegRef, clearReg, invalidateRefId, hasRefIdInRegs, regsPointToLive, canExit, findRef_mem, findRef_none, findRef_isNone, countSpinLocks_findRef_le, countSpinLocks_removeRef, removeRef_len, removeRef_mem, hasNat_iff, hasNat_f, hasNat_app, countSpinLocks_append, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLeNat_cat, allLeNat_mono, allLtNat_gp, allLeNat_gp, findRef_gs, findRef_gn, removeRef_gm, removeRef_gk, removeRef_findRef_gl, hasNat_mt, hasNat_app_or, countSpinLocks_app_add, noDupNat_refIds_ap_id, noDupNat_refIds_removeRef_id, countSpinLocks_findRef_fle, countSpinLocks_removeRef_frm, findRef_pk, removeRef_noDupNat_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRef]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, allLtNat, allLeNat, refIds, findRef, removeRef, countSpinLocks, regKeys, getRegRef, setRegRef, clearReg, invalidateRefId, hasRefIdInRegs, regsPointToLive, canExit, findRef_mem, findRef_none, findRef_isNone, countSpinLocks_findRef_le, countSpinLocks_removeRef, removeRef_len, removeRef_mem, hasNat_iff, hasNat_f, hasNat_app, countSpinLocks_append, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLeNat_cat, allLeNat_mono, allLtNat_gp, allLeNat_gp, findRef_gs, findRef_gn, removeRef_gm, removeRef_gk, removeRef_findRef_gl, hasNat_mt, hasNat_app_or, countSpinLocks_app_add, noDupNat_refIds_ap_id, noDupNat_refIds_removeRef_id, countSpinLocks_findRef_fle, countSpinLocks_removeRef_frm, findRef_pk, removeRef_noDupNat_ri]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRef]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, allLtNat, allLeNat, refIds, findRef, removeRef, countSpinLocks, regKeys, getRegRef, setRegRef, clearReg, invalidateRefId, hasRefIdInRegs, regsPointToLive, canExit, findRef_mem, findRef_none, findRef_isNone, countSpinLocks_findRef_le, countSpinLocks_removeRef, removeRef_len, removeRef_mem, hasNat_iff, hasNat_f, hasNat_app, countSpinLocks_append, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLeNat_cat, allLeNat_mono, allLtNat_gp, allLeNat_gp, findRef_gs, findRef_gn, removeRef_gm, removeRef_gk, removeRef_findRef_gl, hasNat_mt, hasNat_app_or, countSpinLocks_app_add, noDupNat_refIds_ap_id, noDupNat_refIds_removeRef_id, countSpinLocks_findRef_fle, countSpinLocks_removeRef_frm, findRef_pk, removeRef_noDupNat_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRef]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, allLtNat, allLeNat, refIds, findRef, removeRef, countSpinLocks, regKeys, getRegRef, setRegRef, clearReg, invalidateRefId, hasRefIdInRegs, regsPointToLive, canExit, findRef_mem, findRef_none, findRef_isNone, countSpinLocks_findRef_le, countSpinLocks_removeRef, removeRef_len, removeRef_mem, hasNat_iff, hasNat_f, hasNat_app, countSpinLocks_append, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLeNat_cat, allLeNat_mono, allLtNat_gp, allLeNat_gp, findRef_gs, findRef_gn, removeRef_gm, removeRef_gk, removeRef_findRef_gl, hasNat_mt, hasNat_app_or, countSpinLocks_app_add, noDupNat_refIds_ap_id, noDupNat_refIds_removeRef_id, countSpinLocks_findRef_fle, countSpinLocks_removeRef_frm, findRef_pk, removeRef_noDupNat_ri]))
  · (with_reducible apply run_ok; first | (simp [ValidRefState, initRef, hasNat, noDupNat, allLtNat, allLeNat, refIds, findRef, removeRef, countSpinLocks, regKeys, getRegRef, setRegRef, clearReg, invalidateRefId, hasRefIdInRegs, regsPointToLive, canExit, findRef_mem, findRef_none, findRef_isNone, countSpinLocks_findRef_le, countSpinLocks_removeRef, removeRef_len, removeRef_mem, hasNat_iff, hasNat_f, hasNat_app, countSpinLocks_append, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLeNat_cat, allLeNat_mono, allLtNat_gp, allLeNat_gp, findRef_gs, findRef_gn, removeRef_gm, removeRef_gk, removeRef_findRef_gl, hasNat_mt, hasNat_app_or, countSpinLocks_app_add, noDupNat_refIds_ap_id, noDupNat_refIds_removeRef_id, countSpinLocks_findRef_fle, countSpinLocks_removeRef_frm, findRef_pk, removeRef_noDupNat_ri]; done) | grind [ValidRefState, initRef, hasNat, noDupNat, allLtNat, allLeNat, refIds, findRef, removeRef, countSpinLocks, regKeys, getRegRef, setRegRef, clearReg, invalidateRefId, hasRefIdInRegs, regsPointToLive, canExit, findRef_mem, findRef_none, findRef_isNone, countSpinLocks_findRef_le, countSpinLocks_removeRef, removeRef_len, removeRef_mem, hasNat_iff, hasNat_f, hasNat_app, countSpinLocks_append, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLeNat_cat, allLeNat_mono, allLtNat_gp, allLeNat_gp, findRef_gs, findRef_gn, removeRef_gm, removeRef_gk, removeRef_findRef_gl, hasNat_mt, hasNat_app_or, countSpinLocks_app_add, noDupNat_refIds_ap_id, noDupNat_refIds_removeRef_id, countSpinLocks_findRef_fle, countSpinLocks_removeRef_frm, findRef_pk, removeRef_noDupNat_ri] | (simp [ValidRefState, initRef, hasNat, noDupNat, allLtNat, allLeNat, refIds, findRef, removeRef, countSpinLocks, regKeys, getRegRef, setRegRef, clearReg, invalidateRefId, hasRefIdInRegs, regsPointToLive, canExit, findRef_mem, findRef_none, findRef_isNone, countSpinLocks_findRef_le, countSpinLocks_removeRef, removeRef_len, removeRef_mem, hasNat_iff, hasNat_f, hasNat_app, countSpinLocks_append, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLeNat_cat, allLeNat_mono, allLtNat_gp, allLeNat_gp, findRef_gs, findRef_gn, removeRef_gm, removeRef_gk, removeRef_findRef_gl, hasNat_mt, hasNat_app_or, countSpinLocks_app_add, noDupNat_refIds_ap_id, noDupNat_refIds_removeRef_id, countSpinLocks_findRef_fle, countSpinLocks_removeRef_frm, findRef_pk, removeRef_noDupNat_ri]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
