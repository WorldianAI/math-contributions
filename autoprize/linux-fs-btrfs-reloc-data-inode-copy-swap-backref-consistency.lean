/-
  AutoPrize (autoprize.org), problem linux-fs-btrfs-reloc-data-inode-copy-swap-backref-consistency
  Accepted 2026-12-31, proof id 61224, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findRelocExt_mem (k : Nat) (l : List DataExtent) (e : DataExtent) (h : findRelocExt k l = some e) : e ∈ l ∧ e.extId = k := by
  induction l <;> first | grind [findRelocExt] | grind (splits := 20) [findRelocExt, Option.isSome]
theorem findRelocExt_none (k : Nat) (l : List DataExtent) (h : findRelocExt k l = none) : ∀ e ∈ l, e.extId ≠ k := by
  induction l <;> first | grind [findRelocExt] | grind (splits := 20) [findRelocExt, Option.isSome]
theorem findRelocExt_isNone (k : Nat) (l : List DataExtent) (h : (findRelocExt k l).isSome = false) : findRelocExt k l = none := by
  induction l <;> first | grind [findRelocExt, Option.isSome] | grind (splits := 20) [findRelocExt, Option.isSome, Option.isSome]
theorem countCopiedOrSwapped_findRelocExt_le (k : Nat) (l : List DataExtent) (e : DataExtent) (h : findRelocExt k l = some e) : ((if e.phase != .orig then 1 else 0)) ≤ countCopiedOrSwapped l := by
  induction l <;> first | grind [findRelocExt, countCopiedOrSwapped] | grind (splits := 20) [findRelocExt, countCopiedOrSwapped, Option.isSome]
theorem countSwapped_findRelocExt_le (k : Nat) (l : List DataExtent) (e : DataExtent) (h : findRelocExt k l = some e) : ((if e.phase == .swapped then 1 else 0)) ≤ countSwapped l := by
  induction l <;> first | grind [findRelocExt, countSwapped] | grind (splits := 20) [findRelocExt, countSwapped, Option.isSome]
theorem findBackref_mem (k : Nat) (l : List BackrefEdge) (e : BackrefEdge) (h : findBackref k l = some e) : e ∈ l ∧ e.extId = k := by
  induction l <;> first | grind [findBackref] | grind (splits := 20) [findBackref, Option.isSome]
theorem findBackref_none (k : Nat) (l : List BackrefEdge) (h : findBackref k l = none) : ∀ e ∈ l, e.extId ≠ k := by
  induction l <;> first | grind [findBackref] | grind (splits := 20) [findBackref, Option.isSome]
theorem findBackref_isNone (k : Nat) (l : List BackrefEdge) (h : (findBackref k l).isSome = false) : findBackref k l = none := by
  induction l <;> first | grind [findBackref, Option.isSome] | grind (splits := 20) [findBackref, Option.isSome, Option.isSome]
theorem countCopiedOrSwapped_append (l m : List DataExtent) : countCopiedOrSwapped (l ++ m) = countCopiedOrSwapped l + countCopiedOrSwapped m := by
  induction l <;> first | grind [countCopiedOrSwapped] | grind (splits := 20) [countCopiedOrSwapped, Option.isSome]
theorem countSwapped_append (l m : List DataExtent) : countSwapped (l ++ m) = countSwapped l + countSwapped m := by
  induction l <;> first | grind [countSwapped] | grind (splits := 20) [countSwapped, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem updateRelocExt_len_le (eid : Nat) (fn : DataExtent → DataExtent) (l : List DataExtent) : (updateRelocExt eid fn l).length ≤ l.length := by
  induction l <;> first | grind [updateRelocExt] | grind (splits := 20) [updateRelocExt, Option.isSome]
theorem updateRelocExt_len_eq (eid : Nat) (fn : DataExtent → DataExtent) (l : List DataExtent) : (updateRelocExt eid fn l).length = l.length := by
  induction l <;> first | grind [updateRelocExt] | grind (splits := 20) [updateRelocExt, Option.isSome]
theorem updateBackref_len_le (eid : Nat) (fn : BackrefEdge → BackrefEdge) (l : List BackrefEdge) : (updateBackref eid fn l).length ≤ l.length := by
  induction l <;> first | grind [updateBackref] | grind (splits := 20) [updateBackref, Option.isSome]
theorem updateBackref_len_eq (eid : Nat) (fn : BackrefEdge → BackrefEdge) (l : List BackrefEdge) : (updateBackref eid fn l).length = l.length := by
  induction l <;> first | grind [updateBackref] | grind (splits := 20) [updateBackref, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findRelocExt_gs (eid : Nat) (l : List DataExtent) (x : DataExtent) (h : findRelocExt eid l = some x) : x ∈ l ∧ (x.extId == eid) := by
  induction l <;> first | grind [findRelocExt] | grind (splits := 20) [findRelocExt, Option.isSome]
theorem findRelocExt_gn (eid : Nat) (l : List DataExtent) (h : findRelocExt eid l = none) : ∀ x ∈ l, ¬(x.extId == eid) := by
  induction l <;> first | grind [findRelocExt] | grind (splits := 20) [findRelocExt, Option.isSome]
theorem findBackref_gs (eid : Nat) (l : List BackrefEdge) (x : BackrefEdge) (h : findBackref eid l = some x) : x ∈ l ∧ (x.extId == eid) := by
  induction l <;> first | grind [findBackref] | grind (splits := 20) [findBackref, Option.isSome]
theorem findBackref_gn (eid : Nat) (l : List BackrefEdge) (h : findBackref eid l = none) : ∀ x ∈ l, ¬(x.extId == eid) := by
  induction l <;> first | grind [findBackref] | grind (splits := 20) [findBackref, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem countCopiedOrSwapped_app_add  (l m : List DataExtent) : countCopiedOrSwapped  (l ++ m) = countCopiedOrSwapped  l + countCopiedOrSwapped  m := by
  induction l <;> first | grind [countCopiedOrSwapped] | grind (splits := 20) [countCopiedOrSwapped, Option.isSome]
theorem countSwapped_app_add  (l m : List DataExtent) : countSwapped  (l ++ m) = countSwapped  l + countSwapped  m := by
  induction l <;> first | grind [countSwapped] | grind (splits := 20) [countSwapped, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_extId_ap_id (a : DataExtent) (l : List DataExtent) (h : NoDupNat (l.map (·.extId))) (h2 : ∀ x ∈ l, x.extId ≠ a.extId) : NoDupNat ((l ++ [a]).map (·.extId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateRelocExt_extId_s_hh (eid : Nat) (fn : DataExtent → DataExtent) (l : List DataExtent) (hf_fn : ∀ x, (fn x).extId = x.extId) : ((updateRelocExt eid fn l).map (·.extId)).Sublist (l.map (·.extId)) := by
  induction l with
  | nil => simp [updateRelocExt]
  | cons a0 t ih =>
    simp only [updateRelocExt, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_extId_updateRelocExt_id (eid : Nat) (fn : DataExtent → DataExtent) (l : List DataExtent) (hf_fn : ∀ x, (fn x).extId = x.extId) (h : NoDupNat (l.map (·.extId))) : NoDupNat ((updateRelocExt eid fn l).map (·.extId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateRelocExt_extId_s_hh eid fn l hf_fn)
theorem updateBackref_extId_s_hh (eid : Nat) (fn : BackrefEdge → BackrefEdge) (l : List BackrefEdge) (hf_fn : ∀ x, (fn x).extId = x.extId) : ((updateBackref eid fn l).map (·.extId)).Sublist (l.map (·.extId)) := by
  induction l with
  | nil => simp [updateBackref]
  | cons a0 t ih =>
    simp only [updateBackref, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_extId_updateBackref_id (eid : Nat) (fn : BackrefEdge → BackrefEdge) (l : List BackrefEdge) (hf_fn : ∀ x, (fn x).extId = x.extId) (h : NoDupNat (l.map (·.extId))) : NoDupNat ((updateBackref eid fn l).map (·.extId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateBackref_extId_s_hh eid fn l hf_fn)
theorem countCopiedOrSwapped_findRelocExt_fle  (k0 : Nat) (l0 : List DataExtent) (e0 : DataExtent) (h : findRelocExt k0 l0 = some e0) : (if e0.phase != .orig then 1 else 0) ≤ countCopiedOrSwapped l0 := by
  induction l0 with
  | nil => simp [findRelocExt] at h
  | cons a0 t0 ih =>
    simp only [findRelocExt] at h; split at h
    · cases h; simp only [countCopiedOrSwapped]; omega
    · have := ih h; simp only [countCopiedOrSwapped]; omega
theorem countSwapped_findRelocExt_fle  (k0 : Nat) (l0 : List DataExtent) (e0 : DataExtent) (h : findRelocExt k0 l0 = some e0) : (if e0.phase == .swapped then 1 else 0) ≤ countSwapped l0 := by
  induction l0 with
  | nil => simp [findRelocExt] at h
  | cons a0 t0 ih =>
    simp only [findRelocExt] at h; split at h
    · cases h; simp only [countSwapped]; omega
    · have := ih h; simp only [countSwapped]; omega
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
theorem NoDupNat_DataExtent_extId_uq_hh (l : List DataExtent) (hn : NoDupNat (l.map (·.extId))) (x y : DataExtent) (hx : x ∈ l) (hy : y ∈ l) (e : x.extId = y.extId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_DataExtent_extId_ax_hh (l : List DataExtent) (a : DataExtent) (hn : NoDupNat (l.map (·.extId))) (h : ∀ y ∈ l, y.extId ≠ a.extId) : NoDupNat ((l ++ [a]).map (·.extId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_BackrefEdge_extId_uq_hh (l : List BackrefEdge) (hn : NoDupNat (l.map (·.extId))) (x y : BackrefEdge) (hx : x ∈ l) (hy : y ∈ l) (e : x.extId = y.extId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_BackrefEdge_extId_ax_hh (l : List BackrefEdge) (a : BackrefEdge) (hn : NoDupNat (l.map (·.extId))) (h : ∀ y ∈ l, y.extId ≠ a.extId) : NoDupNat ((l ++ [a]).map (·.extId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updateRelocExt_yw (eid0 : Nat) (fn0 : DataExtent → DataExtent) (l : List DataExtent) (x : DataExtent) (h : x ∈ updateRelocExt eid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.extId = eid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateRelocExt] at h
  | cons a0 t ih => simp only [updateRelocExt] at h; grind
theorem updateRelocExt_yz_hh (eid0 : Nat) (fn0 : DataExtent → DataExtent) (l : List DataExtent) (h : ∀ y ∈ l, y.extId ≠ eid0) : updateRelocExt eid0 fn0 l = l := by
  induction l with
  | nil => simp [updateRelocExt]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateRelocExt, *]
theorem updateRelocExt_extId_yk_hh (eid0 : Nat) (fn0 : DataExtent → DataExtent) (l : List DataExtent) (hf : ∀ y, (fn0 y).extId = y.extId) (hn : (l.map (·.extId)).Nodup) (x : DataExtent) (h : x ∈ updateRelocExt eid0 fn0 l) : (x ∈ l ∧ x.extId ≠ eid0) ∨ ∃ y ∈ l, y.extId = eid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateRelocExt] at h
  | cons a0 t ih => have hz := updateRelocExt_yz_hh eid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateRelocExt] at h; grind
theorem countCopiedOrSwapped_updateRelocExt_ym_hh  (eid0 : Nat) (fn0 : DataExtent → DataExtent) (l : List DataExtent) (e : DataExtent) (hn : (l.map (·.extId)).Nodup) (hm : e ∈ l) (hk : e.extId = eid0) : countCopiedOrSwapped  (updateRelocExt eid0 fn0 l) + countCopiedOrSwapped  [e] = countCopiedOrSwapped  l + countCopiedOrSwapped  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateRelocExt_yz_hh eid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateRelocExt, countCopiedOrSwapped, w, hk]; try omega
    · have := i g; have c : ¬ (a0.extId = eid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateRelocExt, countCopiedOrSwapped, c] at *; omega
theorem countCopiedOrSwapped_updateRelocExt_NoDupNat_yp_hh  (eid0 : Nat) (fn0 : DataExtent → DataExtent) (l : List DataExtent) (e : DataExtent) (hn : NoDupNat (l.map (·.extId))) (hm : e ∈ l) (hk : e.extId = eid0) : countCopiedOrSwapped  (updateRelocExt eid0 fn0 l) + countCopiedOrSwapped  [e] = countCopiedOrSwapped  l + countCopiedOrSwapped  [fn0 e] := by
  rw [NoDupNat_n_hh] at hn; exact countCopiedOrSwapped_updateRelocExt_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countCopiedOrSwapped_updateRelocExt_NoDupNat_yp_hh => countCopiedOrSwapped  (updateRelocExt eid0 fn0 l), e ∈ l
theorem countSwapped_updateRelocExt_ym_hh  (eid0 : Nat) (fn0 : DataExtent → DataExtent) (l : List DataExtent) (e : DataExtent) (hn : (l.map (·.extId)).Nodup) (hm : e ∈ l) (hk : e.extId = eid0) : countSwapped  (updateRelocExt eid0 fn0 l) + countSwapped  [e] = countSwapped  l + countSwapped  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateRelocExt_yz_hh eid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateRelocExt, countSwapped, w, hk]; try omega
    · have := i g; have c : ¬ (a0.extId = eid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateRelocExt, countSwapped, c] at *; omega
theorem countSwapped_updateRelocExt_NoDupNat_yp_hh  (eid0 : Nat) (fn0 : DataExtent → DataExtent) (l : List DataExtent) (e : DataExtent) (hn : NoDupNat (l.map (·.extId))) (hm : e ∈ l) (hk : e.extId = eid0) : countSwapped  (updateRelocExt eid0 fn0 l) + countSwapped  [e] = countSwapped  l + countSwapped  [fn0 e] := by
  rw [NoDupNat_n_hh] at hn; exact countSwapped_updateRelocExt_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countSwapped_updateRelocExt_NoDupNat_yp_hh => countSwapped  (updateRelocExt eid0 fn0 l), e ∈ l
theorem updateRelocExt_findRelocExt_fs (eid0 : Nat) (fn0 : DataExtent → DataExtent) (l : List DataExtent) (hf : ∀ y, (fn0 y).extId = y.extId) : findRelocExt eid0 (updateRelocExt eid0 fn0 l) = (findRelocExt eid0 l).map fn0 := by
  induction l with
  | nil => simp [updateRelocExt, findRelocExt]
  | cons a0 t ih => by_cases c : a0.extId = eid0 <;> simp [updateRelocExt, findRelocExt, c, hf, ih]
theorem updateRelocExt_findRelocExt_fo (eid0 : Nat) (fn0 : DataExtent → DataExtent) (l : List DataExtent) (j : Nat) (hf : ∀ y, (fn0 y).extId = y.extId) (hj : j ≠ eid0) : findRelocExt j (updateRelocExt eid0 fn0 l) = findRelocExt j l := by
  induction l with
  | nil => simp [updateRelocExt, findRelocExt]
  | cons a0 t ih => by_cases c : a0.extId = eid0 <;> by_cases c2 : a0.extId = j <;> first | (simp [updateRelocExt, findRelocExt, c, c2, hf, ih]; done) | (simp [updateRelocExt, findRelocExt, c, c2, hf, ih] <;> simp_all; done) | grind [updateRelocExt, findRelocExt]
theorem updateRelocExt_NoDupNat_yi_hh (eid0 : Nat) (fn0 : DataExtent → DataExtent) (l : List DataExtent) (y : DataExtent) (hn : NoDupNat (l.map (·.extId))) (h : y ∈ l) : (y ∈ updateRelocExt eid0 fn0 l ∧ y.extId ≠ eid0) ∨ (fn0 y ∈ updateRelocExt eid0 fn0 l ∧ y.extId = eid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateRelocExt_yz_hh eid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.extId = eid0
      · exact Or.inr ⟨by simp [updateRelocExt, c], c⟩
      · exact Or.inl ⟨by simp [updateRelocExt, c], c⟩
    · by_cases c : a0.extId = eid0
      · have e : y.extId ≠ eid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateRelocExt, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateRelocExt, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateRelocExt, c, q.1], q.2⟩
grind_pattern updateRelocExt_NoDupNat_yi_hh => updateRelocExt eid0 fn0 l, y ∈ l
theorem updateRelocExt_NoDupNat_ye_hh (eid0 : Nat) (fn0 : DataExtent → DataExtent) (l : List DataExtent) (e x : DataExtent) (hf : ∀ y, (fn0 y).extId = y.extId) (hn : NoDupNat (l.map (·.extId))) (hm : e ∈ l) (hk : e.extId = eid0) (h : x ∈ updateRelocExt eid0 fn0 l) : (x ∈ l ∧ x.extId ≠ eid0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateRelocExt_extId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_DataExtent_extId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateRelocExt_NoDupNat_ye_hh => x ∈ updateRelocExt eid0 fn0 l, e ∈ l
theorem updateRelocExt_NoDupNat_yk (eid0 : Nat) (fn0 : DataExtent → DataExtent) (l : List DataExtent) (hf : ∀ y, (fn0 y).extId = y.extId) (hn : NoDupNat (l.map (·.extId))) (x : DataExtent) (h : x ∈ updateRelocExt eid0 fn0 l) : (x ∈ l ∧ x.extId ≠ eid0) ∨ ∃ y ∈ l, y.extId = eid0 ∧ x = fn0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateRelocExt_extId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem updateBackref_yw (eid0 : Nat) (fn0 : BackrefEdge → BackrefEdge) (l : List BackrefEdge) (x : BackrefEdge) (h : x ∈ updateBackref eid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.extId = eid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateBackref] at h
  | cons a0 t ih => simp only [updateBackref] at h; grind
theorem updateBackref_yz_hh (eid0 : Nat) (fn0 : BackrefEdge → BackrefEdge) (l : List BackrefEdge) (h : ∀ y ∈ l, y.extId ≠ eid0) : updateBackref eid0 fn0 l = l := by
  induction l with
  | nil => simp [updateBackref]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateBackref, *]
theorem updateBackref_extId_yk_hh (eid0 : Nat) (fn0 : BackrefEdge → BackrefEdge) (l : List BackrefEdge) (hf : ∀ y, (fn0 y).extId = y.extId) (hn : (l.map (·.extId)).Nodup) (x : BackrefEdge) (h : x ∈ updateBackref eid0 fn0 l) : (x ∈ l ∧ x.extId ≠ eid0) ∨ ∃ y ∈ l, y.extId = eid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateBackref] at h
  | cons a0 t ih => have hz := updateBackref_yz_hh eid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateBackref] at h; grind
theorem updateBackref_findBackref_fs (eid0 : Nat) (fn0 : BackrefEdge → BackrefEdge) (l : List BackrefEdge) (hf : ∀ y, (fn0 y).extId = y.extId) : findBackref eid0 (updateBackref eid0 fn0 l) = (findBackref eid0 l).map fn0 := by
  induction l with
  | nil => simp [updateBackref, findBackref]
  | cons a0 t ih => by_cases c : a0.extId = eid0 <;> simp [updateBackref, findBackref, c, hf, ih]
theorem updateBackref_findBackref_fo (eid0 : Nat) (fn0 : BackrefEdge → BackrefEdge) (l : List BackrefEdge) (j : Nat) (hf : ∀ y, (fn0 y).extId = y.extId) (hj : j ≠ eid0) : findBackref j (updateBackref eid0 fn0 l) = findBackref j l := by
  induction l with
  | nil => simp [updateBackref, findBackref]
  | cons a0 t ih => by_cases c : a0.extId = eid0 <;> by_cases c2 : a0.extId = j <;> first | (simp [updateBackref, findBackref, c, c2, hf, ih]; done) | (simp [updateBackref, findBackref, c, c2, hf, ih] <;> simp_all; done) | grind [updateBackref, findBackref]
theorem updateBackref_NoDupNat_yi_hh (eid0 : Nat) (fn0 : BackrefEdge → BackrefEdge) (l : List BackrefEdge) (y : BackrefEdge) (hn : NoDupNat (l.map (·.extId))) (h : y ∈ l) : (y ∈ updateBackref eid0 fn0 l ∧ y.extId ≠ eid0) ∨ (fn0 y ∈ updateBackref eid0 fn0 l ∧ y.extId = eid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateBackref_yz_hh eid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.extId = eid0
      · exact Or.inr ⟨by simp [updateBackref, c], c⟩
      · exact Or.inl ⟨by simp [updateBackref, c], c⟩
    · by_cases c : a0.extId = eid0
      · have e : y.extId ≠ eid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateBackref, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateBackref, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateBackref, c, q.1], q.2⟩
grind_pattern updateBackref_NoDupNat_yi_hh => updateBackref eid0 fn0 l, y ∈ l
theorem updateBackref_NoDupNat_ye_hh (eid0 : Nat) (fn0 : BackrefEdge → BackrefEdge) (l : List BackrefEdge) (e x : BackrefEdge) (hf : ∀ y, (fn0 y).extId = y.extId) (hn : NoDupNat (l.map (·.extId))) (hm : e ∈ l) (hk : e.extId = eid0) (h : x ∈ updateBackref eid0 fn0 l) : (x ∈ l ∧ x.extId ≠ eid0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateBackref_extId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_BackrefEdge_extId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateBackref_NoDupNat_ye_hh => x ∈ updateBackref eid0 fn0 l, e ∈ l
theorem updateBackref_NoDupNat_yk (eid0 : Nat) (fn0 : BackrefEdge → BackrefEdge) (l : List BackrefEdge) (hf : ∀ y, (fn0 y).extId = y.extId) (hn : NoDupNat (l.map (·.extId))) (x : BackrefEdge) (h : x ∈ updateBackref eid0 fn0 l) : (x ∈ l ∧ x.extId ≠ eid0) ∨ ∃ y ∈ l, y.extId = eid0 ∧ x = fn0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateBackref_extId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findRelocExt_pk_hh (eid0 : Nat) (l : List DataExtent) (e : DataExtent) (h : findRelocExt eid0 l = some e) : e ∈ l ∧ (e.extId == eid0) := by
  induction l generalizing e with
  | nil => simp [findRelocExt] at h
  | cons a0 t ih => first | grind [findRelocExt] | (simp only [findRelocExt] at h; (repeat' split at h) <;> grind)
grind_pattern findRelocExt_pk_hh => findRelocExt eid0 l, some e
theorem findRelocExt_pk (eid0 : Nat) (l : List DataExtent) (e : DataExtent) (h : findRelocExt eid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findRelocExt] at h
  | cons a0 t ih => first | grind [findRelocExt] | (simp only [findRelocExt] at h; (repeat' split at h) <;> grind)
theorem findBackref_pk_hh (eid0 : Nat) (l : List BackrefEdge) (e : BackrefEdge) (h : findBackref eid0 l = some e) : e ∈ l ∧ (e.extId == eid0) := by
  induction l generalizing e with
  | nil => simp [findBackref] at h
  | cons a0 t ih => first | grind [findBackref] | (simp only [findBackref] at h; (repeat' split at h) <;> grind)
grind_pattern findBackref_pk_hh => findBackref eid0 l, some e
theorem findBackref_pk (eid0 : Nat) (l : List BackrefEdge) (e : BackrefEdge) (h : findBackref eid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findBackref] at h
  | cons a0 t ih => first | grind [findBackref] | (simp only [findBackref] at h; (repeat' split at h) <;> grind)
theorem countCopiedOrSwapped_ml_hh  (l : List DataExtent) (e : DataExtent) (h : e ∈ l) : countCopiedOrSwapped  [e] ≤ countCopiedOrSwapped  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countCopiedOrSwapped]; omega
                    · have := ih g; simp only [countCopiedOrSwapped] at *; omega
grind_pattern countCopiedOrSwapped_ml_hh => countCopiedOrSwapped  l, e ∈ l
theorem countSwapped_ml_hh  (l : List DataExtent) (e : DataExtent) (h : e ∈ l) : countSwapped  [e] ≤ countSwapped  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countSwapped]; omega
                    · have := ih g; simp only [countSwapped] at *; omega
grind_pattern countSwapped_ml_hh => countSwapped  l, e ∈ l
theorem updateRelocExt_mp_hh (eid0 : Nat) (fn0 : DataExtent → DataExtent) (l : List DataExtent) : updateRelocExt eid0 fn0 l = l.map (fun y => (if y.extId == eid0 then fn0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updateRelocExt, List.map_cons, ih]
theorem updateRelocExt_mp_e_hh (eid0 : Nat) (fn0 : DataExtent → DataExtent) (l : List DataExtent) (x : DataExtent) (h : x ∈ updateRelocExt eid0 fn0 l) : ∃ y ∈ l, x = (if y.extId == eid0 then fn0 y else y) := by
  rw [updateRelocExt_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern updateRelocExt_mp_e_hh => x ∈ updateRelocExt eid0 fn0 l
theorem updateBackref_mp_hh (eid0 : Nat) (fn0 : BackrefEdge → BackrefEdge) (l : List BackrefEdge) : updateBackref eid0 fn0 l = l.map (fun y => (if y.extId == eid0 then fn0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updateBackref, List.map_cons, ih]
theorem updateBackref_mp_e_hh (eid0 : Nat) (fn0 : BackrefEdge → BackrefEdge) (l : List BackrefEdge) (x : BackrefEdge) (h : x ∈ updateBackref eid0 fn0 l) : ∃ y ∈ l, x = (if y.extId == eid0 then fn0 y else y) := by
  rw [updateBackref_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern updateBackref_mp_e_hh => x ∈ updateBackref eid0 fn0 l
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
def cn (g : DataExtent → Nat) : List DataExtent → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : DataExtent → Nat) (l : List DataExtent) (x : DataExtent) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem uo (i : Nat) (f : DataExtent → DataExtent) (l : List DataExtent) (h : i ∉ l.map (·.extId)) : updateRelocExt i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [updateRelocExt]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem ku (i : Nat) (f : DataExtent → DataExtent) (l : List DataExtent) (p : DataExtent) (h : findRelocExt i l = some p) (n : NoDupNat (l.map (·.extId))) (hk : (f p).extId = p.extId) : (p ∈ l ∧ p.extId = i) ∧ (updateRelocExt i f l).map (·.extId) = l.map (·.extId) ∧ (∀ x ∈ updateRelocExt i f l, x = f p ∨ (x ∈ l ∧ x.extId ≠ i)) ∧ (∀ g : DataExtent → Nat, cn g (updateRelocExt i f l) + g p = cn g l + g (f p)) ∧ findRelocExt i (updateRelocExt i f l) = some (f p) ∧ f p ∈ updateRelocExt i f l ∧ ∀ y ∈ l, y.extId ≠ i → y ∈ updateRelocExt i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findRelocExt] at h; simp only [updateRelocExt]; split at h
    · rename_i z; cases h; have z' : p.extId = i := by simpa using z
      rw [if_pos z, uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [findRelocExt]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.extId ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [findRelocExt]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem gn (i : Nat) (l : List DataExtent) (h : findRelocExt i l = none) : ∀ r ∈ l, r.extId ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [findRelocExt] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List DataExtent) (h : findRelocExt i l = none) : i ∉ l.map (·.extId) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem mf (l : List DataExtent) (h : NoDupNat (l.map (·.extId))) (d : DataExtent) (m : d ∈ l) : findRelocExt d.extId l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [findRelocExt]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
def t_cn (g : BackrefEdge → Nat) : List BackrefEdge → Nat | [] => 0 | b :: r => g b + t_cn g r
theorem t_ca (g : BackrefEdge → Nat) (l : List BackrefEdge) (x : BackrefEdge) : t_cn g (l ++ [x]) = t_cn g l + g x := by
  induction l with
  | nil => simp [t_cn]
  | cons a t ih => simp only [List.cons_append, t_cn, ih]; omega
theorem t_uo (i : Nat) (f : BackrefEdge → BackrefEdge) (l : List BackrefEdge) (h : i ∉ l.map (·.extId)) : updateBackref i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [updateBackref]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem t_ku (i : Nat) (f : BackrefEdge → BackrefEdge) (l : List BackrefEdge) (p : BackrefEdge) (h : findBackref i l = some p) (n : NoDupNat (l.map (·.extId))) (hk : (f p).extId = p.extId) : (p ∈ l ∧ p.extId = i) ∧ (updateBackref i f l).map (·.extId) = l.map (·.extId) ∧ (∀ x ∈ updateBackref i f l, x = f p ∨ (x ∈ l ∧ x.extId ≠ i)) ∧ (∀ g : BackrefEdge → Nat, t_cn g (updateBackref i f l) + g p = t_cn g l + g (f p)) ∧ findBackref i (updateBackref i f l) = some (f p) ∧ f p ∈ updateBackref i f l ∧ ∀ y ∈ l, y.extId ≠ i → y ∈ updateBackref i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findBackref] at h; simp only [updateBackref]; split at h
    · rename_i z; cases h; have z' : p.extId = i := by simpa using z
      rw [if_pos z, t_uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [t_cn]; omega, by simp only [findBackref]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.extId ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [t_cn]; omega, by simp only [findBackref]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem t_mf (l : List BackrefEdge) (h : NoDupNat (l.map (·.extId))) (d : BackrefEdge) (m : d ∈ l) : findBackref d.extId l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [findBackref]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
theorem t_un (l : List BackrefEdge) (h : NoDupNat (l.map (·.extId))) (a b : BackrefEdge) (ha : a ∈ l) (hb : b ∈ l) (e : a.extId = b.extId) : a = b := by
  have p := t_mf l h a ha; rw [e, t_mf l h b hb] at p; cases p; rfl
theorem bp (a b : ExtentPhase) : (a == b) = decide (a = b) := by cases a <;> cases b <;> rfl
def J (e : DataExtent) : Nat := if e.phase != .orig then 1 else 0
def I (e : DataExtent) : Nat := if e.phase == .swapped then 1 else 0
theorem s1 (l : List DataExtent) : countCopiedOrSwapped l = cn J l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [countCopiedOrSwapped, cn, ih, J]
theorem s2 (l : List DataExtent) : countSwapped l = cn I l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [countSwapped, cn, ih, I]
theorem sl (l : List DataExtent) : countSwapped l ≤ countCopiedOrSwapped l ∧ countCopiedOrSwapped l ≤ l.length := by
  induction l with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons p r ih => simp only [countSwapped, countCopiedOrSwapped, List.length_cons, bne, bp]; cases p.phase <;> simp <;> omega
def G (ro : Bool) (e : DataExtent) : Prop := e.origBytenr > 0 ∧ e.numBytes > 0 ∧ (e.phase = .orig → e.relocBytenr = 0) ∧ (e.phase ≠ .orig → e.relocBytenr > 0 ∧ e.relocBytenr ≠ e.origBytenr ∧ e.relocDataVal = e.dataVal ∧ ro = true)
def R (l : List BackrefEdge) (e : DataExtent) : Prop := ∃ br ∈ l, br.extId = e.extId ∧ br.treeRoot = e.ownerRoot ∧ br.pointsToBytenr = (if e.phase == .swapped then e.relocBytenr else e.origBytenr)
theorem fin (g : Nat) (ro ra fr : Bool) (l : List DataExtent) (b : List BackrefEdge) (c d r : Nat) (h1 : NoDupNat (l.map (·.extId))) (h2 : NoDupNat (b.map (·.extId))) (h3 : c = countCopiedOrSwapped l) (h4 : d = countSwapped l) (h5 : fr = true → ro = true ∧ ra = false ∧ ∀ e ∈ l, e.phase = .swapped) (h6 : ∀ x ∈ b, ∃ e ∈ l, e.extId = x.extId) (h7 : ∀ e ∈ l, G ro e ∧ R b e) : ValidReloc ⟨g, ro, ra, fr, l, b, c, d, r⟩ :=
  ⟨h1, h2, h3, h4, by rw [h3, h4]; exact (sl l).1, by rw [h3]; exact (sl l).2, h5, h6, fun e m => ⟨(h7 e m).1.1, (h7 e m).1.2.1, (h7 e m).1.2.2.1, (h7 e m).1.2.2.2, (h7 e m).2⟩⟩
theorem step_ok (s : BtrfsRelocState) (o : RelocOp) (h : ValidReloc s) : ValidReloc (stepReloc s o) := by
  obtain ⟨h1, h2, h3, h4, -, -, h5, h6, h7⟩ := id h
  have h8 : ∀ e ∈ s.extents, G s.bgReadOnly e ∧ R s.backrefs e := fun e m => ⟨⟨(h7 e m).1, (h7 e m).2.1, (h7 e m).2.2.1, (h7 e m).2.2.2.1⟩, (h7 e m).2.2.2.2⟩
  have E : ∀ l : List DataExtent, l.map (·.extId) = s.extents.map (·.extId) → ∀ x ∈ s.backrefs, ∃ e ∈ l, e.extId = x.extId := fun l q x m => by
    have := List.mem_map.2 (h6 x m); rw [← q] at this; exact List.mem_map.1 this
  cases o with
  | addOrigExtent i a n v r =>
    simp only [stepReloc]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, beq_iff_eq] at z; obtain ⟨⟨⟨⟨z1, z2⟩, z3⟩, z4⟩, z5⟩ := z
      have g := gk _ _ (oi _ (Bool.eq_false_iff.2 z5))
      refine fin _ _ _ _ _ _ _ _ _ ⟨g, h1⟩ ⟨fun m => ?_, h2⟩ (by simp only [countCopiedOrSwapped, bne, bp]; simp; exact h3) (by simp only [countSwapped, bp]; simp; exact h4) (fun k => absurd k z2) (fun x m => ?_) fun x m => ?_
      · obtain ⟨x, m, q⟩ := List.mem_map.1 m; obtain ⟨e, e1, e2⟩ := h6 x m; exact g (List.mem_map.2 ⟨e, e1, e2.trans q⟩)
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact ⟨_, List.mem_cons_self, rfl⟩
        · obtain ⟨e, e1, e2⟩ := h6 x m; exact ⟨e, List.mem_cons_of_mem _ e1, e2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact ⟨⟨Nat.pos_of_ne_zero z3, Nat.pos_of_ne_zero z4, fun _ => rfl, fun k => absurd rfl k⟩, _, List.mem_cons_self, rfl, rfl, rfl⟩
        · obtain ⟨p, b, b1, b2⟩ := h8 x m; exact ⟨p, b, List.mem_cons_of_mem _ b1, b2⟩
  | markBgReadOnly =>
    simp only [stepReloc]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or] at z
      exact fin _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 (fun k => absurd k z.2) h6 fun x m => ⟨⟨(h8 x m).1.1, (h8 x m).1.2.1, (h8 x m).1.2.2.1, fun k => absurd ((h8 x m).1.2.2.2 k).2.2.2 z.1⟩, (h8 x m).2⟩
  | copyToDataRelocInode i a =>
    simp only [stepReloc]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false, beq_iff_eq] at z; obtain ⟨⟨⟨z1, z2⟩, z3⟩, z4⟩ := z; split
      · exact h
      · rename_i e g; split
        · exact h
        · rename_i y; simp only [Bool.or_eq_true, not_or, beq_iff_eq] at y; have y1 : e.phase = .orig := by simpa [bne, bp] using y.1
          obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku i (fun x => { x with relocBytenr := a, relocDataVal := x.dataVal, phase := .copiedToReloc }) _ e g h1 rfl
          have c1 := a4 J; have c2 := a4 I; simp only [J, I, bne, bp, y1] at c1 c2; simp at c1 c2; rw [s1] at h3; rw [s2] at h4
          refine fin _ _ _ _ _ _ _ _ _ (by rw [a2]; exact h1) h2 (by rw [s1, h3]; exact c1.symm) (by rw [s2, h4]; exact c2.symm) (fun k => absurd k z3) (E _ a2) fun x m => ?_
          rcases a3 x m with q | q
          · obtain ⟨⟨p1, p2, p3, p4⟩, b, b1, b2, b3, b4⟩ := h8 e a1; rw [q]; rw [y1] at b4
            exact ⟨⟨p1, p2, fun k => (by cases k), fun _ => ⟨Nat.pos_of_ne_zero z4, y.2, rfl, z1⟩⟩, b, b1, b2, b3, b4⟩
          · exact h8 x q.1
  | swapRelocRoot i =>
    simp only [stepReloc]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or] at z; split
      · exact h
      · rename_i e g; split
        · exact h
        · rename_i y; have y1 : e.phase = .copiedToReloc := by simpa [bne, bp] using y
          obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku i (fun x => { x with phase := .swapped }) _ e g h1 rfl
          obtain ⟨⟨p1, p2, p3, p4⟩, b, b1, b2, b3, b4⟩ := h8 e a1; have bf := t_mf _ h2 b b1; rw [b2, a0] at bf
          obtain ⟨⟨d1, d0⟩, d2, d3, d4, d5, d6, d7⟩ := t_ku i (fun b => { b with pointsToBytenr := e.relocBytenr }) _ b bf h2 rfl
          have c1 := a4 J; have c2 := a4 I; simp only [J, I, bne, bp, y1] at c1 c2; simp at c1 c2; rw [s1] at h3; rw [s2] at h4
          refine fin _ _ _ _ _ _ _ _ _ (by rw [a2]; exact h1) (by rw [d2]; exact h2) (by rw [s1, h3]; exact c1.symm) (by rw [s2, h4]; exact c2.symm) (fun k => absurd k z.2) (fun x m => ?_) fun x m => ?_
          · rcases d3 x m with q | q
            · rw [q]; exact E _ a2 b b1
            · exact E _ a2 x q.1
          · rcases a3 x m with q | ⟨q, n⟩
            · rw [q]; exact ⟨⟨p1, p2, fun k => (by cases k), fun _ => p4 (by rw [y1]; simp)⟩, _, d6, b2, b3, rfl⟩
            · obtain ⟨p, u, u1, u2, u3⟩ := h8 x q; exact ⟨p, u, d7 u u1 (by rw [u2]; exact n), u2, u3⟩
  | freeOldBlockGroup =>
    simp only [stepReloc]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, bp, decide_eq_true_eq] at z
      exact fin _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 (fun _ => ⟨z.1.1, rfl, z.2⟩) h6 h8
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint cn
--nohint ca
--nohint uo
--nohint ku
--nohint gn
--nohint gk
--nohint mf
--nohint t_cn
--nohint t_ca
--nohint t_uo
--nohint t_ku
--nohint t_mf
--nohint t_un
--nohint bp
--nohint J
--nohint I
--nohint s1
--nohint s2
--nohint sl
--nohint G
--nohint R
--nohint fin



theorem run_ok (ops : List RelocOp) : ∀ s, ValidReloc s → ValidReloc (runReloc s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (bgId : Nat) : ValidReloc (initReloc bgId) := by
  first | (simp [ValidReloc, initReloc, NoDupNat, findRelocExt, updateRelocExt, findBackref, updateBackref, countCopiedOrSwapped, countSwapped, findRelocExt_mem, findRelocExt_none, findRelocExt_isNone, countCopiedOrSwapped_findRelocExt_le, countSwapped_findRelocExt_le, findBackref_mem, findBackref_none, findBackref_isNone, countCopiedOrSwapped_append, countSwapped_append, NoDupNat_append, updateRelocExt_len_le, updateRelocExt_len_eq, updateBackref_len_le, updateBackref_len_eq, NoDupNat_app, NoDupNat_cat, findRelocExt_gs, findRelocExt_gn, findBackref_gs, findBackref_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countCopiedOrSwapped_app_add, countSwapped_app_add, NoDupNat_extId_ap_id, NoDupNat_extId_updateRelocExt_id, NoDupNat_extId_updateBackref_id, countCopiedOrSwapped_findRelocExt_fle, countSwapped_findRelocExt_fle, updateRelocExt_yw, updateRelocExt_findRelocExt_fs, updateRelocExt_findRelocExt_fo, updateRelocExt_NoDupNat_yk, updateBackref_yw, updateBackref_findBackref_fs, updateBackref_findBackref_fo, updateBackref_NoDupNat_yk, findRelocExt_pk, findBackref_pk]; done) | grind [ValidReloc, initReloc, NoDupNat, findRelocExt, updateRelocExt, findBackref, updateBackref, countCopiedOrSwapped, countSwapped, findRelocExt_mem, findRelocExt_none, findRelocExt_isNone, countCopiedOrSwapped_findRelocExt_le, countSwapped_findRelocExt_le, findBackref_mem, findBackref_none, findBackref_isNone, countCopiedOrSwapped_append, countSwapped_append, NoDupNat_append, updateRelocExt_len_le, updateRelocExt_len_eq, updateBackref_len_le, updateBackref_len_eq, NoDupNat_app, NoDupNat_cat, findRelocExt_gs, findRelocExt_gn, findBackref_gs, findBackref_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countCopiedOrSwapped_app_add, countSwapped_app_add, NoDupNat_extId_ap_id, NoDupNat_extId_updateRelocExt_id, NoDupNat_extId_updateBackref_id, countCopiedOrSwapped_findRelocExt_fle, countSwapped_findRelocExt_fle, updateRelocExt_yw, updateRelocExt_findRelocExt_fs, updateRelocExt_findRelocExt_fo, updateRelocExt_NoDupNat_yk, updateBackref_yw, updateBackref_findBackref_fs, updateBackref_findBackref_fo, updateBackref_NoDupNat_yk, findRelocExt_pk, findBackref_pk] | (simp [ValidReloc, initReloc, NoDupNat, findRelocExt, updateRelocExt, findBackref, updateBackref, countCopiedOrSwapped, countSwapped, findRelocExt_mem, findRelocExt_none, findRelocExt_isNone, countCopiedOrSwapped_findRelocExt_le, countSwapped_findRelocExt_le, findBackref_mem, findBackref_none, findBackref_isNone, countCopiedOrSwapped_append, countSwapped_append, NoDupNat_append, updateRelocExt_len_le, updateRelocExt_len_eq, updateBackref_len_le, updateBackref_len_eq, NoDupNat_app, NoDupNat_cat, findRelocExt_gs, findRelocExt_gn, findBackref_gs, findBackref_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countCopiedOrSwapped_app_add, countSwapped_app_add, NoDupNat_extId_ap_id, NoDupNat_extId_updateRelocExt_id, NoDupNat_extId_updateBackref_id, countCopiedOrSwapped_findRelocExt_fle, countSwapped_findRelocExt_fle, updateRelocExt_yw, updateRelocExt_findRelocExt_fs, updateRelocExt_findRelocExt_fo, updateRelocExt_NoDupNat_yk, updateBackref_yw, updateBackref_findBackref_fs, updateBackref_findBackref_fo, updateBackref_NoDupNat_yk, findRelocExt_pk, findBackref_pk]; omega)
theorem reach_ok (bgId : Nat) (ops : List RelocOp) : ValidReloc (runReloc (initReloc bgId) ops) := run_ok ops _ (init_ok bgId)
grind_pattern reach_ok => runReloc (initReloc bgId) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidReloc, initReloc, NoDupNat, findRelocExt, updateRelocExt, findBackref, updateBackref, countCopiedOrSwapped, countSwapped, findRelocExt_mem, findRelocExt_none, findRelocExt_isNone, countCopiedOrSwapped_findRelocExt_le, countSwapped_findRelocExt_le, findBackref_mem, findBackref_none, findBackref_isNone, countCopiedOrSwapped_append, countSwapped_append, NoDupNat_append, updateRelocExt_len_le, updateRelocExt_len_eq, updateBackref_len_le, updateBackref_len_eq, NoDupNat_app, NoDupNat_cat, findRelocExt_gs, findRelocExt_gn, findBackref_gs, findBackref_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countCopiedOrSwapped_app_add, countSwapped_app_add, NoDupNat_extId_ap_id, NoDupNat_extId_updateRelocExt_id, NoDupNat_extId_updateBackref_id, countCopiedOrSwapped_findRelocExt_fle, countSwapped_findRelocExt_fle, updateRelocExt_yw, updateRelocExt_findRelocExt_fs, updateRelocExt_findRelocExt_fo, updateRelocExt_NoDupNat_yk, updateBackref_yw, updateBackref_findBackref_fs, updateBackref_findBackref_fo, updateBackref_NoDupNat_yk, findRelocExt_pk, findBackref_pk]; done) | grind [ValidReloc, initReloc, NoDupNat, findRelocExt, updateRelocExt, findBackref, updateBackref, countCopiedOrSwapped, countSwapped, findRelocExt_mem, findRelocExt_none, findRelocExt_isNone, countCopiedOrSwapped_findRelocExt_le, countSwapped_findRelocExt_le, findBackref_mem, findBackref_none, findBackref_isNone, countCopiedOrSwapped_append, countSwapped_append, NoDupNat_append, updateRelocExt_len_le, updateRelocExt_len_eq, updateBackref_len_le, updateBackref_len_eq, NoDupNat_app, NoDupNat_cat, findRelocExt_gs, findRelocExt_gn, findBackref_gs, findBackref_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countCopiedOrSwapped_app_add, countSwapped_app_add, NoDupNat_extId_ap_id, NoDupNat_extId_updateRelocExt_id, NoDupNat_extId_updateBackref_id, countCopiedOrSwapped_findRelocExt_fle, countSwapped_findRelocExt_fle, updateRelocExt_yw, updateRelocExt_findRelocExt_fs, updateRelocExt_findRelocExt_fo, updateRelocExt_NoDupNat_yk, updateBackref_yw, updateBackref_findBackref_fs, updateBackref_findBackref_fo, updateBackref_NoDupNat_yk, findRelocExt_pk, findBackref_pk] | (simp [ValidReloc, initReloc, NoDupNat, findRelocExt, updateRelocExt, findBackref, updateBackref, countCopiedOrSwapped, countSwapped, findRelocExt_mem, findRelocExt_none, findRelocExt_isNone, countCopiedOrSwapped_findRelocExt_le, countSwapped_findRelocExt_le, findBackref_mem, findBackref_none, findBackref_isNone, countCopiedOrSwapped_append, countSwapped_append, NoDupNat_append, updateRelocExt_len_le, updateRelocExt_len_eq, updateBackref_len_le, updateBackref_len_eq, NoDupNat_app, NoDupNat_cat, findRelocExt_gs, findRelocExt_gn, findBackref_gs, findBackref_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countCopiedOrSwapped_app_add, countSwapped_app_add, NoDupNat_extId_ap_id, NoDupNat_extId_updateRelocExt_id, NoDupNat_extId_updateBackref_id, countCopiedOrSwapped_findRelocExt_fle, countSwapped_findRelocExt_fle, updateRelocExt_yw, updateRelocExt_findRelocExt_fs, updateRelocExt_findRelocExt_fo, updateRelocExt_NoDupNat_yk, updateBackref_yw, updateBackref_findBackref_fs, updateBackref_findBackref_fo, updateBackref_NoDupNat_yk, findRelocExt_pk, findBackref_pk]; omega))
  · (simp_all [NoDupNat, findRelocExt, updateRelocExt, findBackref, updateBackref, countCopiedOrSwapped, countSwapped, initReloc, stepReloc, runReloc, ValidReloc, relocWitness, findRelocExt_mem, findRelocExt_none, findRelocExt_isNone, countCopiedOrSwapped_findRelocExt_le, countSwapped_findRelocExt_le, findBackref_mem, findBackref_none, findBackref_isNone, countCopiedOrSwapped_append, countSwapped_append, NoDupNat_append, updateRelocExt_len_le, updateRelocExt_len_eq, updateBackref_len_le, updateBackref_len_eq, NoDupNat_app, NoDupNat_cat, findRelocExt_gs, findRelocExt_gn, findBackref_gs, findBackref_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countCopiedOrSwapped_app_add, countSwapped_app_add, NoDupNat_extId_ap_id, NoDupNat_extId_updateRelocExt_id, NoDupNat_extId_updateBackref_id, countCopiedOrSwapped_findRelocExt_fle, countSwapped_findRelocExt_fle, updateRelocExt_yw, updateRelocExt_findRelocExt_fs, updateRelocExt_findRelocExt_fo, updateRelocExt_NoDupNat_yk, updateBackref_yw, updateBackref_findBackref_fs, updateBackref_findBackref_fo, updateBackref_NoDupNat_yk, findRelocExt_pk, findBackref_pk]; done)
  · (simp_all [NoDupNat, findRelocExt, updateRelocExt, findBackref, updateBackref, countCopiedOrSwapped, countSwapped, initReloc, stepReloc, runReloc, ValidReloc, relocWitness, findRelocExt_mem, findRelocExt_none, findRelocExt_isNone, countCopiedOrSwapped_findRelocExt_le, countSwapped_findRelocExt_le, findBackref_mem, findBackref_none, findBackref_isNone, countCopiedOrSwapped_append, countSwapped_append, NoDupNat_append, updateRelocExt_len_le, updateRelocExt_len_eq, updateBackref_len_le, updateBackref_len_eq, NoDupNat_app, NoDupNat_cat, findRelocExt_gs, findRelocExt_gn, findBackref_gs, findBackref_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countCopiedOrSwapped_app_add, countSwapped_app_add, NoDupNat_extId_ap_id, NoDupNat_extId_updateRelocExt_id, NoDupNat_extId_updateBackref_id, countCopiedOrSwapped_findRelocExt_fle, countSwapped_findRelocExt_fle, updateRelocExt_yw, updateRelocExt_findRelocExt_fs, updateRelocExt_findRelocExt_fo, updateRelocExt_NoDupNat_yk, updateBackref_yw, updateBackref_findBackref_fs, updateBackref_findBackref_fo, updateBackref_NoDupNat_yk, findRelocExt_pk, findBackref_pk]; done)
  · (simp_all [NoDupNat, findRelocExt, updateRelocExt, findBackref, updateBackref, countCopiedOrSwapped, countSwapped, initReloc, stepReloc, runReloc, ValidReloc, relocWitness, findRelocExt_mem, findRelocExt_none, findRelocExt_isNone, countCopiedOrSwapped_findRelocExt_le, countSwapped_findRelocExt_le, findBackref_mem, findBackref_none, findBackref_isNone, countCopiedOrSwapped_append, countSwapped_append, NoDupNat_append, updateRelocExt_len_le, updateRelocExt_len_eq, updateBackref_len_le, updateBackref_len_eq, NoDupNat_app, NoDupNat_cat, findRelocExt_gs, findRelocExt_gn, findBackref_gs, findBackref_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countCopiedOrSwapped_app_add, countSwapped_app_add, NoDupNat_extId_ap_id, NoDupNat_extId_updateRelocExt_id, NoDupNat_extId_updateBackref_id, countCopiedOrSwapped_findRelocExt_fle, countSwapped_findRelocExt_fle, updateRelocExt_yw, updateRelocExt_findRelocExt_fs, updateRelocExt_findRelocExt_fo, updateRelocExt_NoDupNat_yk, updateBackref_yw, updateBackref_findBackref_fs, updateBackref_findBackref_fo, updateBackref_NoDupNat_yk, findRelocExt_pk, findBackref_pk]; done)
  · (simp_all [NoDupNat, findRelocExt, updateRelocExt, findBackref, updateBackref, countCopiedOrSwapped, countSwapped, initReloc, stepReloc, runReloc, ValidReloc, relocWitness, findRelocExt_mem, findRelocExt_none, findRelocExt_isNone, countCopiedOrSwapped_findRelocExt_le, countSwapped_findRelocExt_le, findBackref_mem, findBackref_none, findBackref_isNone, countCopiedOrSwapped_append, countSwapped_append, NoDupNat_append, updateRelocExt_len_le, updateRelocExt_len_eq, updateBackref_len_le, updateBackref_len_eq, NoDupNat_app, NoDupNat_cat, findRelocExt_gs, findRelocExt_gn, findBackref_gs, findBackref_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countCopiedOrSwapped_app_add, countSwapped_app_add, NoDupNat_extId_ap_id, NoDupNat_extId_updateRelocExt_id, NoDupNat_extId_updateBackref_id, countCopiedOrSwapped_findRelocExt_fle, countSwapped_findRelocExt_fle, updateRelocExt_yw, updateRelocExt_findRelocExt_fs, updateRelocExt_findRelocExt_fo, updateRelocExt_NoDupNat_yk, updateBackref_yw, updateBackref_findBackref_fs, updateBackref_findBackref_fo, updateBackref_NoDupNat_yk, findRelocExt_pk, findBackref_pk]; done)
  · (simp_all [NoDupNat, findRelocExt, updateRelocExt, findBackref, updateBackref, countCopiedOrSwapped, countSwapped, initReloc, stepReloc, runReloc, ValidReloc, relocWitness, findRelocExt_mem, findRelocExt_none, findRelocExt_isNone, countCopiedOrSwapped_findRelocExt_le, countSwapped_findRelocExt_le, findBackref_mem, findBackref_none, findBackref_isNone, countCopiedOrSwapped_append, countSwapped_append, NoDupNat_append, updateRelocExt_len_le, updateRelocExt_len_eq, updateBackref_len_le, updateBackref_len_eq, NoDupNat_app, NoDupNat_cat, findRelocExt_gs, findRelocExt_gn, findBackref_gs, findBackref_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countCopiedOrSwapped_app_add, countSwapped_app_add, NoDupNat_extId_ap_id, NoDupNat_extId_updateRelocExt_id, NoDupNat_extId_updateBackref_id, countCopiedOrSwapped_findRelocExt_fle, countSwapped_findRelocExt_fle, updateRelocExt_yw, updateRelocExt_findRelocExt_fs, updateRelocExt_findRelocExt_fo, updateRelocExt_NoDupNat_yk, updateBackref_yw, updateBackref_findBackref_fs, updateBackref_findBackref_fo, updateBackref_NoDupNat_yk, findRelocExt_pk, findBackref_pk]; done)
  · grind [ValidReloc, stepReloc, NoDupNat, findRelocExt, updateRelocExt, findBackref, updateBackref, countCopiedOrSwapped, countSwapped, findRelocExt_mem, findRelocExt_none, findRelocExt_isNone, countCopiedOrSwapped_findRelocExt_le, countSwapped_findRelocExt_le, findBackref_mem, findBackref_none, findBackref_isNone, countCopiedOrSwapped_append, countSwapped_append, NoDupNat_append, updateRelocExt_len_le, updateRelocExt_len_eq, updateBackref_len_le, updateBackref_len_eq, NoDupNat_app, NoDupNat_cat, findRelocExt_gs, findRelocExt_gn, findBackref_gs, findBackref_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countCopiedOrSwapped_app_add, countSwapped_app_add, NoDupNat_extId_ap_id, NoDupNat_extId_updateRelocExt_id, NoDupNat_extId_updateBackref_id, countCopiedOrSwapped_findRelocExt_fle, countSwapped_findRelocExt_fle, updateRelocExt_yw, updateRelocExt_findRelocExt_fs, updateRelocExt_findRelocExt_fo, updateRelocExt_NoDupNat_yk, updateBackref_yw, updateBackref_findBackref_fs, updateBackref_findBackref_fo, updateBackref_NoDupNat_yk, findRelocExt_pk, findBackref_pk]
  · rename_i h a b c e p; obtain ⟨h1, h2, -, -, -, -, -, -, h7⟩ := id h; have w := (ku _ id _ _ e h1 rfl).1
    obtain ⟨-, -, -, -, x, b1, b2, b3, b4⟩ := h7 _ w.1; have bf := t_mf _ h2 x b1; rw [b2, w.2] at bf
    simp only [stepReloc, a, b, c, e, p]; exact ⟨_, (t_ku _ _ _ x bf h2 (by rfl)).2.2.2.2.1, b3, rfl⟩
  · grind [ValidReloc, stepReloc, NoDupNat, findRelocExt, updateRelocExt, findBackref, updateBackref, countCopiedOrSwapped, countSwapped, findRelocExt_mem, findRelocExt_none, findRelocExt_isNone, countCopiedOrSwapped_findRelocExt_le, countSwapped_findRelocExt_le, findBackref_mem, findBackref_none, findBackref_isNone, countCopiedOrSwapped_append, countSwapped_append, NoDupNat_append, updateRelocExt_len_le, updateRelocExt_len_eq, updateBackref_len_le, updateBackref_len_eq, NoDupNat_app, NoDupNat_cat, findRelocExt_gs, findRelocExt_gn, findBackref_gs, findBackref_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countCopiedOrSwapped_app_add, countSwapped_app_add, NoDupNat_extId_ap_id, NoDupNat_extId_updateRelocExt_id, NoDupNat_extId_updateBackref_id, countCopiedOrSwapped_findRelocExt_fle, countSwapped_findRelocExt_fle, updateRelocExt_yw, updateRelocExt_findRelocExt_fs, updateRelocExt_findRelocExt_fo, updateRelocExt_NoDupNat_yk, updateBackref_yw, updateBackref_findBackref_fs, updateBackref_findBackref_fo, updateBackref_NoDupNat_yk, findRelocExt_pk, findBackref_pk]
  · grind [ValidReloc, stepReloc, NoDupNat, findRelocExt, updateRelocExt, findBackref, updateBackref, countCopiedOrSwapped, countSwapped, findRelocExt_mem, findRelocExt_none, findRelocExt_isNone, countCopiedOrSwapped_findRelocExt_le, countSwapped_findRelocExt_le, findBackref_mem, findBackref_none, findBackref_isNone, countCopiedOrSwapped_append, countSwapped_append, NoDupNat_append, updateRelocExt_len_le, updateRelocExt_len_eq, updateBackref_len_le, updateBackref_len_eq, NoDupNat_app, NoDupNat_cat, findRelocExt_gs, findRelocExt_gn, findBackref_gs, findBackref_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countCopiedOrSwapped_app_add, countSwapped_app_add, NoDupNat_extId_ap_id, NoDupNat_extId_updateRelocExt_id, NoDupNat_extId_updateBackref_id, countCopiedOrSwapped_findRelocExt_fle, countSwapped_findRelocExt_fle, updateRelocExt_yw, updateRelocExt_findRelocExt_fs, updateRelocExt_findRelocExt_fo, updateRelocExt_NoDupNat_yk, updateBackref_yw, updateBackref_findBackref_fs, updateBackref_findBackref_fo, updateBackref_NoDupNat_yk, findRelocExt_pk, findBackref_pk]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
