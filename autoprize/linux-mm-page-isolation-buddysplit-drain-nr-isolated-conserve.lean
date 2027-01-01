/-
  AutoPrize (autoprize.org), problem linux-mm-page-isolation-buddysplit-drain-nr-isolated-conserve
  Accepted 2026-12-31, proof id 61183, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findBlock_mem (k : Nat) (l : List PageBlock) (e : PageBlock) (h : findBlock k l = some e) : e ∈ l ∧ e.blockId = k := by
  induction l <;> first | grind [findBlock] | grind (splits := 20) [findBlock, Option.isSome]
theorem findBlock_none (k : Nat) (l : List PageBlock) (h : findBlock k l = none) : ∀ e ∈ l, e.blockId ≠ k := by
  induction l <;> first | grind [findBlock] | grind (splits := 20) [findBlock, Option.isSome]
theorem findBlock_isNone (k : Nat) (l : List PageBlock) (h : (findBlock k l).isSome = false) : findBlock k l = none := by
  induction l <;> first | grind [findBlock, Option.isSome] | grind (splits := 20) [findBlock, Option.isSome, Option.isSome]
theorem countIsolated_findBlock_le (k : Nat) (l : List PageBlock) (e : PageBlock) (h : findBlock k l = some e) : ((if e.curType == .isolate then 1 else 0)) ≤ countIsolated l := by
  induction l <;> first | grind [findBlock, countIsolated] | grind (splits := 20) [findBlock, countIsolated, Option.isSome]
theorem countIsolated_append (l m : List PageBlock) : countIsolated (l ++ m) = countIsolated l + countIsolated m := by
  induction l <;> first | grind [countIsolated] | grind (splits := 20) [countIsolated, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem updateBlock_len_le (bid : Nat) (fn : PageBlock → PageBlock) (l : List PageBlock) : (updateBlock bid fn l).length ≤ l.length := by
  induction l <;> first | grind [updateBlock] | grind (splits := 20) [updateBlock, Option.isSome]
theorem updateBlock_len_eq (bid : Nat) (fn : PageBlock → PageBlock) (l : List PageBlock) : (updateBlock bid fn l).length = l.length := by
  induction l <;> first | grind [updateBlock] | grind (splits := 20) [updateBlock, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findBlock_gs (bid : Nat) (l : List PageBlock) (x : PageBlock) (h : findBlock bid l = some x) : x ∈ l ∧ (x.blockId == bid) := by
  induction l <;> first | grind [findBlock] | grind (splits := 20) [findBlock, Option.isSome]
theorem findBlock_gn (bid : Nat) (l : List PageBlock) (h : findBlock bid l = none) : ∀ x ∈ l, ¬(x.blockId == bid) := by
  induction l <;> first | grind [findBlock] | grind (splits := 20) [findBlock, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem countIsolated_app_add  (l m : List PageBlock) : countIsolated  (l ++ m) = countIsolated  l + countIsolated  m := by
  induction l <;> first | grind [countIsolated] | grind (splits := 20) [countIsolated, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_blockId_ap_id (a : PageBlock) (l : List PageBlock) (h : NoDupNat (l.map (·.blockId))) (h2 : ∀ x ∈ l, x.blockId ≠ a.blockId) : NoDupNat ((l ++ [a]).map (·.blockId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateBlock_blockId_s_hh (bid : Nat) (fn : PageBlock → PageBlock) (l : List PageBlock) (hf_fn : ∀ x, (fn x).blockId = x.blockId) : ((updateBlock bid fn l).map (·.blockId)).Sublist (l.map (·.blockId)) := by
  induction l with
  | nil => simp [updateBlock]
  | cons a0 t ih =>
    simp only [updateBlock, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_blockId_updateBlock_id (bid : Nat) (fn : PageBlock → PageBlock) (l : List PageBlock) (hf_fn : ∀ x, (fn x).blockId = x.blockId) (h : NoDupNat (l.map (·.blockId))) : NoDupNat ((updateBlock bid fn l).map (·.blockId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateBlock_blockId_s_hh bid fn l hf_fn)
theorem countIsolated_findBlock_fle  (k0 : Nat) (l0 : List PageBlock) (e0 : PageBlock) (h : findBlock k0 l0 = some e0) : (if e0.curType == .isolate then 1 else 0) ≤ countIsolated l0 := by
  induction l0 with
  | nil => simp [findBlock] at h
  | cons a0 t0 ih =>
    simp only [findBlock] at h; split at h
    · cases h; simp only [countIsolated]; omega
    · have := ih h; simp only [countIsolated]; omega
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
theorem NoDupNat_PageBlock_blockId_uq_hh (l : List PageBlock) (hn : NoDupNat (l.map (·.blockId))) (x y : PageBlock) (hx : x ∈ l) (hy : y ∈ l) (e : x.blockId = y.blockId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_PageBlock_blockId_ax_hh (l : List PageBlock) (a : PageBlock) (hn : NoDupNat (l.map (·.blockId))) (h : ∀ y ∈ l, y.blockId ≠ a.blockId) : NoDupNat ((l ++ [a]).map (·.blockId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updateBlock_yw (bid0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (x : PageBlock) (h : x ∈ updateBlock bid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.blockId = bid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateBlock] at h
  | cons a0 t ih => simp only [updateBlock] at h; grind
theorem updateBlock_yz_hh (bid0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (h : ∀ y ∈ l, y.blockId ≠ bid0) : updateBlock bid0 fn0 l = l := by
  induction l with
  | nil => simp [updateBlock]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateBlock, *]
theorem updateBlock_blockId_yk_hh (bid0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (hf : ∀ y, (fn0 y).blockId = y.blockId) (hn : (l.map (·.blockId)).Nodup) (x : PageBlock) (h : x ∈ updateBlock bid0 fn0 l) : (x ∈ l ∧ x.blockId ≠ bid0) ∨ ∃ y ∈ l, y.blockId = bid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateBlock] at h
  | cons a0 t ih => have hz := updateBlock_yz_hh bid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateBlock] at h; grind
theorem countIsolated_updateBlock_ym_hh  (bid0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (e : PageBlock) (hn : (l.map (·.blockId)).Nodup) (hm : e ∈ l) (hk : e.blockId = bid0) : countIsolated  (updateBlock bid0 fn0 l) + countIsolated  [e] = countIsolated  l + countIsolated  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateBlock_yz_hh bid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateBlock, countIsolated, w, hk]; try omega
    · have := i g; have c : ¬ (a0.blockId = bid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateBlock, countIsolated, c] at *; omega
theorem countIsolated_updateBlock_NoDupNat_yp_hh  (bid0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (e : PageBlock) (hn : NoDupNat (l.map (·.blockId))) (hm : e ∈ l) (hk : e.blockId = bid0) : countIsolated  (updateBlock bid0 fn0 l) + countIsolated  [e] = countIsolated  l + countIsolated  [fn0 e] := by
  rw [NoDupNat_n_hh] at hn; exact countIsolated_updateBlock_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countIsolated_updateBlock_NoDupNat_yp_hh => countIsolated  (updateBlock bid0 fn0 l), e ∈ l
theorem updateBlock_findBlock_fs (bid0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (hf : ∀ y, (fn0 y).blockId = y.blockId) : findBlock bid0 (updateBlock bid0 fn0 l) = (findBlock bid0 l).map fn0 := by
  induction l with
  | nil => simp [updateBlock, findBlock]
  | cons a0 t ih => by_cases c : a0.blockId = bid0 <;> simp [updateBlock, findBlock, c, hf, ih]
theorem updateBlock_findBlock_fo (bid0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (j : Nat) (hf : ∀ y, (fn0 y).blockId = y.blockId) (hj : j ≠ bid0) : findBlock j (updateBlock bid0 fn0 l) = findBlock j l := by
  induction l with
  | nil => simp [updateBlock, findBlock]
  | cons a0 t ih => by_cases c : a0.blockId = bid0 <;> by_cases c2 : a0.blockId = j <;> first | (simp [updateBlock, findBlock, c, c2, hf, ih]; done) | (simp [updateBlock, findBlock, c, c2, hf, ih] <;> simp_all; done) | grind [updateBlock, findBlock]
theorem updateBlock_NoDupNat_yi_hh (bid0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (y : PageBlock) (hn : NoDupNat (l.map (·.blockId))) (h : y ∈ l) : (y ∈ updateBlock bid0 fn0 l ∧ y.blockId ≠ bid0) ∨ (fn0 y ∈ updateBlock bid0 fn0 l ∧ y.blockId = bid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateBlock_yz_hh bid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.blockId = bid0
      · exact Or.inr ⟨by simp [updateBlock, c], c⟩
      · exact Or.inl ⟨by simp [updateBlock, c], c⟩
    · by_cases c : a0.blockId = bid0
      · have e : y.blockId ≠ bid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateBlock, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateBlock, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateBlock, c, q.1], q.2⟩
grind_pattern updateBlock_NoDupNat_yi_hh => updateBlock bid0 fn0 l, y ∈ l
theorem updateBlock_NoDupNat_ye_hh (bid0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (e x : PageBlock) (hf : ∀ y, (fn0 y).blockId = y.blockId) (hn : NoDupNat (l.map (·.blockId))) (hm : e ∈ l) (hk : e.blockId = bid0) (h : x ∈ updateBlock bid0 fn0 l) : (x ∈ l ∧ x.blockId ≠ bid0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateBlock_blockId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_PageBlock_blockId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateBlock_NoDupNat_ye_hh => x ∈ updateBlock bid0 fn0 l, e ∈ l
theorem updateBlock_NoDupNat_yk (bid0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (hf : ∀ y, (fn0 y).blockId = y.blockId) (hn : NoDupNat (l.map (·.blockId))) (x : PageBlock) (h : x ∈ updateBlock bid0 fn0 l) : (x ∈ l ∧ x.blockId ≠ bid0) ∨ ∃ y ∈ l, y.blockId = bid0 ∧ x = fn0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateBlock_blockId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findBlock_pk_hh (bid0 : Nat) (l : List PageBlock) (e : PageBlock) (h : findBlock bid0 l = some e) : e ∈ l ∧ (e.blockId == bid0) := by
  induction l generalizing e with
  | nil => simp [findBlock] at h
  | cons a0 t ih => first | grind [findBlock] | (simp only [findBlock] at h; (repeat' split at h) <;> grind)
grind_pattern findBlock_pk_hh => findBlock bid0 l, some e
theorem findBlock_pk (bid0 : Nat) (l : List PageBlock) (e : PageBlock) (h : findBlock bid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findBlock] at h
  | cons a0 t ih => first | grind [findBlock] | (simp only [findBlock] at h; (repeat' split at h) <;> grind)
theorem countIsolated_ml_hh  (l : List PageBlock) (e : PageBlock) (h : e ∈ l) : countIsolated  [e] ≤ countIsolated  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countIsolated]; omega
                    · have := ih g; simp only [countIsolated] at *; omega
grind_pattern countIsolated_ml_hh => countIsolated  l, e ∈ l
theorem updateBlock_mp_hh (bid0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) : updateBlock bid0 fn0 l = l.map (fun y => (if y.blockId == bid0 then fn0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updateBlock, List.map_cons, ih]
theorem updateBlock_mp_e_hh (bid0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (x : PageBlock) (h : x ∈ updateBlock bid0 fn0 l) : ∃ y ∈ l, x = (if y.blockId == bid0 then fn0 y else y) := by
  rw [updateBlock_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern updateBlock_mp_e_hh => x ∈ updateBlock bid0 fn0 l
set_option maxHeartbeats 0 in
theorem step_ok (s : ZoneIsolState) (op : IsolOp) (h : ValidIsol s) : ValidIsol (stepIsol s op) := by
  simp only [ValidIsol] at h
  cases op <;> (try simp only [stepIsol]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidIsol]); (repeat' apply And.intro)))
  · omega
  · grind [findBlock, findBlock_mem, findBlock_none, findBlock_isNone, findBlock_gs, findBlock_gn, findBlock_pk]
  · grind [NoDupNat, findBlock, findBlock_mem, findBlock_none, findBlock_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findBlock_gs, findBlock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_blockId_ap_id, findBlock_pk]
  · grind [findBlock, countIsolated, findBlock_mem, findBlock_none, findBlock_isNone, countIsolated_findBlock_le, countIsolated_append, findBlock_gs, findBlock_gn, countIsolated_app_add, countIsolated_findBlock_fle, findBlock_pk]
  · grind [findBlock, findBlock_mem, findBlock_none, findBlock_isNone, findBlock_gs, findBlock_gn, findBlock_pk]
  · omega
  · grind [NoDupNat, findBlock, updateBlock, findBlock_mem, findBlock_none, findBlock_isNone, NoDupNat_append, updateBlock_len_le, updateBlock_len_eq, NoDupNat_app, NoDupNat_cat, findBlock_gs, findBlock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_blockId_ap_id, NoDupNat_blockId_updateBlock_id, updateBlock_yw, updateBlock_findBlock_fs, updateBlock_findBlock_fo, updateBlock_NoDupNat_yk, findBlock_pk]
  · grind [findBlock, updateBlock, countIsolated, findBlock_mem, findBlock_none, findBlock_isNone, countIsolated_findBlock_le, countIsolated_append, updateBlock_len_le, updateBlock_len_eq, findBlock_gs, findBlock_gn, countIsolated_app_add, countIsolated_findBlock_fle, updateBlock_yw, updateBlock_findBlock_fs, updateBlock_findBlock_fo, findBlock_pk]
  · grind [findBlock, updateBlock, findBlock_mem, findBlock_none, findBlock_isNone, updateBlock_len_le, updateBlock_len_eq, findBlock_gs, findBlock_gn, updateBlock_yw, updateBlock_findBlock_fs, updateBlock_findBlock_fo, findBlock_pk]
  · omega
  · grind [NoDupNat, findBlock, updateBlock, findBlock_mem, findBlock_none, findBlock_isNone, NoDupNat_append, updateBlock_len_le, updateBlock_len_eq, NoDupNat_app, NoDupNat_cat, findBlock_gs, findBlock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_blockId_ap_id, NoDupNat_blockId_updateBlock_id, updateBlock_yw, updateBlock_findBlock_fs, updateBlock_findBlock_fo, updateBlock_NoDupNat_yk, findBlock_pk]
  · grind [findBlock, updateBlock, countIsolated, findBlock_mem, findBlock_none, findBlock_isNone, countIsolated_findBlock_le, countIsolated_append, updateBlock_len_le, updateBlock_len_eq, findBlock_gs, findBlock_gn, countIsolated_app_add, countIsolated_findBlock_fle, updateBlock_yw, updateBlock_findBlock_fs, updateBlock_findBlock_fo, findBlock_pk]
  · grind [findBlock, updateBlock, findBlock_mem, findBlock_none, findBlock_isNone, updateBlock_len_le, updateBlock_len_eq, findBlock_gs, findBlock_gn, updateBlock_yw, updateBlock_findBlock_fs, updateBlock_findBlock_fo, findBlock_pk]
  · omega
  · grind [NoDupNat, findBlock, updateBlock, findBlock_mem, findBlock_none, findBlock_isNone, NoDupNat_append, updateBlock_len_le, updateBlock_len_eq, NoDupNat_app, NoDupNat_cat, findBlock_gs, findBlock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_blockId_ap_id, NoDupNat_blockId_updateBlock_id, updateBlock_yw, updateBlock_findBlock_fs, updateBlock_findBlock_fo, updateBlock_NoDupNat_yk, findBlock_pk]
  · grind [findBlock, updateBlock, countIsolated, findBlock_mem, findBlock_none, findBlock_isNone, countIsolated_findBlock_le, countIsolated_append, updateBlock_len_le, updateBlock_len_eq, findBlock_gs, findBlock_gn, countIsolated_app_add, countIsolated_findBlock_fle, updateBlock_yw, updateBlock_findBlock_fs, updateBlock_findBlock_fo, findBlock_pk]
  · grind [findBlock, updateBlock, findBlock_mem, findBlock_none, findBlock_isNone, updateBlock_len_le, updateBlock_len_eq, findBlock_gs, findBlock_gn, updateBlock_yw, updateBlock_findBlock_fs, updateBlock_findBlock_fo, findBlock_pk]
  · omega
  · grind [NoDupNat, findBlock, updateBlock, findBlock_mem, findBlock_none, findBlock_isNone, NoDupNat_append, updateBlock_len_le, updateBlock_len_eq, NoDupNat_app, NoDupNat_cat, findBlock_gs, findBlock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_blockId_ap_id, NoDupNat_blockId_updateBlock_id, updateBlock_yw, updateBlock_findBlock_fs, updateBlock_findBlock_fo, updateBlock_NoDupNat_yk, findBlock_pk]
  · grind [findBlock, updateBlock, countIsolated, findBlock_mem, findBlock_none, findBlock_isNone, countIsolated_findBlock_le, countIsolated_append, updateBlock_len_le, updateBlock_len_eq, findBlock_gs, findBlock_gn, countIsolated_app_add, countIsolated_findBlock_fle, updateBlock_yw, updateBlock_findBlock_fs, updateBlock_findBlock_fo, findBlock_pk]
  · grind [findBlock, updateBlock, findBlock_mem, findBlock_none, findBlock_isNone, updateBlock_len_le, updateBlock_len_eq, findBlock_gs, findBlock_gn, updateBlock_yw, updateBlock_findBlock_fs, updateBlock_findBlock_fo, findBlock_pk]
  · omega
  · grind [NoDupNat, findBlock, updateBlock, findBlock_mem, findBlock_none, findBlock_isNone, NoDupNat_append, updateBlock_len_le, updateBlock_len_eq, NoDupNat_app, NoDupNat_cat, findBlock_gs, findBlock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_blockId_ap_id, NoDupNat_blockId_updateBlock_id, updateBlock_yw, updateBlock_findBlock_fs, updateBlock_findBlock_fo, updateBlock_NoDupNat_yk, findBlock_pk]
  · grind [findBlock, updateBlock, countIsolated, findBlock_mem, findBlock_none, findBlock_isNone, countIsolated_findBlock_le, countIsolated_append, updateBlock_len_le, updateBlock_len_eq, findBlock_gs, findBlock_gn, countIsolated_app_add, countIsolated_findBlock_fle, updateBlock_yw, updateBlock_findBlock_fs, updateBlock_findBlock_fo, findBlock_pk]
  · grind [findBlock, updateBlock, findBlock_mem, findBlock_none, findBlock_isNone, updateBlock_len_le, updateBlock_len_eq, findBlock_gs, findBlock_gn, updateBlock_yw, updateBlock_findBlock_fs, updateBlock_findBlock_fo, findBlock_pk]
theorem run_ok (ops : List IsolOp) : ∀ s, ValidIsol s → ValidIsol (runIsol s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidIsol, initIsol, NoDupNat, findBlock, updateBlock, countIsolated, findBlock_mem, findBlock_none, findBlock_isNone, countIsolated_findBlock_le, countIsolated_append, NoDupNat_append, updateBlock_len_le, updateBlock_len_eq, NoDupNat_app, NoDupNat_cat, findBlock_gs, findBlock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countIsolated_app_add, NoDupNat_blockId_ap_id, NoDupNat_blockId_updateBlock_id, countIsolated_findBlock_fle, updateBlock_yw, updateBlock_findBlock_fs, updateBlock_findBlock_fo, updateBlock_NoDupNat_yk, findBlock_pk]; done) | grind [ValidIsol, initIsol, NoDupNat, findBlock, updateBlock, countIsolated, findBlock_mem, findBlock_none, findBlock_isNone, countIsolated_findBlock_le, countIsolated_append, NoDupNat_append, updateBlock_len_le, updateBlock_len_eq, NoDupNat_app, NoDupNat_cat, findBlock_gs, findBlock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countIsolated_app_add, NoDupNat_blockId_ap_id, NoDupNat_blockId_updateBlock_id, countIsolated_findBlock_fle, updateBlock_yw, updateBlock_findBlock_fs, updateBlock_findBlock_fo, updateBlock_NoDupNat_yk, findBlock_pk] | (simp [ValidIsol, initIsol, NoDupNat, findBlock, updateBlock, countIsolated, findBlock_mem, findBlock_none, findBlock_isNone, countIsolated_findBlock_le, countIsolated_append, NoDupNat_append, updateBlock_len_le, updateBlock_len_eq, NoDupNat_app, NoDupNat_cat, findBlock_gs, findBlock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countIsolated_app_add, NoDupNat_blockId_ap_id, NoDupNat_blockId_updateBlock_id, countIsolated_findBlock_fle, updateBlock_yw, updateBlock_findBlock_fs, updateBlock_findBlock_fo, updateBlock_NoDupNat_yk, findBlock_pk]; omega))
  · (simp_all [NoDupNat, findBlock, updateBlock, countIsolated, initIsol, stepIsol, runIsol, ValidIsol, isolWitness, findBlock_mem, findBlock_none, findBlock_isNone, countIsolated_findBlock_le, countIsolated_append, NoDupNat_append, updateBlock_len_le, updateBlock_len_eq, NoDupNat_app, NoDupNat_cat, findBlock_gs, findBlock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countIsolated_app_add, NoDupNat_blockId_ap_id, NoDupNat_blockId_updateBlock_id, countIsolated_findBlock_fle, updateBlock_yw, updateBlock_findBlock_fs, updateBlock_findBlock_fo, updateBlock_NoDupNat_yk, findBlock_pk]; done)
  · (simp_all [NoDupNat, findBlock, updateBlock, countIsolated, initIsol, stepIsol, runIsol, ValidIsol, isolWitness, findBlock_mem, findBlock_none, findBlock_isNone, countIsolated_findBlock_le, countIsolated_append, NoDupNat_append, updateBlock_len_le, updateBlock_len_eq, NoDupNat_app, NoDupNat_cat, findBlock_gs, findBlock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countIsolated_app_add, NoDupNat_blockId_ap_id, NoDupNat_blockId_updateBlock_id, countIsolated_findBlock_fle, updateBlock_yw, updateBlock_findBlock_fs, updateBlock_findBlock_fo, updateBlock_NoDupNat_yk, findBlock_pk]; done)
  · (simp_all [NoDupNat, findBlock, updateBlock, countIsolated, initIsol, stepIsol, runIsol, ValidIsol, isolWitness, findBlock_mem, findBlock_none, findBlock_isNone, countIsolated_findBlock_le, countIsolated_append, NoDupNat_append, updateBlock_len_le, updateBlock_len_eq, NoDupNat_app, NoDupNat_cat, findBlock_gs, findBlock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countIsolated_app_add, NoDupNat_blockId_ap_id, NoDupNat_blockId_updateBlock_id, countIsolated_findBlock_fle, updateBlock_yw, updateBlock_findBlock_fs, updateBlock_findBlock_fo, updateBlock_NoDupNat_yk, findBlock_pk]; done)
  · grind [ValidIsol, stepIsol, NoDupNat, findBlock, updateBlock, countIsolated, findBlock_mem, findBlock_none, findBlock_isNone, countIsolated_findBlock_le, countIsolated_append, NoDupNat_append, updateBlock_len_le, updateBlock_len_eq, NoDupNat_app, NoDupNat_cat, findBlock_gs, findBlock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countIsolated_app_add, NoDupNat_blockId_ap_id, NoDupNat_blockId_updateBlock_id, countIsolated_findBlock_fle, updateBlock_yw, updateBlock_findBlock_fs, updateBlock_findBlock_fo, updateBlock_NoDupNat_yk, findBlock_pk]
  · grind [ValidIsol, stepIsol, NoDupNat, findBlock, updateBlock, countIsolated, findBlock_mem, findBlock_none, findBlock_isNone, countIsolated_findBlock_le, countIsolated_append, NoDupNat_append, updateBlock_len_le, updateBlock_len_eq, NoDupNat_app, NoDupNat_cat, findBlock_gs, findBlock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countIsolated_app_add, NoDupNat_blockId_ap_id, NoDupNat_blockId_updateBlock_id, countIsolated_findBlock_fle, updateBlock_yw, updateBlock_findBlock_fs, updateBlock_findBlock_fo, updateBlock_NoDupNat_yk, findBlock_pk]
  · (simp_all [NoDupNat, findBlock, updateBlock, countIsolated, initIsol, stepIsol, runIsol, ValidIsol, isolWitness, findBlock_mem, findBlock_none, findBlock_isNone, countIsolated_findBlock_le, countIsolated_append, NoDupNat_append, updateBlock_len_le, updateBlock_len_eq, NoDupNat_app, NoDupNat_cat, findBlock_gs, findBlock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countIsolated_app_add, NoDupNat_blockId_ap_id, NoDupNat_blockId_updateBlock_id, countIsolated_findBlock_fle, updateBlock_yw, updateBlock_findBlock_fs, updateBlock_findBlock_fo, updateBlock_NoDupNat_yk, findBlock_pk]; done)
  · (simp_all [NoDupNat, findBlock, updateBlock, countIsolated, initIsol, stepIsol, runIsol, ValidIsol, isolWitness, findBlock_mem, findBlock_none, findBlock_isNone, countIsolated_findBlock_le, countIsolated_append, NoDupNat_append, updateBlock_len_le, updateBlock_len_eq, NoDupNat_app, NoDupNat_cat, findBlock_gs, findBlock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countIsolated_app_add, NoDupNat_blockId_ap_id, NoDupNat_blockId_updateBlock_id, countIsolated_findBlock_fle, updateBlock_yw, updateBlock_findBlock_fs, updateBlock_findBlock_fo, updateBlock_NoDupNat_yk, findBlock_pk]; done)
  · (simp_all [NoDupNat, findBlock, updateBlock, countIsolated, initIsol, stepIsol, runIsol, ValidIsol, isolWitness, findBlock_mem, findBlock_none, findBlock_isNone, countIsolated_findBlock_le, countIsolated_append, NoDupNat_append, updateBlock_len_le, updateBlock_len_eq, NoDupNat_app, NoDupNat_cat, findBlock_gs, findBlock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countIsolated_app_add, NoDupNat_blockId_ap_id, NoDupNat_blockId_updateBlock_id, countIsolated_findBlock_fle, updateBlock_yw, updateBlock_findBlock_fs, updateBlock_findBlock_fo, updateBlock_NoDupNat_yk, findBlock_pk]; done)
  · grind [ValidIsol, stepIsol, NoDupNat, findBlock, updateBlock, countIsolated, findBlock_mem, findBlock_none, findBlock_isNone, countIsolated_findBlock_le, countIsolated_append, NoDupNat_append, updateBlock_len_le, updateBlock_len_eq, NoDupNat_app, NoDupNat_cat, findBlock_gs, findBlock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countIsolated_app_add, NoDupNat_blockId_ap_id, NoDupNat_blockId_updateBlock_id, countIsolated_findBlock_fle, updateBlock_yw, updateBlock_findBlock_fs, updateBlock_findBlock_fo, updateBlock_NoDupNat_yk, findBlock_pk]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
