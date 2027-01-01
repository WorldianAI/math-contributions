/-
  AutoPrize (autoprize.org), problem linux-mm-khugepaged-pmd-collapse-ptl-refcount-safety
  Accepted 2026-12-31, proof id 60044, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findPmd_mem (k : Nat) (l : List PmdRange) (e : PmdRange) (h : findPmd k l = some e) : e ∈ l ∧ e.pmdId = k := by
  induction l <;> first | grind [findPmd] | grind (splits := 20) [findPmd, Option.isSome]
theorem findPmd_none (k : Nat) (l : List PmdRange) (h : findPmd k l = none) : ∀ e ∈ l, e.pmdId ≠ k := by
  induction l <;> first | grind [findPmd] | grind (splits := 20) [findPmd, Option.isSome]
theorem findPmd_isNone (k : Nat) (l : List PmdRange) (h : (findPmd k l).isSome = false) : findPmd k l = none := by
  induction l <;> first | grind [findPmd, Option.isSome] | grind (splits := 20) [findPmd, Option.isSome, Option.isSome]
theorem findPmd_uniq (l : List PmdRange) (e : PmdRange) (hn : NoDupPmdIds l) (h : e ∈ l) : findPmd e.pmdId l = some e := by
  induction l <;> first | grind [findPmd, NoDupPmdIds] | grind (splits := 20) [findPmd, NoDupPmdIds, Option.isSome]
theorem updPmd_mem (k : Nat) (fn : PmdRange → PmdRange) (l : List PmdRange) (x : PmdRange) (h : x ∈ updPmd k fn l) : x ∈ l ∨ ∃ e, findPmd k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findPmd, updPmd] | grind (splits := 20) [findPmd, updPmd, Option.isSome]
theorem updPmd_same (k : Nat) (fn : PmdRange → PmdRange) (l : List PmdRange) (hf : ∀ e, (fn e).pmdId = e.pmdId) : findPmd k (updPmd k fn l) = (findPmd k l).map fn := by
  induction l <;> first | grind [findPmd, updPmd] | grind (splits := 20) [findPmd, updPmd, Option.isSome]
theorem updPmd_other (k j : Nat) (fn : PmdRange → PmdRange) (l : List PmdRange) (hf : ∀ e, (fn e).pmdId = e.pmdId) (h : j ≠ k) : findPmd j (updPmd k fn l) = findPmd j l := by
  induction l <;> first | grind [findPmd, updPmd] | grind (splits := 20) [findPmd, updPmd, Option.isSome]
theorem updPmd_memk (k : Nat) (fn : PmdRange → PmdRange) (l : List PmdRange) (x : PmdRange) (hf : ∀ e, (fn e).pmdId = e.pmdId) (hn : NoDupPmdIds l) (h : x ∈ updPmd k fn l) : (x ∈ l ∧ x.pmdId ≠ k) ∨ ∃ e, findPmd k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findPmd, updPmd, NoDupPmdIds, updPmd_mem, findPmd_mem] | grind (splits := 20) [findPmd, updPmd, NoDupPmdIds, updPmd_mem, findPmd_mem, Option.isSome]
theorem sumActiveBasePtes_updPmd (k : Nat) (fn : PmdRange → PmdRange) (l : List PmdRange) (e : PmdRange) (h : findPmd k l = some e) : sumActiveBasePtes (updPmd k fn l) + ((if e.state != .collapsedHuge then e.presentPtes else 0)) = sumActiveBasePtes l + ((if (fn e).state != .collapsedHuge then (fn e).presentPtes else 0)) := by
  induction l <;> first | grind [findPmd, updPmd, sumActiveBasePtes] | grind (splits := 20) [findPmd, updPmd, sumActiveBasePtes, Option.isSome]
theorem sumActiveBasePtes_findPmd_le (k : Nat) (l : List PmdRange) (e : PmdRange) (h : findPmd k l = some e) : ((if e.state != .collapsedHuge then e.presentPtes else 0)) ≤ sumActiveBasePtes l := by
  induction l <;> first | grind [findPmd, sumActiveBasePtes] | grind (splits := 20) [findPmd, sumActiveBasePtes, Option.isSome]
theorem updPmd_length (k : Nat) (fn : PmdRange → PmdRange) (l : List PmdRange) : (updPmd k fn l).length = l.length := by
  induction l <;> first | grind [updPmd] | grind (splits := 20) [updPmd, Option.isSome]
theorem NoDupPmdIds_updPmd (k : Nat) (fn : PmdRange → PmdRange) (l : List PmdRange) (hf : ∀ e, (fn e).pmdId = e.pmdId) (h : NoDupPmdIds l) : NoDupPmdIds (updPmd k fn l) := by
  induction l <;> first | grind [updPmd, NoDupPmdIds, findPmd_mem, updPmd_mem] | grind (splits := 20) [updPmd, NoDupPmdIds, findPmd_mem, updPmd_mem, Option.isSome]
theorem sumActiveBasePtes_append (l m : List PmdRange) : sumActiveBasePtes (l ++ m) = sumActiveBasePtes l + sumActiveBasePtes m := by
  induction l <;> first | grind [sumActiveBasePtes] | grind (splits := 20) [sumActiveBasePtes, Option.isSome]
theorem NoDupPmdIds_append (l : List PmdRange) (a : PmdRange) (h : NoDupPmdIds l) (h2 : ∀ x ∈ l, x.pmdId ≠ a.pmdId) : NoDupPmdIds (l ++ [a]) := by
  induction l <;> first | grind [NoDupPmdIds] | grind (splits := 20) [NoDupPmdIds, Option.isSome]
theorem NoDupPmdIds_cat_pmdId (l m : List PmdRange) : NoDupPmdIds (l ++ m) ↔ NoDupPmdIds l ∧ NoDupPmdIds m ∧ ∀ x ∈ l, ∀ y ∈ m, x.pmdId ≠ y.pmdId := by
  induction l <;> first | grind [NoDupPmdIds] | grind (splits := 20) [NoDupPmdIds, Option.isSome]
theorem findPmd_gs (pid : Nat) (l : List PmdRange) (x : PmdRange) (h : findPmd pid l = some x) : x ∈ l ∧ (x.pmdId == pid) := by
  induction l <;> first | grind [findPmd] | grind (splits := 20) [findPmd, Option.isSome]
theorem findPmd_gn (pid : Nat) (l : List PmdRange) (h : findPmd pid l = none) : ∀ x ∈ l, ¬(x.pmdId == pid) := by
  induction l <;> first | grind [findPmd] | grind (splits := 20) [findPmd, Option.isSome]
theorem countPmd_app_add (st : PmdState) (l m : List PmdRange) : countPmd st (l ++ m) = countPmd st l + countPmd st m := by
  induction l <;> first | grind [countPmd] | grind (splits := 20) [countPmd, Option.isSome]
theorem sumActiveBasePtes_app_add  (l m : List PmdRange) : sumActiveBasePtes  (l ++ m) = sumActiveBasePtes  l + sumActiveBasePtes  m := by
  induction l <;> first | grind [sumActiveBasePtes] | grind (splits := 20) [sumActiveBasePtes, Option.isSome]
theorem sumCollapsedPtes_app_add (ord : Nat) (l m : List PmdRange) : sumCollapsedPtes ord (l ++ m) = sumCollapsedPtes ord l + sumCollapsedPtes ord m := by
  induction l <;> first | grind [sumCollapsedPtes] | grind (splits := 20) [sumCollapsedPtes, Option.isSome]
theorem countPmd_updPmd (st : PmdState) (k : Nat) (fn : PmdRange → PmdRange) (l : List PmdRange) (e : PmdRange) (h : findPmd k l = some e) : countPmd st (updPmd k fn l) + ((if e.state == st then 1 else 0)) = countPmd st l + ((if (fn e).state == st then 1 else 0)) := by
  induction l <;> first | grind [findPmd, updPmd, countPmd] | grind (splits := 20) [findPmd, updPmd, countPmd, Option.isSome]
theorem sumCollapsedPtes_updPmd (ord : Nat) (k : Nat) (fn : PmdRange → PmdRange) (l : List PmdRange) (e : PmdRange) (h : findPmd k l = some e) : sumCollapsedPtes ord (updPmd k fn l) + ((if e.state == .collapsedHuge then ord else 0)) = sumCollapsedPtes ord l + ((if (fn e).state == .collapsedHuge then ord else 0)) := by
  induction l <;> first | grind [findPmd, updPmd, sumCollapsedPtes] | grind (splits := 20) [findPmd, updPmd, sumCollapsedPtes, Option.isSome]
theorem countPmd_findPmd_ge (st : PmdState) (k : Nat) (l : List PmdRange) (e : PmdRange) (h : findPmd k l = some e) : ((if e.state == st then 1 else 0)) ≤ countPmd st l := by
  induction l <;> first | grind [findPmd, countPmd] | grind (splits := 20) [findPmd, countPmd, Option.isSome]
theorem sumCollapsedPtes_findPmd_ge (ord : Nat) (k : Nat) (l : List PmdRange) (e : PmdRange) (h : findPmd k l = some e) : ((if e.state == .collapsedHuge then ord else 0)) ≤ sumCollapsedPtes ord l := by
  induction l <;> first | grind [findPmd, sumCollapsedPtes] | grind (splits := 20) [findPmd, sumCollapsedPtes, Option.isSome]
theorem NoDupPmdIds_n_hh (l : List PmdRange) : (NoDupPmdIds l) ↔ (l.map (·.pmdId)).Nodup := by
  induction l with
  | nil => simp [NoDupPmdIds]
  | cons a0 t ih => simp only [NoDupPmdIds, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupPmdIds_ap_id (a : PmdRange) (l : List PmdRange) (h : NoDupPmdIds l) (h2 : ∀ x ∈ l, x.pmdId ≠ a.pmdId) : NoDupPmdIds (l ++ [a]) := by
  rw [NoDupPmdIds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updPmd_pmdId_s_hh (pid : Nat) (fn : PmdRange → PmdRange) (l : List PmdRange) (hf_fn : ∀ x, (fn x).pmdId = x.pmdId) : ((updPmd pid fn l).map (·.pmdId)).Sublist (l.map (·.pmdId)) := by
  induction l with
  | nil => simp [updPmd]
  | cons a0 t ih =>
    simp only [updPmd, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupPmdIds_updPmd_id (pid : Nat) (fn : PmdRange → PmdRange) (l : List PmdRange) (hf_fn : ∀ x, (fn x).pmdId = x.pmdId) (h : NoDupPmdIds l) : NoDupPmdIds (updPmd pid fn l) := by
  rw [NoDupPmdIds_n_hh] at h ⊢; exact h.sublist (updPmd_pmdId_s_hh pid fn l hf_fn)
theorem countPmd_findPmd_fle (st : PmdState) (k0 : Nat) (l0 : List PmdRange) (e0 : PmdRange) (h : findPmd k0 l0 = some e0) : (if e0.state == st then 1 else 0) ≤ countPmd st l0 := by
  induction l0 with
  | nil => simp [findPmd] at h
  | cons a0 t0 ih =>
    simp only [findPmd] at h; split at h
    · cases h; simp only [countPmd]; omega
    · have := ih h; simp only [countPmd]; omega
theorem sumActiveBasePtes_findPmd_fle  (k0 : Nat) (l0 : List PmdRange) (e0 : PmdRange) (h : findPmd k0 l0 = some e0) : (if e0.state != .collapsedHuge then e0.presentPtes else 0) ≤ sumActiveBasePtes l0 := by
  induction l0 with
  | nil => simp [findPmd] at h
  | cons a0 t0 ih =>
    simp only [findPmd] at h; split at h
    · cases h; simp only [sumActiveBasePtes]; omega
    · have := ih h; simp only [sumActiveBasePtes]; omega
theorem sumCollapsedPtes_findPmd_fle (ord : Nat) (k0 : Nat) (l0 : List PmdRange) (e0 : PmdRange) (h : findPmd k0 l0 = some e0) : (if e0.state == .collapsedHuge then ord else 0) ≤ sumCollapsedPtes ord l0 := by
  induction l0 with
  | nil => simp [findPmd] at h
  | cons a0 t0 ih =>
    simp only [findPmd] at h; split at h
    · cases h; simp only [sumCollapsedPtes]; omega
    · have := ih h; simp only [sumCollapsedPtes]; omega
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
theorem NoDupPmdIds_PmdRange_pmdId_uq_hh (l : List PmdRange) (hn : NoDupPmdIds l) (x y : PmdRange) (hx : x ∈ l) (hy : y ∈ l) (e : x.pmdId = y.pmdId) : x = y := by
  rw [NoDupPmdIds_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updPmd_yw (pid0 : Nat) (fn0 : PmdRange → PmdRange) (l : List PmdRange) (x : PmdRange) (h : x ∈ updPmd pid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.pmdId = pid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updPmd] at h
  | cons a0 t ih => simp only [updPmd] at h; grind
theorem updPmd_yz_hh (pid0 : Nat) (fn0 : PmdRange → PmdRange) (l : List PmdRange) (h : ∀ y ∈ l, y.pmdId ≠ pid0) : updPmd pid0 fn0 l = l := by
  induction l with
  | nil => simp [updPmd]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updPmd, *]
theorem updPmd_pmdId_yk_hh (pid0 : Nat) (fn0 : PmdRange → PmdRange) (l : List PmdRange) (hf : ∀ y, (fn0 y).pmdId = y.pmdId) (hn : (l.map (·.pmdId)).Nodup) (x : PmdRange) (h : x ∈ updPmd pid0 fn0 l) : (x ∈ l ∧ x.pmdId ≠ pid0) ∨ ∃ y ∈ l, y.pmdId = pid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updPmd] at h
  | cons a0 t ih => have hz := updPmd_yz_hh pid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updPmd] at h; grind
theorem countPmd_updPmd_ym_hh (st0 : PmdState) (pid0 : Nat) (fn0 : PmdRange → PmdRange) (l : List PmdRange) (e : PmdRange) (hn : (l.map (·.pmdId)).Nodup) (hm : e ∈ l) (hk : e.pmdId = pid0) : countPmd st0 (updPmd pid0 fn0 l) + countPmd st0 [e] = countPmd st0 l + countPmd st0 [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updPmd_yz_hh pid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updPmd, countPmd, w, hk]; try omega
    · have := i g; have c : ¬ (a0.pmdId = pid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updPmd, countPmd, c] at *; omega
theorem countPmd_updPmd_NoDupPmdIds_yp_hh (st0 : PmdState) (pid0 : Nat) (fn0 : PmdRange → PmdRange) (l : List PmdRange) (e : PmdRange) (hn : NoDupPmdIds l) (hm : e ∈ l) (hk : e.pmdId = pid0) : countPmd st0 (updPmd pid0 fn0 l) + countPmd st0 [e] = countPmd st0 l + countPmd st0 [fn0 e] := by
  rw [NoDupPmdIds_n_hh] at hn; exact countPmd_updPmd_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countPmd_updPmd_NoDupPmdIds_yp_hh => countPmd st0 (updPmd pid0 fn0 l), e ∈ l
theorem sumActiveBasePtes_updPmd_ym_hh  (pid0 : Nat) (fn0 : PmdRange → PmdRange) (l : List PmdRange) (e : PmdRange) (hn : (l.map (·.pmdId)).Nodup) (hm : e ∈ l) (hk : e.pmdId = pid0) : sumActiveBasePtes  (updPmd pid0 fn0 l) + sumActiveBasePtes  [e] = sumActiveBasePtes  l + sumActiveBasePtes  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updPmd_yz_hh pid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updPmd, sumActiveBasePtes, w, hk]; try omega
    · have := i g; have c : ¬ (a0.pmdId = pid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updPmd, sumActiveBasePtes, c] at *; omega
theorem sumActiveBasePtes_updPmd_NoDupPmdIds_yp_hh  (pid0 : Nat) (fn0 : PmdRange → PmdRange) (l : List PmdRange) (e : PmdRange) (hn : NoDupPmdIds l) (hm : e ∈ l) (hk : e.pmdId = pid0) : sumActiveBasePtes  (updPmd pid0 fn0 l) + sumActiveBasePtes  [e] = sumActiveBasePtes  l + sumActiveBasePtes  [fn0 e] := by
  rw [NoDupPmdIds_n_hh] at hn; exact sumActiveBasePtes_updPmd_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumActiveBasePtes_updPmd_NoDupPmdIds_yp_hh => sumActiveBasePtes  (updPmd pid0 fn0 l), e ∈ l
theorem sumCollapsedPtes_updPmd_ym_hh (ord0 : Nat) (pid0 : Nat) (fn0 : PmdRange → PmdRange) (l : List PmdRange) (e : PmdRange) (hn : (l.map (·.pmdId)).Nodup) (hm : e ∈ l) (hk : e.pmdId = pid0) : sumCollapsedPtes ord0 (updPmd pid0 fn0 l) + sumCollapsedPtes ord0 [e] = sumCollapsedPtes ord0 l + sumCollapsedPtes ord0 [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updPmd_yz_hh pid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updPmd, sumCollapsedPtes, w, hk]; try omega
    · have := i g; have c : ¬ (a0.pmdId = pid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updPmd, sumCollapsedPtes, c] at *; omega
theorem sumCollapsedPtes_updPmd_NoDupPmdIds_yp_hh (ord0 : Nat) (pid0 : Nat) (fn0 : PmdRange → PmdRange) (l : List PmdRange) (e : PmdRange) (hn : NoDupPmdIds l) (hm : e ∈ l) (hk : e.pmdId = pid0) : sumCollapsedPtes ord0 (updPmd pid0 fn0 l) + sumCollapsedPtes ord0 [e] = sumCollapsedPtes ord0 l + sumCollapsedPtes ord0 [fn0 e] := by
  rw [NoDupPmdIds_n_hh] at hn; exact sumCollapsedPtes_updPmd_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumCollapsedPtes_updPmd_NoDupPmdIds_yp_hh => sumCollapsedPtes ord0 (updPmd pid0 fn0 l), e ∈ l
theorem updPmd_findPmd_fs (pid0 : Nat) (fn0 : PmdRange → PmdRange) (l : List PmdRange) (hf : ∀ y, (fn0 y).pmdId = y.pmdId) : findPmd pid0 (updPmd pid0 fn0 l) = (findPmd pid0 l).map fn0 := by
  induction l with
  | nil => simp [updPmd, findPmd]
  | cons a0 t ih => by_cases c : a0.pmdId = pid0 <;> simp [updPmd, findPmd, c, hf, ih]
theorem updPmd_findPmd_fo (pid0 : Nat) (fn0 : PmdRange → PmdRange) (l : List PmdRange) (j : Nat) (hf : ∀ y, (fn0 y).pmdId = y.pmdId) (hj : j ≠ pid0) : findPmd j (updPmd pid0 fn0 l) = findPmd j l := by
  induction l with
  | nil => simp [updPmd, findPmd]
  | cons a0 t ih => by_cases c : a0.pmdId = pid0 <;> by_cases c2 : a0.pmdId = j <;> first | (simp [updPmd, findPmd, c, c2, hf, ih]; done) | (simp [updPmd, findPmd, c, c2, hf, ih] <;> simp_all; done) | grind [updPmd, findPmd]
theorem updPmd_NoDupPmdIds_yi_hh (pid0 : Nat) (fn0 : PmdRange → PmdRange) (l : List PmdRange) (y : PmdRange) (hn : NoDupPmdIds l) (h : y ∈ l) : (y ∈ updPmd pid0 fn0 l ∧ y.pmdId ≠ pid0) ∨ (fn0 y ∈ updPmd pid0 fn0 l ∧ y.pmdId = pid0) := by
  rw [NoDupPmdIds_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updPmd_yz_hh pid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.pmdId = pid0
      · exact Or.inr ⟨by simp [updPmd, c], c⟩
      · exact Or.inl ⟨by simp [updPmd, c], c⟩
    · by_cases c : a0.pmdId = pid0
      · have e : y.pmdId ≠ pid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updPmd, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updPmd, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updPmd, c, q.1], q.2⟩
grind_pattern updPmd_NoDupPmdIds_yi_hh => updPmd pid0 fn0 l, y ∈ l
theorem updPmd_NoDupPmdIds_ye_hh (pid0 : Nat) (fn0 : PmdRange → PmdRange) (l : List PmdRange) (e x : PmdRange) (hf : ∀ y, (fn0 y).pmdId = y.pmdId) (hn : NoDupPmdIds l) (hm : e ∈ l) (hk : e.pmdId = pid0) (h : x ∈ updPmd pid0 fn0 l) : (x ∈ l ∧ x.pmdId ≠ pid0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupPmdIds_n_hh] at q
  rcases updPmd_pmdId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupPmdIds_PmdRange_pmdId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updPmd_NoDupPmdIds_ye_hh => x ∈ updPmd pid0 fn0 l, e ∈ l
theorem updPmd_NoDupPmdIds_yk (pid0 : Nat) (fn0 : PmdRange → PmdRange) (l : List PmdRange) (hf : ∀ y, (fn0 y).pmdId = y.pmdId) (hn : NoDupPmdIds l) (x : PmdRange) (h : x ∈ updPmd pid0 fn0 l) : (x ∈ l ∧ x.pmdId ≠ pid0) ∨ ∃ y ∈ l, y.pmdId = pid0 ∧ x = fn0 y := by
  rw [NoDupPmdIds_n_hh] at hn; exact updPmd_pmdId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findPmd_pk_hh (pid0 : Nat) (l : List PmdRange) (e : PmdRange) (h : findPmd pid0 l = some e) : e ∈ l ∧ (e.pmdId == pid0) := by
  induction l generalizing e with
  | nil => simp [findPmd] at h
  | cons a0 t ih => first | grind [findPmd] | (simp only [findPmd] at h; (repeat' split at h) <;> grind)
grind_pattern findPmd_pk_hh => findPmd pid0 l, some e
theorem findPmd_pk (pid0 : Nat) (l : List PmdRange) (e : PmdRange) (h : findPmd pid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findPmd] at h
  | cons a0 t ih => first | grind [findPmd] | (simp only [findPmd] at h; (repeat' split at h) <;> grind)
theorem countPmd_ml_hh (st0 : PmdState) (l : List PmdRange) (e : PmdRange) (h : e ∈ l) : countPmd st0 [e] ≤ countPmd st0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countPmd]; omega
                    · have := ih g; simp only [countPmd] at *; omega
grind_pattern countPmd_ml_hh => countPmd st0 l, e ∈ l
theorem sumActiveBasePtes_ml_hh  (l : List PmdRange) (e : PmdRange) (h : e ∈ l) : sumActiveBasePtes  [e] ≤ sumActiveBasePtes  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumActiveBasePtes]; omega
                    · have := ih g; simp only [sumActiveBasePtes] at *; omega
grind_pattern sumActiveBasePtes_ml_hh => sumActiveBasePtes  l, e ∈ l
theorem sumCollapsedPtes_ml_hh (ord0 : Nat) (l : List PmdRange) (e : PmdRange) (h : e ∈ l) : sumCollapsedPtes ord0 [e] ≤ sumCollapsedPtes ord0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumCollapsedPtes]; omega
                    · have := ih g; simp only [sumCollapsedPtes] at *; omega
grind_pattern sumCollapsedPtes_ml_hh => sumCollapsedPtes ord0 l, e ∈ l
theorem NoDupPmdIds_pw_hh (l : List PmdRange) : NoDupPmdIds l ↔ l.Pairwise (fun uu vv => uu.pmdId ≠ vv.pmdId) := by
  induction l with
  | nil => simp [NoDupPmdIds]
  | cons a t ih => first | (simp only [NoDupPmdIds, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupPmdIds]
    | cons c u =>
      simp only [NoDupPmdIds] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupPmdIds_sl_hh (l m : List PmdRange) (h : m.Sublist l) (h2 : NoDupPmdIds l) : NoDupPmdIds m := by
  rw [NoDupPmdIds_pw_hh] at *; exact h2.sublist h
theorem NoDupPmdIds_tail_sq (l : List PmdRange) (h : NoDupPmdIds l) : NoDupPmdIds l.tail := NoDupPmdIds_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupPmdIds_dropLast_sq (l : List PmdRange) (h : NoDupPmdIds l) : NoDupPmdIds l.dropLast := NoDupPmdIds_sl_hh _ _ (List.dropLast_sublist _) h
--auto


set_option maxHeartbeats 0 in
theorem step_ok (s : KhugeState) (op : KhugeOp) (h : ValidKhuge s) : ValidKhuge (stepKhuge s op) := by
  simp only [ValidKhuge] at h
  cases op <;> (try simp only [stepKhuge]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidKhuge]); (repeat' apply And.intro)))
  · grind [findPmd, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_gs, findPmd_gn, findPmd_pk]
  · grind [findPmd, NoDupPmdIds, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_uniq, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, findPmd_gs, findPmd_gn, NoDupPmdIds_ap_id, findPmd_pk, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq]
  · grind [findPmd, countPmd, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_gs, findPmd_gn, countPmd_app_add, findPmd_pk]
  · grind [findPmd, countPmd, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_gs, findPmd_gn, countPmd_app_add, findPmd_pk]
  · grind [findPmd, countPmd, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_gs, findPmd_gn, countPmd_app_add, findPmd_pk]
  · grind [findPmd, countPmd, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_gs, findPmd_gn, countPmd_app_add, findPmd_pk]
  · grind [findPmd, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_gs, findPmd_gn, findPmd_pk]
  · grind [findPmd, sumActiveBasePtes, findPmd_mem, findPmd_none, findPmd_isNone, sumActiveBasePtes_append, findPmd_gs, findPmd_gn, sumActiveBasePtes_app_add, findPmd_pk]
  · grind [findPmd, sumCollapsedPtes, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_gs, findPmd_gn, sumCollapsedPtes_app_add, findPmd_pk]
  · omega
  · grind [findPmd, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_gs, findPmd_gn, findPmd_pk]
  · grind [findPmd, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_gs, findPmd_gn, findPmd_pk]
  · grind [findPmd, updPmd, NoDupPmdIds, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_uniq, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, updPmd_length, NoDupPmdIds_updPmd, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, findPmd_gs, findPmd_gn, NoDupPmdIds_ap_id, NoDupPmdIds_updPmd_id, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq]
  · grind [findPmd, updPmd, countPmd, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, countPmd_app_add, countPmd_updPmd, countPmd_findPmd_ge, countPmd_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [findPmd, updPmd, countPmd, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, countPmd_app_add, countPmd_updPmd, countPmd_findPmd_ge, countPmd_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [findPmd, updPmd, countPmd, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, countPmd_app_add, countPmd_updPmd, countPmd_findPmd_ge, countPmd_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [findPmd, updPmd, countPmd, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, countPmd_app_add, countPmd_updPmd, countPmd_findPmd_ge, countPmd_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [findPmd, updPmd, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [findPmd, updPmd, sumActiveBasePtes, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, sumActiveBasePtes_updPmd, sumActiveBasePtes_findPmd_le, updPmd_length, sumActiveBasePtes_append, findPmd_gs, findPmd_gn, sumActiveBasePtes_app_add, sumActiveBasePtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [findPmd, updPmd, sumCollapsedPtes, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, sumCollapsedPtes_app_add, sumCollapsedPtes_updPmd, sumCollapsedPtes_findPmd_ge, sumCollapsedPtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · omega
  · grind [findPmd, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_gs, findPmd_gn, findPmd_pk]
  · grind [findPmd, updPmd, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, sumActiveBasePtes_updPmd, updPmd_length, NoDupPmdIds_updPmd, findPmd_gs, findPmd_gn, countPmd_updPmd, sumCollapsedPtes_updPmd, NoDupPmdIds_updPmd_id, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk]
  · grind [findPmd, updPmd, NoDupPmdIds, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_uniq, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, updPmd_length, NoDupPmdIds_updPmd, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, findPmd_gs, findPmd_gn, NoDupPmdIds_ap_id, NoDupPmdIds_updPmd_id, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq]
  · grind [findPmd, updPmd, countPmd, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, countPmd_app_add, countPmd_updPmd, countPmd_findPmd_ge, countPmd_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [findPmd, updPmd, countPmd, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, countPmd_app_add, countPmd_updPmd, countPmd_findPmd_ge, countPmd_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [findPmd, updPmd, countPmd, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, countPmd_app_add, countPmd_updPmd, countPmd_findPmd_ge, countPmd_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [findPmd, updPmd, countPmd, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, countPmd_app_add, countPmd_updPmd, countPmd_findPmd_ge, countPmd_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [findPmd, updPmd, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [findPmd, updPmd, sumActiveBasePtes, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, sumActiveBasePtes_updPmd, sumActiveBasePtes_findPmd_le, updPmd_length, sumActiveBasePtes_append, findPmd_gs, findPmd_gn, sumActiveBasePtes_app_add, sumActiveBasePtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [findPmd, updPmd, sumCollapsedPtes, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, sumCollapsedPtes_app_add, sumCollapsedPtes_updPmd, sumCollapsedPtes_findPmd_ge, sumCollapsedPtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · omega
  · grind [findPmd, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_gs, findPmd_gn, findPmd_pk]
  · grind [findPmd, updPmd, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, sumActiveBasePtes_updPmd, updPmd_length, NoDupPmdIds_updPmd, findPmd_gs, findPmd_gn, countPmd_updPmd, sumCollapsedPtes_updPmd, NoDupPmdIds_updPmd_id, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk]
  · grind [findPmd, updPmd, NoDupPmdIds, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_uniq, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, updPmd_length, NoDupPmdIds_updPmd, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, findPmd_gs, findPmd_gn, NoDupPmdIds_ap_id, NoDupPmdIds_updPmd_id, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq]
  · grind [findPmd, updPmd, countPmd, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, countPmd_app_add, countPmd_updPmd, countPmd_findPmd_ge, countPmd_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [findPmd, updPmd, countPmd, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, countPmd_app_add, countPmd_updPmd, countPmd_findPmd_ge, countPmd_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [findPmd, updPmd, countPmd, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, countPmd_app_add, countPmd_updPmd, countPmd_findPmd_ge, countPmd_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [findPmd, updPmd, countPmd, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, countPmd_app_add, countPmd_updPmd, countPmd_findPmd_ge, countPmd_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [findPmd, updPmd, countPmd, sumActiveBasePtes, sumCollapsedPtes, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [findPmd, updPmd, sumActiveBasePtes, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, sumActiveBasePtes_updPmd, sumActiveBasePtes_findPmd_le, updPmd_length, sumActiveBasePtes_append, findPmd_gs, findPmd_gn, sumActiveBasePtes_app_add, sumActiveBasePtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [findPmd, updPmd, sumCollapsedPtes, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, sumCollapsedPtes_app_add, sumCollapsedPtes_updPmd, sumCollapsedPtes_findPmd_ge, sumCollapsedPtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · omega
  · grind [findPmd, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_gs, findPmd_gn, findPmd_pk]
  · grind [findPmd, updPmd, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [NoDupPmdIds, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, NoDupPmdIds_ap_id, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq]
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · grind [NoDupPmdIds, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, NoDupPmdIds_ap_id, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq]
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind []
  · grind [findPmd, updPmd, NoDupPmdIds, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_uniq, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, updPmd_length, NoDupPmdIds_updPmd, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, findPmd_gs, findPmd_gn, NoDupPmdIds_ap_id, NoDupPmdIds_updPmd_id, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq]
  · grind [findPmd, updPmd, countPmd, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, countPmd_app_add, countPmd_updPmd, countPmd_findPmd_ge, countPmd_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [findPmd, updPmd, countPmd, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, countPmd_app_add, countPmd_updPmd, countPmd_findPmd_ge, countPmd_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [findPmd, updPmd, countPmd, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, countPmd_app_add, countPmd_updPmd, countPmd_findPmd_ge, countPmd_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [findPmd, updPmd, countPmd, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, countPmd_app_add, countPmd_updPmd, countPmd_findPmd_ge, countPmd_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [findPmd, updPmd, countPmd, sumActiveBasePtes, sumCollapsedPtes, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [findPmd, updPmd, sumActiveBasePtes, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, sumActiveBasePtes_updPmd, sumActiveBasePtes_findPmd_le, updPmd_length, sumActiveBasePtes_append, findPmd_gs, findPmd_gn, sumActiveBasePtes_app_add, sumActiveBasePtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [findPmd, updPmd, sumCollapsedPtes, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, sumCollapsedPtes_app_add, sumCollapsedPtes_updPmd, sumCollapsedPtes_findPmd_ge, sumCollapsedPtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · omega
  · grind [findPmd, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_gs, findPmd_gn, findPmd_pk]
  · grind [findPmd, updPmd, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [findPmd, updPmd, NoDupPmdIds, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_uniq, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, updPmd_length, NoDupPmdIds_updPmd, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, findPmd_gs, findPmd_gn, NoDupPmdIds_ap_id, NoDupPmdIds_updPmd_id, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq]
  · grind [findPmd, updPmd, countPmd, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, countPmd_app_add, countPmd_updPmd, countPmd_findPmd_ge, countPmd_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [findPmd, updPmd, countPmd, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, countPmd_app_add, countPmd_updPmd, countPmd_findPmd_ge, countPmd_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [findPmd, updPmd, countPmd, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, countPmd_app_add, countPmd_updPmd, countPmd_findPmd_ge, countPmd_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [findPmd, updPmd, countPmd, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, countPmd_app_add, countPmd_updPmd, countPmd_findPmd_ge, countPmd_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [findPmd, updPmd, countPmd, sumActiveBasePtes, sumCollapsedPtes, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [findPmd, updPmd, sumActiveBasePtes, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, sumActiveBasePtes_updPmd, sumActiveBasePtes_findPmd_le, updPmd_length, sumActiveBasePtes_append, findPmd_gs, findPmd_gn, sumActiveBasePtes_app_add, sumActiveBasePtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [findPmd, updPmd, sumCollapsedPtes, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, sumCollapsedPtes_app_add, sumCollapsedPtes_updPmd, sumCollapsedPtes_findPmd_ge, sumCollapsedPtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
  · grind [findPmd, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_gs, findPmd_gn, findPmd_pk]
  · grind [findPmd, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_gs, findPmd_gn, findPmd_pk]
  · grind [findPmd, updPmd, findPmd_mem, findPmd_none, findPmd_isNone, updPmd_mem, updPmd_same, updPmd_other, updPmd_length, findPmd_gs, findPmd_gn, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, findPmd_pk]
theorem run_ok (ops : List KhugeOp) : ∀ s, ValidKhuge s → ValidKhuge (runKhuge s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidKhuge (initKhuge ) := by
  first | (simp [ValidKhuge, initKhuge, findPmd, updPmd, countPmd, sumActiveBasePtes, sumCollapsedPtes, NoDupPmdIds, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_uniq, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, sumActiveBasePtes_updPmd, sumActiveBasePtes_findPmd_le, updPmd_length, NoDupPmdIds_updPmd, sumActiveBasePtes_append, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, findPmd_gs, findPmd_gn, countPmd_app_add, sumActiveBasePtes_app_add, sumCollapsedPtes_app_add, countPmd_updPmd, sumCollapsedPtes_updPmd, countPmd_findPmd_ge, sumCollapsedPtes_findPmd_ge, NoDupPmdIds_ap_id, NoDupPmdIds_updPmd_id, countPmd_findPmd_fle, sumActiveBasePtes_findPmd_fle, sumCollapsedPtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq]; done) | grind [ValidKhuge, initKhuge, findPmd, updPmd, countPmd, sumActiveBasePtes, sumCollapsedPtes, NoDupPmdIds, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_uniq, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, sumActiveBasePtes_updPmd, sumActiveBasePtes_findPmd_le, updPmd_length, NoDupPmdIds_updPmd, sumActiveBasePtes_append, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, findPmd_gs, findPmd_gn, countPmd_app_add, sumActiveBasePtes_app_add, sumCollapsedPtes_app_add, countPmd_updPmd, sumCollapsedPtes_updPmd, countPmd_findPmd_ge, sumCollapsedPtes_findPmd_ge, NoDupPmdIds_ap_id, NoDupPmdIds_updPmd_id, countPmd_findPmd_fle, sumActiveBasePtes_findPmd_fle, sumCollapsedPtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq] | (simp [ValidKhuge, initKhuge, findPmd, updPmd, countPmd, sumActiveBasePtes, sumCollapsedPtes, NoDupPmdIds, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_uniq, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, sumActiveBasePtes_updPmd, sumActiveBasePtes_findPmd_le, updPmd_length, NoDupPmdIds_updPmd, sumActiveBasePtes_append, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, findPmd_gs, findPmd_gn, countPmd_app_add, sumActiveBasePtes_app_add, sumCollapsedPtes_app_add, countPmd_updPmd, sumCollapsedPtes_updPmd, countPmd_findPmd_ge, sumCollapsedPtes_findPmd_ge, NoDupPmdIds_ap_id, NoDupPmdIds_updPmd_id, countPmd_findPmd_fle, sumActiveBasePtes_findPmd_fle, sumCollapsedPtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq]; omega)
theorem reach_ok  (ops : List KhugeOp) : ValidKhuge (runKhuge (initKhuge ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runKhuge (initKhuge ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidKhuge, initKhuge, findPmd, updPmd, countPmd, sumActiveBasePtes, sumCollapsedPtes, NoDupPmdIds, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_uniq, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, sumActiveBasePtes_updPmd, sumActiveBasePtes_findPmd_le, updPmd_length, NoDupPmdIds_updPmd, sumActiveBasePtes_append, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, findPmd_gs, findPmd_gn, countPmd_app_add, sumActiveBasePtes_app_add, sumCollapsedPtes_app_add, countPmd_updPmd, sumCollapsedPtes_updPmd, countPmd_findPmd_ge, sumCollapsedPtes_findPmd_ge, NoDupPmdIds_ap_id, NoDupPmdIds_updPmd_id, countPmd_findPmd_fle, sumActiveBasePtes_findPmd_fle, sumCollapsedPtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq]; done) | grind [ValidKhuge, initKhuge, findPmd, updPmd, countPmd, sumActiveBasePtes, sumCollapsedPtes, NoDupPmdIds, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_uniq, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, sumActiveBasePtes_updPmd, sumActiveBasePtes_findPmd_le, updPmd_length, NoDupPmdIds_updPmd, sumActiveBasePtes_append, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, findPmd_gs, findPmd_gn, countPmd_app_add, sumActiveBasePtes_app_add, sumCollapsedPtes_app_add, countPmd_updPmd, sumCollapsedPtes_updPmd, countPmd_findPmd_ge, sumCollapsedPtes_findPmd_ge, NoDupPmdIds_ap_id, NoDupPmdIds_updPmd_id, countPmd_findPmd_fle, sumActiveBasePtes_findPmd_fle, sumCollapsedPtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq] | (simp [ValidKhuge, initKhuge, findPmd, updPmd, countPmd, sumActiveBasePtes, sumCollapsedPtes, NoDupPmdIds, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_uniq, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, sumActiveBasePtes_updPmd, sumActiveBasePtes_findPmd_le, updPmd_length, NoDupPmdIds_updPmd, sumActiveBasePtes_append, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, findPmd_gs, findPmd_gn, countPmd_app_add, sumActiveBasePtes_app_add, sumCollapsedPtes_app_add, countPmd_updPmd, sumCollapsedPtes_updPmd, countPmd_findPmd_ge, sumCollapsedPtes_findPmd_ge, NoDupPmdIds_ap_id, NoDupPmdIds_updPmd_id, countPmd_findPmd_fle, sumActiveBasePtes_findPmd_fle, sumCollapsedPtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq]; omega))
  · (simp_all [findPmd, updPmd, countPmd, sumActiveBasePtes, sumCollapsedPtes, initKhuge, stepKhuge, runKhuge, NoDupPmdIds, ValidKhuge, khugeWitnessTrace, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_uniq, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, sumActiveBasePtes_updPmd, sumActiveBasePtes_findPmd_le, updPmd_length, NoDupPmdIds_updPmd, sumActiveBasePtes_append, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, findPmd_gs, findPmd_gn, countPmd_app_add, sumActiveBasePtes_app_add, sumCollapsedPtes_app_add, countPmd_updPmd, sumCollapsedPtes_updPmd, countPmd_findPmd_ge, sumCollapsedPtes_findPmd_ge, NoDupPmdIds_ap_id, NoDupPmdIds_updPmd_id, countPmd_findPmd_fle, sumActiveBasePtes_findPmd_fle, sumCollapsedPtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq]; done)
  · (simp_all [findPmd, updPmd, countPmd, sumActiveBasePtes, sumCollapsedPtes, initKhuge, stepKhuge, runKhuge, NoDupPmdIds, ValidKhuge, khugeWitnessTrace, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_uniq, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, sumActiveBasePtes_updPmd, sumActiveBasePtes_findPmd_le, updPmd_length, NoDupPmdIds_updPmd, sumActiveBasePtes_append, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, findPmd_gs, findPmd_gn, countPmd_app_add, sumActiveBasePtes_app_add, sumCollapsedPtes_app_add, countPmd_updPmd, sumCollapsedPtes_updPmd, countPmd_findPmd_ge, sumCollapsedPtes_findPmd_ge, NoDupPmdIds_ap_id, NoDupPmdIds_updPmd_id, countPmd_findPmd_fle, sumActiveBasePtes_findPmd_fle, sumCollapsedPtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq]; done)
  · (simp_all [findPmd, updPmd, countPmd, sumActiveBasePtes, sumCollapsedPtes, initKhuge, stepKhuge, runKhuge, NoDupPmdIds, ValidKhuge, khugeWitnessTrace, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_uniq, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, sumActiveBasePtes_updPmd, sumActiveBasePtes_findPmd_le, updPmd_length, NoDupPmdIds_updPmd, sumActiveBasePtes_append, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, findPmd_gs, findPmd_gn, countPmd_app_add, sumActiveBasePtes_app_add, sumCollapsedPtes_app_add, countPmd_updPmd, sumCollapsedPtes_updPmd, countPmd_findPmd_ge, sumCollapsedPtes_findPmd_ge, NoDupPmdIds_ap_id, NoDupPmdIds_updPmd_id, countPmd_findPmd_fle, sumActiveBasePtes_findPmd_fle, sumCollapsedPtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq]; done)
  · grind [ValidKhuge, stepKhuge, findPmd, updPmd, countPmd, sumActiveBasePtes, sumCollapsedPtes, NoDupPmdIds, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_uniq, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, sumActiveBasePtes_updPmd, sumActiveBasePtes_findPmd_le, updPmd_length, NoDupPmdIds_updPmd, sumActiveBasePtes_append, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, findPmd_gs, findPmd_gn, countPmd_app_add, sumActiveBasePtes_app_add, sumCollapsedPtes_app_add, countPmd_updPmd, sumCollapsedPtes_updPmd, countPmd_findPmd_ge, sumCollapsedPtes_findPmd_ge, NoDupPmdIds_ap_id, NoDupPmdIds_updPmd_id, countPmd_findPmd_fle, sumActiveBasePtes_findPmd_fle, sumCollapsedPtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq]
  · grind [ValidKhuge, stepKhuge, findPmd, updPmd, countPmd, sumActiveBasePtes, sumCollapsedPtes, NoDupPmdIds, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_uniq, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, sumActiveBasePtes_updPmd, sumActiveBasePtes_findPmd_le, updPmd_length, NoDupPmdIds_updPmd, sumActiveBasePtes_append, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, findPmd_gs, findPmd_gn, countPmd_app_add, sumActiveBasePtes_app_add, sumCollapsedPtes_app_add, countPmd_updPmd, sumCollapsedPtes_updPmd, countPmd_findPmd_ge, sumCollapsedPtes_findPmd_ge, NoDupPmdIds_ap_id, NoDupPmdIds_updPmd_id, countPmd_findPmd_fle, sumActiveBasePtes_findPmd_fle, sumCollapsedPtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq]
  · grind [ValidKhuge, stepKhuge, findPmd, updPmd, countPmd, sumActiveBasePtes, sumCollapsedPtes, NoDupPmdIds, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_uniq, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, sumActiveBasePtes_updPmd, sumActiveBasePtes_findPmd_le, updPmd_length, NoDupPmdIds_updPmd, sumActiveBasePtes_append, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, findPmd_gs, findPmd_gn, countPmd_app_add, sumActiveBasePtes_app_add, sumCollapsedPtes_app_add, countPmd_updPmd, sumCollapsedPtes_updPmd, countPmd_findPmd_ge, sumCollapsedPtes_findPmd_ge, NoDupPmdIds_ap_id, NoDupPmdIds_updPmd_id, countPmd_findPmd_fle, sumActiveBasePtes_findPmd_fle, sumCollapsedPtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq]
  · grind [ValidKhuge, stepKhuge, findPmd, updPmd, countPmd, sumActiveBasePtes, sumCollapsedPtes, NoDupPmdIds, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_uniq, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, sumActiveBasePtes_updPmd, sumActiveBasePtes_findPmd_le, updPmd_length, NoDupPmdIds_updPmd, sumActiveBasePtes_append, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, findPmd_gs, findPmd_gn, countPmd_app_add, sumActiveBasePtes_app_add, sumCollapsedPtes_app_add, countPmd_updPmd, sumCollapsedPtes_updPmd, countPmd_findPmd_ge, sumCollapsedPtes_findPmd_ge, NoDupPmdIds_ap_id, NoDupPmdIds_updPmd_id, countPmd_findPmd_fle, sumActiveBasePtes_findPmd_fle, sumCollapsedPtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq]
  · grind [ValidKhuge, stepKhuge, findPmd, updPmd, countPmd, sumActiveBasePtes, sumCollapsedPtes, NoDupPmdIds, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_uniq, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, sumActiveBasePtes_updPmd, sumActiveBasePtes_findPmd_le, updPmd_length, NoDupPmdIds_updPmd, sumActiveBasePtes_append, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, findPmd_gs, findPmd_gn, countPmd_app_add, sumActiveBasePtes_app_add, sumCollapsedPtes_app_add, countPmd_updPmd, sumCollapsedPtes_updPmd, countPmd_findPmd_ge, sumCollapsedPtes_findPmd_ge, NoDupPmdIds_ap_id, NoDupPmdIds_updPmd_id, countPmd_findPmd_fle, sumActiveBasePtes_findPmd_fle, sumCollapsedPtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq]
  · grind [ValidKhuge, stepKhuge, findPmd, updPmd, countPmd, sumActiveBasePtes, sumCollapsedPtes, NoDupPmdIds, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_uniq, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, sumActiveBasePtes_updPmd, sumActiveBasePtes_findPmd_le, updPmd_length, NoDupPmdIds_updPmd, sumActiveBasePtes_append, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, findPmd_gs, findPmd_gn, countPmd_app_add, sumActiveBasePtes_app_add, sumCollapsedPtes_app_add, countPmd_updPmd, sumCollapsedPtes_updPmd, countPmd_findPmd_ge, sumCollapsedPtes_findPmd_ge, NoDupPmdIds_ap_id, NoDupPmdIds_updPmd_id, countPmd_findPmd_fle, sumActiveBasePtes_findPmd_fle, sumCollapsedPtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq]
  · (simp_all [findPmd, updPmd, countPmd, sumActiveBasePtes, sumCollapsedPtes, initKhuge, stepKhuge, runKhuge, NoDupPmdIds, ValidKhuge, khugeWitnessTrace, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_uniq, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, sumActiveBasePtes_updPmd, sumActiveBasePtes_findPmd_le, updPmd_length, NoDupPmdIds_updPmd, sumActiveBasePtes_append, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, findPmd_gs, findPmd_gn, countPmd_app_add, sumActiveBasePtes_app_add, sumCollapsedPtes_app_add, countPmd_updPmd, sumCollapsedPtes_updPmd, countPmd_findPmd_ge, sumCollapsedPtes_findPmd_ge, NoDupPmdIds_ap_id, NoDupPmdIds_updPmd_id, countPmd_findPmd_fle, sumActiveBasePtes_findPmd_fle, sumCollapsedPtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq]; done)
  · (simp_all [findPmd, updPmd, countPmd, sumActiveBasePtes, sumCollapsedPtes, initKhuge, stepKhuge, runKhuge, NoDupPmdIds, ValidKhuge, khugeWitnessTrace, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_uniq, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, sumActiveBasePtes_updPmd, sumActiveBasePtes_findPmd_le, updPmd_length, NoDupPmdIds_updPmd, sumActiveBasePtes_append, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, findPmd_gs, findPmd_gn, countPmd_app_add, sumActiveBasePtes_app_add, sumCollapsedPtes_app_add, countPmd_updPmd, sumCollapsedPtes_updPmd, countPmd_findPmd_ge, sumCollapsedPtes_findPmd_ge, NoDupPmdIds_ap_id, NoDupPmdIds_updPmd_id, countPmd_findPmd_fle, sumActiveBasePtes_findPmd_fle, sumCollapsedPtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq]; done)
  · (simp_all [findPmd, updPmd, countPmd, sumActiveBasePtes, sumCollapsedPtes, initKhuge, stepKhuge, runKhuge, NoDupPmdIds, ValidKhuge, khugeWitnessTrace, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_uniq, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, sumActiveBasePtes_updPmd, sumActiveBasePtes_findPmd_le, updPmd_length, NoDupPmdIds_updPmd, sumActiveBasePtes_append, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, findPmd_gs, findPmd_gn, countPmd_app_add, sumActiveBasePtes_app_add, sumCollapsedPtes_app_add, countPmd_updPmd, sumCollapsedPtes_updPmd, countPmd_findPmd_ge, sumCollapsedPtes_findPmd_ge, NoDupPmdIds_ap_id, NoDupPmdIds_updPmd_id, countPmd_findPmd_fle, sumActiveBasePtes_findPmd_fle, sumCollapsedPtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKhuge]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPmd, updPmd, countPmd, sumActiveBasePtes, sumCollapsedPtes, NoDupPmdIds, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_uniq, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, sumActiveBasePtes_updPmd, sumActiveBasePtes_findPmd_le, updPmd_length, NoDupPmdIds_updPmd, sumActiveBasePtes_append, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, findPmd_gs, findPmd_gn, countPmd_app_add, sumActiveBasePtes_app_add, sumCollapsedPtes_app_add, countPmd_updPmd, sumCollapsedPtes_updPmd, countPmd_findPmd_ge, sumCollapsedPtes_findPmd_ge, NoDupPmdIds_ap_id, NoDupPmdIds_updPmd_id, countPmd_findPmd_fle, sumActiveBasePtes_findPmd_fle, sumCollapsedPtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKhuge]) <;> (repeat' split) <;> first | rfl | grind [findPmd, updPmd, countPmd, sumActiveBasePtes, sumCollapsedPtes, NoDupPmdIds, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_uniq, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, sumActiveBasePtes_updPmd, sumActiveBasePtes_findPmd_le, updPmd_length, NoDupPmdIds_updPmd, sumActiveBasePtes_append, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, findPmd_gs, findPmd_gn, countPmd_app_add, sumActiveBasePtes_app_add, sumCollapsedPtes_app_add, countPmd_updPmd, sumCollapsedPtes_updPmd, countPmd_findPmd_ge, sumCollapsedPtes_findPmd_ge, NoDupPmdIds_ap_id, NoDupPmdIds_updPmd_id, countPmd_findPmd_fle, sumActiveBasePtes_findPmd_fle, sumCollapsedPtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKhuge]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPmd, updPmd, countPmd, sumActiveBasePtes, sumCollapsedPtes, NoDupPmdIds, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_uniq, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, sumActiveBasePtes_updPmd, sumActiveBasePtes_findPmd_le, updPmd_length, NoDupPmdIds_updPmd, sumActiveBasePtes_append, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, findPmd_gs, findPmd_gn, countPmd_app_add, sumActiveBasePtes_app_add, sumCollapsedPtes_app_add, countPmd_updPmd, sumCollapsedPtes_updPmd, countPmd_findPmd_ge, sumCollapsedPtes_findPmd_ge, NoDupPmdIds_ap_id, NoDupPmdIds_updPmd_id, countPmd_findPmd_fle, sumActiveBasePtes_findPmd_fle, sumCollapsedPtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKhuge]) <;> (repeat' split) <;> first | rfl | grind [findPmd, updPmd, countPmd, sumActiveBasePtes, sumCollapsedPtes, NoDupPmdIds, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_uniq, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, sumActiveBasePtes_updPmd, sumActiveBasePtes_findPmd_le, updPmd_length, NoDupPmdIds_updPmd, sumActiveBasePtes_append, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, findPmd_gs, findPmd_gn, countPmd_app_add, sumActiveBasePtes_app_add, sumCollapsedPtes_app_add, countPmd_updPmd, sumCollapsedPtes_updPmd, countPmd_findPmd_ge, sumCollapsedPtes_findPmd_ge, NoDupPmdIds_ap_id, NoDupPmdIds_updPmd_id, countPmd_findPmd_fle, sumActiveBasePtes_findPmd_fle, sumCollapsedPtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKhuge]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPmd, updPmd, countPmd, sumActiveBasePtes, sumCollapsedPtes, NoDupPmdIds, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_uniq, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, sumActiveBasePtes_updPmd, sumActiveBasePtes_findPmd_le, updPmd_length, NoDupPmdIds_updPmd, sumActiveBasePtes_append, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, findPmd_gs, findPmd_gn, countPmd_app_add, sumActiveBasePtes_app_add, sumCollapsedPtes_app_add, countPmd_updPmd, sumCollapsedPtes_updPmd, countPmd_findPmd_ge, sumCollapsedPtes_findPmd_ge, NoDupPmdIds_ap_id, NoDupPmdIds_updPmd_id, countPmd_findPmd_fle, sumActiveBasePtes_findPmd_fle, sumCollapsedPtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKhuge]) <;> (repeat' split) <;> first | rfl | grind [findPmd, updPmd, countPmd, sumActiveBasePtes, sumCollapsedPtes, NoDupPmdIds, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_uniq, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, sumActiveBasePtes_updPmd, sumActiveBasePtes_findPmd_le, updPmd_length, NoDupPmdIds_updPmd, sumActiveBasePtes_append, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, findPmd_gs, findPmd_gn, countPmd_app_add, sumActiveBasePtes_app_add, sumCollapsedPtes_app_add, countPmd_updPmd, sumCollapsedPtes_updPmd, countPmd_findPmd_ge, sumCollapsedPtes_findPmd_ge, NoDupPmdIds_ap_id, NoDupPmdIds_updPmd_id, countPmd_findPmd_fle, sumActiveBasePtes_findPmd_fle, sumCollapsedPtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKhuge]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPmd, updPmd, countPmd, sumActiveBasePtes, sumCollapsedPtes, NoDupPmdIds, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_uniq, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, sumActiveBasePtes_updPmd, sumActiveBasePtes_findPmd_le, updPmd_length, NoDupPmdIds_updPmd, sumActiveBasePtes_append, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, findPmd_gs, findPmd_gn, countPmd_app_add, sumActiveBasePtes_app_add, sumCollapsedPtes_app_add, countPmd_updPmd, sumCollapsedPtes_updPmd, countPmd_findPmd_ge, sumCollapsedPtes_findPmd_ge, NoDupPmdIds_ap_id, NoDupPmdIds_updPmd_id, countPmd_findPmd_fle, sumActiveBasePtes_findPmd_fle, sumCollapsedPtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKhuge]) <;> (repeat' split) <;> first | rfl | grind [findPmd, updPmd, countPmd, sumActiveBasePtes, sumCollapsedPtes, NoDupPmdIds, findPmd_mem, findPmd_none, findPmd_isNone, findPmd_uniq, updPmd_mem, updPmd_same, updPmd_other, updPmd_memk, sumActiveBasePtes_updPmd, sumActiveBasePtes_findPmd_le, updPmd_length, NoDupPmdIds_updPmd, sumActiveBasePtes_append, NoDupPmdIds_append, NoDupPmdIds_cat_pmdId, findPmd_gs, findPmd_gn, countPmd_app_add, sumActiveBasePtes_app_add, sumCollapsedPtes_app_add, countPmd_updPmd, sumCollapsedPtes_updPmd, countPmd_findPmd_ge, sumCollapsedPtes_findPmd_ge, NoDupPmdIds_ap_id, NoDupPmdIds_updPmd_id, countPmd_findPmd_fle, sumActiveBasePtes_findPmd_fle, sumCollapsedPtes_findPmd_fle, updPmd_yw, updPmd_findPmd_fs, updPmd_findPmd_fo, updPmd_NoDupPmdIds_yk, findPmd_pk, NoDupPmdIds_tail_sq, NoDupPmdIds_dropLast_sq]))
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
