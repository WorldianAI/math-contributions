/-
  AutoPrize (autoprize.org), problem linux-mm-mlock-locked-vm-rlimit-folio-non-evict
  Accepted 2026-12-31, proof id 61207, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findMm_mem (k : Nat) (l : List MmProc) (e : MmProc) (h : findMm k l = some e) : e ∈ l ∧ e.mmId = k := by
  induction l <;> first | grind [findMm] | grind (splits := 20) [findMm, Option.isSome]
theorem findMm_none (k : Nat) (l : List MmProc) (h : findMm k l = none) : ∀ e ∈ l, e.mmId ≠ k := by
  induction l <;> first | grind [findMm] | grind (splits := 20) [findMm, Option.isSome]
theorem findMm_isNone (k : Nat) (l : List MmProc) (h : (findMm k l).isSome = false) : findMm k l = none := by
  induction l <;> first | grind [findMm, Option.isSome] | grind (splits := 20) [findMm, Option.isSome, Option.isSome]
theorem sumLockedVm_findMm_le (k : Nat) (l : List MmProc) (e : MmProc) (h : findMm k l = some e) : (e.lockedVm) ≤ sumLockedVm l := by
  induction l <;> first | grind [findMm, sumLockedVm] | grind (splits := 20) [findMm, sumLockedVm, Option.isSome]
theorem findFolio_mem (k : Nat) (l : List MlockFolio) (e : MlockFolio) (h : findFolio k l = some e) : e ∈ l ∧ e.fid = k := by
  induction l <;> first | grind [findFolio] | grind (splits := 20) [findFolio, Option.isSome]
theorem findFolio_none (k : Nat) (l : List MlockFolio) (h : findFolio k l = none) : ∀ e ∈ l, e.fid ≠ k := by
  induction l <;> first | grind [findFolio] | grind (splits := 20) [findFolio, Option.isSome]
theorem findFolio_isNone (k : Nat) (l : List MlockFolio) (h : (findFolio k l).isSome = false) : findFolio k l = none := by
  induction l <;> first | grind [findFolio, Option.isSome] | grind (splits := 20) [findFolio, Option.isSome, Option.isSome]
theorem sumMlockCount_findFolio_le (k : Nat) (l : List MlockFolio) (e : MlockFolio) (h : findFolio k l = some e) : (e.mlockCount) ≤ sumMlockCount l := by
  induction l <;> first | grind [findFolio, sumMlockCount] | grind (splits := 20) [findFolio, sumMlockCount, Option.isSome]
theorem sumLockedVm_append (l m : List MmProc) : sumLockedVm (l ++ m) = sumLockedVm l + sumLockedVm m := by
  induction l <;> first | grind [sumLockedVm] | grind (splits := 20) [sumLockedVm, Option.isSome]
theorem sumMlockCount_append (l m : List MlockFolio) : sumMlockCount (l ++ m) = sumMlockCount l + sumMlockCount m := by
  induction l <;> first | grind [sumMlockCount] | grind (splits := 20) [sumMlockCount, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem updateMm_len_le (mid : Nat) (fn : MmProc → MmProc) (l : List MmProc) : (updateMm mid fn l).length ≤ l.length := by
  induction l <;> first | grind [updateMm] | grind (splits := 20) [updateMm, Option.isSome]
theorem updateMm_len_eq (mid : Nat) (fn : MmProc → MmProc) (l : List MmProc) : (updateMm mid fn l).length = l.length := by
  induction l <;> first | grind [updateMm] | grind (splits := 20) [updateMm, Option.isSome]
theorem updateFolio_len_le (fid : Nat) (fn : MlockFolio → MlockFolio) (l : List MlockFolio) : (updateFolio fid fn l).length ≤ l.length := by
  induction l <;> first | grind [updateFolio] | grind (splits := 20) [updateFolio, Option.isSome]
theorem updateFolio_len_eq (fid : Nat) (fn : MlockFolio → MlockFolio) (l : List MlockFolio) : (updateFolio fid fn l).length = l.length := by
  induction l <;> first | grind [updateFolio] | grind (splits := 20) [updateFolio, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findMm_gs (mid : Nat) (l : List MmProc) (x : MmProc) (h : findMm mid l = some x) : x ∈ l ∧ (x.mmId == mid) := by
  induction l <;> first | grind [findMm] | grind (splits := 20) [findMm, Option.isSome]
theorem findMm_gn (mid : Nat) (l : List MmProc) (h : findMm mid l = none) : ∀ x ∈ l, ¬(x.mmId == mid) := by
  induction l <;> first | grind [findMm] | grind (splits := 20) [findMm, Option.isSome]
theorem findFolio_gs (fid : Nat) (l : List MlockFolio) (x : MlockFolio) (h : findFolio fid l = some x) : x ∈ l ∧ (x.fid == fid) := by
  induction l <;> first | grind [findFolio] | grind (splits := 20) [findFolio, Option.isSome]
theorem findFolio_gn (fid : Nat) (l : List MlockFolio) (h : findFolio fid l = none) : ∀ x ∈ l, ¬(x.fid == fid) := by
  induction l <;> first | grind [findFolio] | grind (splits := 20) [findFolio, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem countMmHolders_app_add (fid : Nat) (l m : List MmProc) : countMmHolders fid (l ++ m) = countMmHolders fid l + countMmHolders fid m := by
  induction l <;> first | grind [countMmHolders] | grind (splits := 20) [countMmHolders, Option.isSome]
theorem sumLockedVm_app_add  (l m : List MmProc) : sumLockedVm  (l ++ m) = sumLockedVm  l + sumLockedVm  m := by
  induction l <;> first | grind [sumLockedVm] | grind (splits := 20) [sumLockedVm, Option.isSome]
theorem sumMlockCount_app_add  (l m : List MlockFolio) : sumMlockCount  (l ++ m) = sumMlockCount  l + sumMlockCount  m := by
  induction l <;> first | grind [sumMlockCount] | grind (splits := 20) [sumMlockCount, Option.isSome]
theorem countMmHolders_findMm_ge (fid : Nat) (k : Nat) (l : List MmProc) (e : MmProc) (h : findMm k l = some e) : ((if fid ∈ e.lockedFolios then 1 else 0)) ≤ countMmHolders fid l := by
  induction l <;> first | grind [findMm, countMmHolders] | grind (splits := 20) [findMm, countMmHolders, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_mmId_ap_id (a : MmProc) (l : List MmProc) (h : NoDupNat (l.map (·.mmId))) (h2 : ∀ x ∈ l, x.mmId ≠ a.mmId) : NoDupNat ((l ++ [a]).map (·.mmId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateMm_mmId_s_hh (mid : Nat) (fn : MmProc → MmProc) (l : List MmProc) (hf_fn : ∀ x, (fn x).mmId = x.mmId) : ((updateMm mid fn l).map (·.mmId)).Sublist (l.map (·.mmId)) := by
  induction l with
  | nil => simp [updateMm]
  | cons a0 t ih =>
    simp only [updateMm, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_mmId_updateMm_id (mid : Nat) (fn : MmProc → MmProc) (l : List MmProc) (hf_fn : ∀ x, (fn x).mmId = x.mmId) (h : NoDupNat (l.map (·.mmId))) : NoDupNat ((updateMm mid fn l).map (·.mmId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateMm_mmId_s_hh mid fn l hf_fn)
theorem NoDupNat_fid_ap_id (a : MlockFolio) (l : List MlockFolio) (h : NoDupNat (l.map (·.fid))) (h2 : ∀ x ∈ l, x.fid ≠ a.fid) : NoDupNat ((l ++ [a]).map (·.fid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateFolio_fid_s_hh (fid : Nat) (fn : MlockFolio → MlockFolio) (l : List MlockFolio) (hf_fn : ∀ x, (fn x).fid = x.fid) : ((updateFolio fid fn l).map (·.fid)).Sublist (l.map (·.fid)) := by
  induction l with
  | nil => simp [updateFolio]
  | cons a0 t ih =>
    simp only [updateFolio, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_fid_updateFolio_id (fid : Nat) (fn : MlockFolio → MlockFolio) (l : List MlockFolio) (hf_fn : ∀ x, (fn x).fid = x.fid) (h : NoDupNat (l.map (·.fid))) : NoDupNat ((updateFolio fid fn l).map (·.fid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateFolio_fid_s_hh fid fn l hf_fn)
theorem countMmHolders_findMm_fle (fid : Nat) (k0 : Nat) (l0 : List MmProc) (e0 : MmProc) (h : findMm k0 l0 = some e0) : (if fid ∈ e0.lockedFolios then 1 else 0) ≤ countMmHolders fid l0 := by
  induction l0 with
  | nil => simp [findMm] at h
  | cons a0 t0 ih =>
    simp only [findMm] at h; split at h
    · cases h; simp only [countMmHolders]; omega
    · have := ih h; simp only [countMmHolders]; omega
theorem sumLockedVm_findMm_fle  (k0 : Nat) (l0 : List MmProc) (e0 : MmProc) (h : findMm k0 l0 = some e0) : e0.lockedVm ≤ sumLockedVm l0 := by
  induction l0 with
  | nil => simp [findMm] at h
  | cons a0 t0 ih =>
    simp only [findMm] at h; split at h
    · cases h; simp only [sumLockedVm]; omega
    · have := ih h; simp only [sumLockedVm]; omega
theorem sumMlockCount_findFolio_fle  (k0 : Nat) (l0 : List MlockFolio) (e0 : MlockFolio) (h : findFolio k0 l0 = some e0) : e0.mlockCount ≤ sumMlockCount l0 := by
  induction l0 with
  | nil => simp [findFolio] at h
  | cons a0 t0 ih =>
    simp only [findFolio] at h; split at h
    · cases h; simp only [sumMlockCount]; omega
    · have := ih h; simp only [sumMlockCount]; omega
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
theorem NoDupNat_MmProc_mmId_uq_hh (l : List MmProc) (hn : NoDupNat (l.map (·.mmId))) (x y : MmProc) (hx : x ∈ l) (hy : y ∈ l) (e : x.mmId = y.mmId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_MmProc_mmId_ax_hh (l : List MmProc) (a : MmProc) (hn : NoDupNat (l.map (·.mmId))) (h : ∀ y ∈ l, y.mmId ≠ a.mmId) : NoDupNat ((l ++ [a]).map (·.mmId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_MlockFolio_fid_uq_hh (l : List MlockFolio) (hn : NoDupNat (l.map (·.fid))) (x y : MlockFolio) (hx : x ∈ l) (hy : y ∈ l) (e : x.fid = y.fid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_MlockFolio_fid_ax_hh (l : List MlockFolio) (a : MlockFolio) (hn : NoDupNat (l.map (·.fid))) (h : ∀ y ∈ l, y.fid ≠ a.fid) : NoDupNat ((l ++ [a]).map (·.fid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updateMm_yw (mid0 : Nat) (fn0 : MmProc → MmProc) (l : List MmProc) (x : MmProc) (h : x ∈ updateMm mid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.mmId = mid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateMm] at h
  | cons a0 t ih => simp only [updateMm] at h; grind
theorem updateMm_yz_hh (mid0 : Nat) (fn0 : MmProc → MmProc) (l : List MmProc) (h : ∀ y ∈ l, y.mmId ≠ mid0) : updateMm mid0 fn0 l = l := by
  induction l with
  | nil => simp [updateMm]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateMm, *]
theorem updateMm_mmId_yk_hh (mid0 : Nat) (fn0 : MmProc → MmProc) (l : List MmProc) (hf : ∀ y, (fn0 y).mmId = y.mmId) (hn : (l.map (·.mmId)).Nodup) (x : MmProc) (h : x ∈ updateMm mid0 fn0 l) : (x ∈ l ∧ x.mmId ≠ mid0) ∨ ∃ y ∈ l, y.mmId = mid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateMm] at h
  | cons a0 t ih => have hz := updateMm_yz_hh mid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateMm] at h; grind
theorem countMmHolders_updateMm_ym_hh (fid0 : Nat) (mid0 : Nat) (fn0 : MmProc → MmProc) (l : List MmProc) (e : MmProc) (hn : (l.map (·.mmId)).Nodup) (hm : e ∈ l) (hk : e.mmId = mid0) : countMmHolders fid0 (updateMm mid0 fn0 l) + countMmHolders fid0 [e] = countMmHolders fid0 l + countMmHolders fid0 [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateMm_yz_hh mid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateMm, countMmHolders, w, hk]; try omega
    · have := i g; have c : ¬ (a0.mmId = mid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateMm, countMmHolders, c] at *; omega
theorem countMmHolders_updateMm_NoDupNat_yp_hh (fid0 : Nat) (mid0 : Nat) (fn0 : MmProc → MmProc) (l : List MmProc) (e : MmProc) (hn : NoDupNat (l.map (·.mmId))) (hm : e ∈ l) (hk : e.mmId = mid0) : countMmHolders fid0 (updateMm mid0 fn0 l) + countMmHolders fid0 [e] = countMmHolders fid0 l + countMmHolders fid0 [fn0 e] := by
  rw [NoDupNat_n_hh] at hn; exact countMmHolders_updateMm_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countMmHolders_updateMm_NoDupNat_yp_hh => countMmHolders fid0 (updateMm mid0 fn0 l), e ∈ l
theorem sumLockedVm_updateMm_ym_hh  (mid0 : Nat) (fn0 : MmProc → MmProc) (l : List MmProc) (e : MmProc) (hn : (l.map (·.mmId)).Nodup) (hm : e ∈ l) (hk : e.mmId = mid0) : sumLockedVm  (updateMm mid0 fn0 l) + sumLockedVm  [e] = sumLockedVm  l + sumLockedVm  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateMm_yz_hh mid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateMm, sumLockedVm, w, hk]; try omega
    · have := i g; have c : ¬ (a0.mmId = mid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateMm, sumLockedVm, c] at *; omega
theorem sumLockedVm_updateMm_NoDupNat_yp_hh  (mid0 : Nat) (fn0 : MmProc → MmProc) (l : List MmProc) (e : MmProc) (hn : NoDupNat (l.map (·.mmId))) (hm : e ∈ l) (hk : e.mmId = mid0) : sumLockedVm  (updateMm mid0 fn0 l) + sumLockedVm  [e] = sumLockedVm  l + sumLockedVm  [fn0 e] := by
  rw [NoDupNat_n_hh] at hn; exact sumLockedVm_updateMm_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumLockedVm_updateMm_NoDupNat_yp_hh => sumLockedVm  (updateMm mid0 fn0 l), e ∈ l
theorem updateMm_findMm_fs (mid0 : Nat) (fn0 : MmProc → MmProc) (l : List MmProc) (hf : ∀ y, (fn0 y).mmId = y.mmId) : findMm mid0 (updateMm mid0 fn0 l) = (findMm mid0 l).map fn0 := by
  induction l with
  | nil => simp [updateMm, findMm]
  | cons a0 t ih => by_cases c : a0.mmId = mid0 <;> simp [updateMm, findMm, c, hf, ih]
theorem updateMm_findMm_fo (mid0 : Nat) (fn0 : MmProc → MmProc) (l : List MmProc) (j : Nat) (hf : ∀ y, (fn0 y).mmId = y.mmId) (hj : j ≠ mid0) : findMm j (updateMm mid0 fn0 l) = findMm j l := by
  induction l with
  | nil => simp [updateMm, findMm]
  | cons a0 t ih => by_cases c : a0.mmId = mid0 <;> by_cases c2 : a0.mmId = j <;> first | (simp [updateMm, findMm, c, c2, hf, ih]; done) | (simp [updateMm, findMm, c, c2, hf, ih] <;> simp_all; done) | grind [updateMm, findMm]
theorem updateMm_NoDupNat_yi_hh (mid0 : Nat) (fn0 : MmProc → MmProc) (l : List MmProc) (y : MmProc) (hn : NoDupNat (l.map (·.mmId))) (h : y ∈ l) : (y ∈ updateMm mid0 fn0 l ∧ y.mmId ≠ mid0) ∨ (fn0 y ∈ updateMm mid0 fn0 l ∧ y.mmId = mid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateMm_yz_hh mid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.mmId = mid0
      · exact Or.inr ⟨by simp [updateMm, c], c⟩
      · exact Or.inl ⟨by simp [updateMm, c], c⟩
    · by_cases c : a0.mmId = mid0
      · have e : y.mmId ≠ mid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateMm, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateMm, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateMm, c, q.1], q.2⟩
grind_pattern updateMm_NoDupNat_yi_hh => updateMm mid0 fn0 l, y ∈ l
theorem updateMm_NoDupNat_ye_hh (mid0 : Nat) (fn0 : MmProc → MmProc) (l : List MmProc) (e x : MmProc) (hf : ∀ y, (fn0 y).mmId = y.mmId) (hn : NoDupNat (l.map (·.mmId))) (hm : e ∈ l) (hk : e.mmId = mid0) (h : x ∈ updateMm mid0 fn0 l) : (x ∈ l ∧ x.mmId ≠ mid0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateMm_mmId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_MmProc_mmId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateMm_NoDupNat_ye_hh => x ∈ updateMm mid0 fn0 l, e ∈ l
theorem updateMm_NoDupNat_yk (mid0 : Nat) (fn0 : MmProc → MmProc) (l : List MmProc) (hf : ∀ y, (fn0 y).mmId = y.mmId) (hn : NoDupNat (l.map (·.mmId))) (x : MmProc) (h : x ∈ updateMm mid0 fn0 l) : (x ∈ l ∧ x.mmId ≠ mid0) ∨ ∃ y ∈ l, y.mmId = mid0 ∧ x = fn0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateMm_mmId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem updateFolio_yw (fid0 : Nat) (fn0 : MlockFolio → MlockFolio) (l : List MlockFolio) (x : MlockFolio) (h : x ∈ updateFolio fid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.fid = fid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateFolio] at h
  | cons a0 t ih => simp only [updateFolio] at h; grind
theorem updateFolio_yz_hh (fid0 : Nat) (fn0 : MlockFolio → MlockFolio) (l : List MlockFolio) (h : ∀ y ∈ l, y.fid ≠ fid0) : updateFolio fid0 fn0 l = l := by
  induction l with
  | nil => simp [updateFolio]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateFolio, *]
theorem updateFolio_fid_yk_hh (fid0 : Nat) (fn0 : MlockFolio → MlockFolio) (l : List MlockFolio) (hf : ∀ y, (fn0 y).fid = y.fid) (hn : (l.map (·.fid)).Nodup) (x : MlockFolio) (h : x ∈ updateFolio fid0 fn0 l) : (x ∈ l ∧ x.fid ≠ fid0) ∨ ∃ y ∈ l, y.fid = fid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateFolio] at h
  | cons a0 t ih => have hz := updateFolio_yz_hh fid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateFolio] at h; grind
theorem sumMlockCount_updateFolio_ym_hh  (fid0 : Nat) (fn0 : MlockFolio → MlockFolio) (l : List MlockFolio) (e : MlockFolio) (hn : (l.map (·.fid)).Nodup) (hm : e ∈ l) (hk : e.fid = fid0) : sumMlockCount  (updateFolio fid0 fn0 l) + sumMlockCount  [e] = sumMlockCount  l + sumMlockCount  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateFolio_yz_hh fid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateFolio, sumMlockCount, w, hk]; try omega
    · have := i g; have c : ¬ (a0.fid = fid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateFolio, sumMlockCount, c] at *; omega
theorem sumMlockCount_updateFolio_NoDupNat_yp_hh  (fid0 : Nat) (fn0 : MlockFolio → MlockFolio) (l : List MlockFolio) (e : MlockFolio) (hn : NoDupNat (l.map (·.fid))) (hm : e ∈ l) (hk : e.fid = fid0) : sumMlockCount  (updateFolio fid0 fn0 l) + sumMlockCount  [e] = sumMlockCount  l + sumMlockCount  [fn0 e] := by
  rw [NoDupNat_n_hh] at hn; exact sumMlockCount_updateFolio_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumMlockCount_updateFolio_NoDupNat_yp_hh => sumMlockCount  (updateFolio fid0 fn0 l), e ∈ l
theorem updateFolio_findFolio_fs (fid0 : Nat) (fn0 : MlockFolio → MlockFolio) (l : List MlockFolio) (hf : ∀ y, (fn0 y).fid = y.fid) : findFolio fid0 (updateFolio fid0 fn0 l) = (findFolio fid0 l).map fn0 := by
  induction l with
  | nil => simp [updateFolio, findFolio]
  | cons a0 t ih => by_cases c : a0.fid = fid0 <;> simp [updateFolio, findFolio, c, hf, ih]
theorem updateFolio_findFolio_fo (fid0 : Nat) (fn0 : MlockFolio → MlockFolio) (l : List MlockFolio) (j : Nat) (hf : ∀ y, (fn0 y).fid = y.fid) (hj : j ≠ fid0) : findFolio j (updateFolio fid0 fn0 l) = findFolio j l := by
  induction l with
  | nil => simp [updateFolio, findFolio]
  | cons a0 t ih => by_cases c : a0.fid = fid0 <;> by_cases c2 : a0.fid = j <;> first | (simp [updateFolio, findFolio, c, c2, hf, ih]; done) | (simp [updateFolio, findFolio, c, c2, hf, ih] <;> simp_all; done) | grind [updateFolio, findFolio]
theorem updateFolio_NoDupNat_yi_hh (fid0 : Nat) (fn0 : MlockFolio → MlockFolio) (l : List MlockFolio) (y : MlockFolio) (hn : NoDupNat (l.map (·.fid))) (h : y ∈ l) : (y ∈ updateFolio fid0 fn0 l ∧ y.fid ≠ fid0) ∨ (fn0 y ∈ updateFolio fid0 fn0 l ∧ y.fid = fid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateFolio_yz_hh fid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.fid = fid0
      · exact Or.inr ⟨by simp [updateFolio, c], c⟩
      · exact Or.inl ⟨by simp [updateFolio, c], c⟩
    · by_cases c : a0.fid = fid0
      · have e : y.fid ≠ fid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateFolio, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateFolio, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateFolio, c, q.1], q.2⟩
grind_pattern updateFolio_NoDupNat_yi_hh => updateFolio fid0 fn0 l, y ∈ l
theorem updateFolio_NoDupNat_ye_hh (fid0 : Nat) (fn0 : MlockFolio → MlockFolio) (l : List MlockFolio) (e x : MlockFolio) (hf : ∀ y, (fn0 y).fid = y.fid) (hn : NoDupNat (l.map (·.fid))) (hm : e ∈ l) (hk : e.fid = fid0) (h : x ∈ updateFolio fid0 fn0 l) : (x ∈ l ∧ x.fid ≠ fid0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateFolio_fid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_MlockFolio_fid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateFolio_NoDupNat_ye_hh => x ∈ updateFolio fid0 fn0 l, e ∈ l
theorem updateFolio_NoDupNat_yk (fid0 : Nat) (fn0 : MlockFolio → MlockFolio) (l : List MlockFolio) (hf : ∀ y, (fn0 y).fid = y.fid) (hn : NoDupNat (l.map (·.fid))) (x : MlockFolio) (h : x ∈ updateFolio fid0 fn0 l) : (x ∈ l ∧ x.fid ≠ fid0) ∨ ∃ y ∈ l, y.fid = fid0 ∧ x = fn0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateFolio_fid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findMm_pk_hh (mid0 : Nat) (l : List MmProc) (e : MmProc) (h : findMm mid0 l = some e) : e ∈ l ∧ (e.mmId == mid0) := by
  induction l generalizing e with
  | nil => simp [findMm] at h
  | cons a0 t ih => first | grind [findMm] | (simp only [findMm] at h; (repeat' split at h) <;> grind)
grind_pattern findMm_pk_hh => findMm mid0 l, some e
theorem findMm_pk (mid0 : Nat) (l : List MmProc) (e : MmProc) (h : findMm mid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findMm] at h
  | cons a0 t ih => first | grind [findMm] | (simp only [findMm] at h; (repeat' split at h) <;> grind)
theorem findFolio_pk_hh (fid0 : Nat) (l : List MlockFolio) (e : MlockFolio) (h : findFolio fid0 l = some e) : e ∈ l ∧ (e.fid == fid0) := by
  induction l generalizing e with
  | nil => simp [findFolio] at h
  | cons a0 t ih => first | grind [findFolio] | (simp only [findFolio] at h; (repeat' split at h) <;> grind)
grind_pattern findFolio_pk_hh => findFolio fid0 l, some e
theorem findFolio_pk (fid0 : Nat) (l : List MlockFolio) (e : MlockFolio) (h : findFolio fid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findFolio] at h
  | cons a0 t ih => first | grind [findFolio] | (simp only [findFolio] at h; (repeat' split at h) <;> grind)
theorem countMmHolders_ml_hh (fid0 : Nat) (l : List MmProc) (e : MmProc) (h : e ∈ l) : countMmHolders fid0 [e] ≤ countMmHolders fid0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countMmHolders]; omega
                    · have := ih g; simp only [countMmHolders] at *; omega
grind_pattern countMmHolders_ml_hh => countMmHolders fid0 l, e ∈ l
theorem sumLockedVm_ml_hh  (l : List MmProc) (e : MmProc) (h : e ∈ l) : sumLockedVm  [e] ≤ sumLockedVm  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumLockedVm]; omega
                    · have := ih g; simp only [sumLockedVm] at *; omega
grind_pattern sumLockedVm_ml_hh => sumLockedVm  l, e ∈ l
theorem sumMlockCount_ml_hh  (l : List MlockFolio) (e : MlockFolio) (h : e ∈ l) : sumMlockCount  [e] ≤ sumMlockCount  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumMlockCount]; omega
                    · have := ih g; simp only [sumMlockCount] at *; omega
grind_pattern sumMlockCount_ml_hh => sumMlockCount  l, e ∈ l
theorem updateMm_mp_hh (mid0 : Nat) (fn0 : MmProc → MmProc) (l : List MmProc) : updateMm mid0 fn0 l = l.map (fun y => (if y.mmId == mid0 then fn0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updateMm, List.map_cons, ih]
theorem updateMm_mp_e_hh (mid0 : Nat) (fn0 : MmProc → MmProc) (l : List MmProc) (x : MmProc) (h : x ∈ updateMm mid0 fn0 l) : ∃ y ∈ l, x = (if y.mmId == mid0 then fn0 y else y) := by
  rw [updateMm_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern updateMm_mp_e_hh => x ∈ updateMm mid0 fn0 l
theorem updateFolio_mp_hh (fid0 : Nat) (fn0 : MlockFolio → MlockFolio) (l : List MlockFolio) : updateFolio fid0 fn0 l = l.map (fun y => (if y.fid == fid0 then fn0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updateFolio, List.map_cons, ih]
theorem updateFolio_mp_e_hh (fid0 : Nat) (fn0 : MlockFolio → MlockFolio) (l : List MlockFolio) (x : MlockFolio) (h : x ∈ updateFolio fid0 fn0 l) : ∃ y ∈ l, x = (if y.fid == fid0 then fn0 y else y) := by
  rw [updateFolio_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern updateFolio_mp_e_hh => x ∈ updateFolio fid0 fn0 l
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
def cn (g : MmProc → Nat) : List MmProc → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : MmProc → Nat) (l : List MmProc) (x : MmProc) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem uo (i : Nat) (f : MmProc → MmProc) (l : List MmProc) (h : i ∉ l.map (·.mmId)) : updateMm i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [updateMm]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem ku (i : Nat) (f : MmProc → MmProc) (l : List MmProc) (p : MmProc) (h : findMm i l = some p) (n : NoDupNat (l.map (·.mmId))) (hk : (f p).mmId = p.mmId) : (p ∈ l ∧ p.mmId = i) ∧ (updateMm i f l).map (·.mmId) = l.map (·.mmId) ∧ (∀ x ∈ updateMm i f l, x = f p ∨ (x ∈ l ∧ x.mmId ≠ i)) ∧ (∀ g : MmProc → Nat, cn g (updateMm i f l) + g p = cn g l + g (f p)) ∧ findMm i (updateMm i f l) = some (f p) ∧ f p ∈ updateMm i f l ∧ ∀ y ∈ l, y.mmId ≠ i → y ∈ updateMm i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findMm] at h; simp only [updateMm]; split at h
    · rename_i z; cases h; have z' : p.mmId = i := by simpa using z
      rw [if_pos z, uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [findMm]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.mmId ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [findMm]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
def dn (g : MlockFolio → Nat) : List MlockFolio → Nat | [] => 0 | b :: r => g b + dn g r
theorem da (g : MlockFolio → Nat) (l : List MlockFolio) (x : MlockFolio) : dn g (l ++ [x]) = dn g l + g x := by
  induction l with
  | nil => simp [dn]
  | cons a t ih => simp only [List.cons_append, dn, ih]; omega
theorem uu (i : Nat) (f : MlockFolio → MlockFolio) (l : List MlockFolio) (h : i ∉ l.map (·.fid)) : updateFolio i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [updateFolio]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem kv (i : Nat) (f : MlockFolio → MlockFolio) (l : List MlockFolio) (p : MlockFolio) (h : findFolio i l = some p) (n : NoDupNat (l.map (·.fid))) (hk : (f p).fid = p.fid) : (p ∈ l ∧ p.fid = i) ∧ (updateFolio i f l).map (·.fid) = l.map (·.fid) ∧ (∀ x ∈ updateFolio i f l, x = f p ∨ (x ∈ l ∧ x.fid ≠ i)) ∧ (∀ g : MlockFolio → Nat, dn g (updateFolio i f l) + g p = dn g l + g (f p)) ∧ findFolio i (updateFolio i f l) = some (f p) ∧ f p ∈ updateFolio i f l ∧ ∀ y ∈ l, y.fid ≠ i → y ∈ updateFolio i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findFolio] at h; simp only [updateFolio]; split at h
    · rename_i z; cases h; have z' : p.fid = i := by simpa using z
      rw [if_pos z, uu i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [dn]; omega, by simp only [findFolio]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.fid ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [dn]; omega, by simp only [findFolio]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem s1 (l : List MmProc) : sumLockedVm l = cn (fun x => x.lockedVm) l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [sumLockedVm, cn, ih]
theorem s2 (l : List MlockFolio) : sumMlockCount l = dn (fun x => x.mlockCount) l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [sumMlockCount, dn, ih]
theorem cl (g : MmProc → Nat) (l : List MmProc) (p : MmProc) (m : p ∈ l) : g p ≤ cn g l := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [cn]; rcases List.mem_cons.1 m with m | m
                   · rw [m]; omega
                   · have := ih m; omega
def I (i : Nat) (m : MmProc) : Nat := if i ∈ m.lockedFolios then 1 else 0
theorem s3 (i : Nat) (l : List MmProc) : countMmHolders i l = cn (I i) l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [countMmHolders, cn, ih, I]
theorem I1 (i : Nat) (m : MmProc) (h : i ∈ m.lockedFolios) : I i m = 1 := if_pos h
theorem I0 (i : Nat) (m : MmProc) (h : i ∉ m.lockedFolios) : I i m = 0 := if_neg h
theorem both (s : MlockState) (h : ValidMlock s) (a : Nat) (m : MmProc) (e1 : findMm a s.mms = some m) (i : Nat) (fo : MlockFolio) (e2 : findFolio i s.folios = some fo) (F : MmProc → MmProc) (G : MlockFolio → MlockFolio) (k1 : (F m).mmId = m.mmId) (k2 : (G fo).fid = fo.fid)
    (d1 : NoDupNat (F m).lockedFolios) (d2 : (F m).lockedVm = (F m).lockedFolios.length) (d3 : (F m).capIpcLock = false → (F m).lockedVm ≤ (F m).rlimitMemlock)
    (d4 : i ∈ (F m).lockedFolios → (G fo).evicted = false) (d5 : ∀ x, x ≠ i → (x ∈ (F m).lockedFolios ↔ x ∈ m.lockedFolios))
    (d6 : I i m ≤ fo.mlockCount → (G fo).mlockCount + I i m = fo.mlockCount + I i (F m)) (d7 : (G fo).unevictable = decide ((G fo).mlockCount > 0)) (d8 : (G fo).evicted = true → (G fo).mlockCount = 0 ∧ (G fo).unevictable = false)
    (d9 : (G fo).evicted = fo.evicted) (d10 : I i m ≤ fo.mlockCount → m.lockedVm = m.lockedFolios.length → (F m).lockedVm + fo.mlockCount = m.lockedVm + (G fo).mlockCount) (a1 a2 a3 a4 : Nat) : ValidMlock ⟨updateMm a F s.mms, updateFolio i G s.folios, a1, a2, a3, a4⟩ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h; obtain ⟨⟨b1, b0⟩, b2, b3, b4, b5, b6, b7⟩ := ku a F _ m e1 h1 k1; obtain ⟨⟨c1, c0⟩, c2, c3, c4, c5, c6, c7⟩ := kv i G _ fo e2 h2 k2
  have q1 := b4 (fun x => x.lockedVm); have q2 := c4 (fun x => x.mlockCount); have q3 := b4 (I i); rw [s1, s2] at h5; (try dsimp only at q1 q2)
  have w := h4 fo c1; have w1 := w.1; rw [c0, s3] at w1; have l := cl (I i) _ m b1
  have D6 := d6 (by omega); have D10 := d10 (by omega) (h3 m b1).2.1
  refine ⟨by (try dsimp only); rw [b2]; exact h1, by (try dsimp only); rw [c2]; exact h2, fun x k => ?_, fun x k => ?_, by (try dsimp only); rw [s1, s2]; omega⟩
  · have T : ∀ u, u ≠ i → (∃ f ∈ s.folios, f.fid = u ∧ f.evicted = false) → ∃ f ∈ updateFolio i G s.folios, f.fid = u ∧ f.evicted = false := fun u n ⟨f, f1, f2⟩ => ⟨f, c7 f f1 (by rw [f2.1]; exact n), f2⟩
    rcases b3 x k with q | ⟨q, -⟩
    · rw [q]; refine ⟨d1, d2, d3, fun u n => ?_⟩; by_cases z : u = i
      · rw [z] at n ⊢; exact ⟨_, c6, k2.trans c0, d4 n⟩
      · exact T u z ((h3 m b1).2.2.2 u ((d5 u z).1 n))
    · have v := h3 x q; refine ⟨v.1, v.2.1, v.2.2.1, fun u n => ?_⟩; by_cases z : u = i
      · obtain ⟨f, f1, f2, f3⟩ := v.2.2.2 u n
        have g : f = fo := by
          have L : ∀ l : List MlockFolio, NoDupNat (l.map (·.fid)) → ∀ a ∈ l, ∀ b ∈ l, a.fid = b.fid → a = b := fun l => by
            induction l with
            | nil => intro _ a m; cases m
            | cons c r ih =>
              intro n a ma b mb q; rcases List.mem_cons.1 ma with ma | ma <;> rcases List.mem_cons.1 mb with mb | mb
              · rw [ma, mb]
              · exact absurd (List.mem_map.2 ⟨b, mb, by rw [← q, ma]⟩) n.1
              · exact absurd (List.mem_map.2 ⟨a, ma, by rw [q, mb]⟩) n.1
              · exact ih n.2 a ma b mb q
          exact L _ h2 f f1 fo c1 (f2.trans (z.trans c0.symm))
        exact ⟨_, c6, k2.trans (c0.trans z.symm), by rw [d9, ← g]; exact f3⟩
      · exact T u z (v.2.2.2 u n)
  · dsimp only; rcases c3 x k with q | ⟨q, n⟩
    · rw [q]; exact ⟨by rw [k2, c0, s3]; omega, d7, d8⟩
    · have v := h4 x q; refine ⟨?_, v.2⟩; have t := b4 (I x.fid)
      have : I x.fid (F m) = I x.fid m := by simp only [I]; by_cases y : x.fid ∈ m.lockedFolios
                                             · rw [if_pos y, if_pos ((d5 _ n).2 y)]
                                             · rw [if_neg y, if_neg fun k => y ((d5 _ n).1 k)]
      rw [v.1, s3, s3]; omega
theorem step_ok (s : MlockState) (o : MlockOp) (h : ValidMlock s) : ValidMlock (stepMlock s o) := by
  have ⟨h1, h2, h3, h4, h5⟩ := h
  have M : ∀ a m, findMm a s.mms = some m → m ∈ s.mms ∧ m.mmId = a := fun a m e => (ku a id _ m e h1 rfl).1
  have N : ∀ a m, findFolio a s.folios = some m → m ∈ s.folios ∧ m.fid = a := fun a m e => (kv a id _ m e h2 rfl).1
  cases o with
  | mlockFolio a i =>
    simp only [stepMlock]; split
    · rename_i m f e1 e2; have v := h3 m (M _ _ e1).1; have u := h4 f (N _ _ e2).1; split
      · exact h
      · rename_i z; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, Bool.not_eq_true] at z; split
        · exact h
        · rename_i y; have J1 : I i { m with lockedVm := m.lockedVm + 1, lockedFolios := m.lockedFolios ++ [i] } = 1 := I1 _ _ (by simp)
          have J0 := I0 i m z.2
          refine both s h a m e1 i f e2 _ _ (by rfl) (by rfl) (na _ _ v.1 z.2) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) (fun q => ?_) (fun _ => z.1) (fun x n => by simp [n]) (fun _ => by rw [J1, J0]) (by simp) (fun q => ?_) (by rfl) (fun _ _ => by (try dsimp only); omega) _ _ _ _
          · dsimp only at q ⊢; simp only [q, Bool.not_false, Bool.true_and, decide_eq_true_eq] at y; omega
          · have q : f.evicted = true := q; rw [z.1] at q; cases q
    · exact h
  | munlockFolio a i =>
    simp only [stepMlock]; split
    · rename_i m f e1 e2; have v := h3 m (M _ _ e1).1; have u := h4 f (N _ _ e2).1; split
      · exact h
      · rename_i z; have z : i ∈ m.lockedFolios := by simpa using z
        have L : (m.lockedFolios.filter (· != i)).length + 1 = m.lockedFolios.length := by
          have K : ∀ l : List Nat, NoDupNat l → i ∈ l → (l.filter (· != i)).length + 1 = l.length := fun l => by
            induction l with
            | nil => intro _ m; cases m
            | cons c r ih =>
              intro n k; by_cases e : c = i
              · rw [List.filter_cons, if_neg (by simp [e]), List.filter_eq_self.2 (fun x k => by simp only [bne_iff_ne, ne_eq]; intro q; exact n.1 (by rw [e, ← q]; exact k))]; rfl
              · rw [List.filter_cons, if_pos (by simp [e])]; exact congrArg (· + 1) (ih n.2 ((List.mem_cons.1 k).resolve_left (Ne.symm e)))
          exact K _ v.1 z
        have J1 := I1 i m z
        have J0 : I i { m with lockedVm := m.lockedVm - 1, lockedFolios := m.lockedFolios.filter (· != i) } = 0 := I0 _ _ (by simp)
        obtain ⟨g, g1, g2, g3⟩ := v.2.2.2 i z
        refine both s h a m e1 i f e2 _ _ (by rfl) (by rfl) (ns _ _ v.1 List.filter_sublist) (by (try dsimp only); omega) (fun q => ?_) (fun q => ?_) (fun x n => by simp [n]) (fun _ => by rw [J1] at *; rw [J0]; (try dsimp only); omega) (by rfl) (fun q => ?_) (by rfl) (fun _ _ => by rw [J1] at *; (try dsimp only); omega) _ _ _ _
        · have := v.2.2.1 q; (try dsimp only); omega
        · exact absurd (List.mem_filter.1 q).2 (by simp)
        · have q := u.2.2 q; (try dsimp only); rw [q.1]; exact ⟨rfl, rfl⟩
    · exact h
  | tryEvictFolio i =>
    simp only [stepMlock]; split
    · exact h
    · rename_i f e2; have u := h4 f (N _ _ e2).1; split
      · exact h
      · split
        · exact h
        · rename_i z; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, Bool.not_eq_true] at z
          obtain ⟨⟨c1, c0⟩, c2, c3, c4, c5, c6, c7⟩ := kv i (fun x => { x with evicted := true }) _ f e2 h2 rfl
          have q2 := c4 (fun x => x.mlockCount); rw [s2] at h5; (try dsimp only at q2)
          refine ⟨h1, by (try dsimp only); rw [c2]; exact h2, fun x k => ?_, fun x k => ?_, by (try dsimp only); rw [s2]; omega⟩
          · have v := h3 x k; refine ⟨v.1, v.2.1, v.2.2.1, fun y n => ?_⟩; obtain ⟨g, g1, g2, g3⟩ := v.2.2.2 y n
            refine ⟨g, c7 g g1 fun q => ?_, g2, g3⟩
            have l := cl (I i) s.mms x k; rw [I1 i x (by rw [← q, g2]; exact n), ← s3] at l; have := u.1; rw [c0] at this; omega
          · rcases c3 x k with q | q
            · rw [q]; exact ⟨u.1, u.2.1, fun _ => ⟨by (try dsimp only); omega, z.1⟩⟩
            · exact h4 x q.1
  | raiseRlimit a n =>
    simp only [stepMlock]; split
    · exact h
    · rename_i m e1; have v := h3 m (M _ _ e1).1; split
      · exact h
      · rename_i z; obtain ⟨⟨b1, b0⟩, b2, b3, b4, b5, b6, b7⟩ := ku a (fun x => { x with rlimitMemlock := n }) _ m e1 h1 rfl
        have q1 := b4 (fun x => x.lockedVm); rw [s1] at h5; (try dsimp only at q1)
        refine ⟨by (try dsimp only); rw [b2]; exact h1, h2, fun x k => ?_, fun x k => ?_, by (try dsimp only); rw [s1]; omega⟩
        · rcases b3 x k with q | q
          · rw [q]; exact ⟨v.1, v.2.1, fun q => Nat.le_trans (v.2.2.1 q) (Nat.not_lt.1 z), v.2.2.2⟩
          · exact h3 x q.1
        · have t := b4 (I x.fid); have : I x.fid { m with rlimitMemlock := n } = I x.fid m := rfl
          have w := h4 x k; refine ⟨?_, w.2⟩; rw [w.1, s3, s3]; dsimp only at t ⊢; omega
theorem ini (l : List (Nat × Nat × Bool)) (r : List Nat) (h : NoDupNat (l.map (·.1))) (g : NoDupNat r) : ValidMlock (initMlock l r) := by
  have P : ∀ x ∈ (initMlock l r).mms, x.lockedVm = 0 ∧ x.lockedFolios = [] := fun x m => by
    obtain ⟨⟨a, b, c⟩, m, q⟩ := List.mem_map.1 m; rw [← q]; exact ⟨rfl, rfl⟩
  have Q : ∀ x ∈ (initMlock l r).folios, x.mlockCount = 0 ∧ x.unevictable = false ∧ x.evicted = false := fun x m => by
    obtain ⟨a, m, q⟩ := List.mem_map.1 m; rw [← q]; exact ⟨rfl, rfl, rfl⟩
  have Z : ∀ (f : MmProc → Nat) (l : List MmProc), (∀ x ∈ l, f x = 0) → cn f l = 0 := fun f l => by
    induction l with
    | nil => intro _; rfl
    | cons a t ih => intro k; simp only [cn, k a (by simp), ih fun x m => k x (List.mem_cons_of_mem _ m)]
  have Y : ∀ (f : MlockFolio → Nat) (l : List MlockFolio), (∀ x ∈ l, f x = 0) → dn f l = 0 := fun f l => by
    induction l with
    | nil => intro _; rfl
    | cons a t ih => intro k; simp only [dn, k a (by simp), ih fun x m => k x (List.mem_cons_of_mem _ m)]
  refine ⟨?_, ?_, fun x m => ?_, fun x m => ?_, ?_⟩
  · have : (initMlock l r).mms.map (·.mmId) = l.map (·.1) := by simp only [initMlock]; rw [List.map_map]; exact List.map_congr_left fun x _ => by obtain ⟨a, b, c⟩ := x; rfl
    rw [this]; exact h
  · have : (initMlock l r).folios.map (·.fid) = r := by simp only [initMlock]; rw [List.map_map]; exact List.map_id r
    rw [this]; exact g
  · have p := P x m; rw [p.1, p.2]; exact ⟨trivial, rfl, fun _ => Nat.zero_le _, fun y k => (by cases k)⟩
  · have q := Q x m; rw [q.1, q.2.1, q.2.2]; refine ⟨?_, rfl, fun k => (by cases k)⟩
    rw [s3]; exact (Z _ _ fun y k => I0 _ _ (by rw [(P y k).2]; simp)).symm
  · rw [s1, s2, Z _ _ fun x m => (P x m).1, Y _ _ fun x m => (Q x m).1]
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint cn
--nohint ca
--nohint uo
--nohint ku
--nohint dn
--nohint da
--nohint uu
--nohint kv
--nohint s1
--nohint s2
--nohint cl
--nohint I
--nohint s3
--nohint I1
--nohint I0
--nohint both
--nohint ini



theorem run_ok (ops : List MlockOp) : ∀ s, ValidMlock s → ValidMlock (runMlock s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i a b; exact run_ok _ _ (ini _ _ a b)
  · (simp_all [NoDupNat, findMm, updateMm, findFolio, updateFolio, countMmHolders, sumLockedVm, sumMlockCount, initMlock, stepMlock, runMlock, ValidMlock, mlockWitness, findMm_mem, findMm_none, findMm_isNone, sumLockedVm_findMm_le, findFolio_mem, findFolio_none, findFolio_isNone, sumMlockCount_findFolio_le, sumLockedVm_append, sumMlockCount_append, NoDupNat_append, updateMm_len_le, updateMm_len_eq, updateFolio_len_le, updateFolio_len_eq, NoDupNat_app, NoDupNat_cat, findMm_gs, findMm_gn, findFolio_gs, findFolio_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countMmHolders_app_add, sumLockedVm_app_add, sumMlockCount_app_add, countMmHolders_findMm_ge, NoDupNat_mmId_ap_id, NoDupNat_mmId_updateMm_id, NoDupNat_fid_ap_id, NoDupNat_fid_updateFolio_id, countMmHolders_findMm_fle, sumLockedVm_findMm_fle, sumMlockCount_findFolio_fle, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, updateMm_NoDupNat_yk, updateFolio_yw, updateFolio_findFolio_fs, updateFolio_findFolio_fo, updateFolio_NoDupNat_yk, findMm_pk, findFolio_pk]; done)
  · (simp_all [NoDupNat, findMm, updateMm, findFolio, updateFolio, countMmHolders, sumLockedVm, sumMlockCount, initMlock, stepMlock, runMlock, ValidMlock, mlockWitness, findMm_mem, findMm_none, findMm_isNone, sumLockedVm_findMm_le, findFolio_mem, findFolio_none, findFolio_isNone, sumMlockCount_findFolio_le, sumLockedVm_append, sumMlockCount_append, NoDupNat_append, updateMm_len_le, updateMm_len_eq, updateFolio_len_le, updateFolio_len_eq, NoDupNat_app, NoDupNat_cat, findMm_gs, findMm_gn, findFolio_gs, findFolio_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countMmHolders_app_add, sumLockedVm_app_add, sumMlockCount_app_add, countMmHolders_findMm_ge, NoDupNat_mmId_ap_id, NoDupNat_mmId_updateMm_id, NoDupNat_fid_ap_id, NoDupNat_fid_updateFolio_id, countMmHolders_findMm_fle, sumLockedVm_findMm_fle, sumMlockCount_findFolio_fle, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, updateMm_NoDupNat_yk, updateFolio_yw, updateFolio_findFolio_fs, updateFolio_findFolio_fo, updateFolio_NoDupNat_yk, findMm_pk, findFolio_pk]; done)
  · (simp_all [NoDupNat, findMm, updateMm, findFolio, updateFolio, countMmHolders, sumLockedVm, sumMlockCount, initMlock, stepMlock, runMlock, ValidMlock, mlockWitness, findMm_mem, findMm_none, findMm_isNone, sumLockedVm_findMm_le, findFolio_mem, findFolio_none, findFolio_isNone, sumMlockCount_findFolio_le, sumLockedVm_append, sumMlockCount_append, NoDupNat_append, updateMm_len_le, updateMm_len_eq, updateFolio_len_le, updateFolio_len_eq, NoDupNat_app, NoDupNat_cat, findMm_gs, findMm_gn, findFolio_gs, findFolio_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countMmHolders_app_add, sumLockedVm_app_add, sumMlockCount_app_add, countMmHolders_findMm_ge, NoDupNat_mmId_ap_id, NoDupNat_mmId_updateMm_id, NoDupNat_fid_ap_id, NoDupNat_fid_updateFolio_id, countMmHolders_findMm_fle, sumLockedVm_findMm_fle, sumMlockCount_findFolio_fle, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, updateMm_NoDupNat_yk, updateFolio_yw, updateFolio_findFolio_fs, updateFolio_findFolio_fo, updateFolio_NoDupNat_yk, findMm_pk, findFolio_pk]; done)
  · (simp_all [NoDupNat, findMm, updateMm, findFolio, updateFolio, countMmHolders, sumLockedVm, sumMlockCount, initMlock, stepMlock, runMlock, ValidMlock, mlockWitness, findMm_mem, findMm_none, findMm_isNone, sumLockedVm_findMm_le, findFolio_mem, findFolio_none, findFolio_isNone, sumMlockCount_findFolio_le, sumLockedVm_append, sumMlockCount_append, NoDupNat_append, updateMm_len_le, updateMm_len_eq, updateFolio_len_le, updateFolio_len_eq, NoDupNat_app, NoDupNat_cat, findMm_gs, findMm_gn, findFolio_gs, findFolio_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countMmHolders_app_add, sumLockedVm_app_add, sumMlockCount_app_add, countMmHolders_findMm_ge, NoDupNat_mmId_ap_id, NoDupNat_mmId_updateMm_id, NoDupNat_fid_ap_id, NoDupNat_fid_updateFolio_id, countMmHolders_findMm_fle, sumLockedVm_findMm_fle, sumMlockCount_findFolio_fle, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, updateMm_NoDupNat_yk, updateFolio_yw, updateFolio_findFolio_fs, updateFolio_findFolio_fo, updateFolio_NoDupNat_yk, findMm_pk, findFolio_pk]; done)
  · (simp_all [NoDupNat, findMm, updateMm, findFolio, updateFolio, countMmHolders, sumLockedVm, sumMlockCount, initMlock, stepMlock, runMlock, ValidMlock, mlockWitness, findMm_mem, findMm_none, findMm_isNone, sumLockedVm_findMm_le, findFolio_mem, findFolio_none, findFolio_isNone, sumMlockCount_findFolio_le, sumLockedVm_append, sumMlockCount_append, NoDupNat_append, updateMm_len_le, updateMm_len_eq, updateFolio_len_le, updateFolio_len_eq, NoDupNat_app, NoDupNat_cat, findMm_gs, findMm_gn, findFolio_gs, findFolio_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countMmHolders_app_add, sumLockedVm_app_add, sumMlockCount_app_add, countMmHolders_findMm_ge, NoDupNat_mmId_ap_id, NoDupNat_mmId_updateMm_id, NoDupNat_fid_ap_id, NoDupNat_fid_updateFolio_id, countMmHolders_findMm_fle, sumLockedVm_findMm_fle, sumMlockCount_findFolio_fle, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, updateMm_NoDupNat_yk, updateFolio_yw, updateFolio_findFolio_fs, updateFolio_findFolio_fo, updateFolio_NoDupNat_yk, findMm_pk, findFolio_pk]; done)
  · (simp_all [NoDupNat, findMm, updateMm, findFolio, updateFolio, countMmHolders, sumLockedVm, sumMlockCount, initMlock, stepMlock, runMlock, ValidMlock, mlockWitness, findMm_mem, findMm_none, findMm_isNone, sumLockedVm_findMm_le, findFolio_mem, findFolio_none, findFolio_isNone, sumMlockCount_findFolio_le, sumLockedVm_append, sumMlockCount_append, NoDupNat_append, updateMm_len_le, updateMm_len_eq, updateFolio_len_le, updateFolio_len_eq, NoDupNat_app, NoDupNat_cat, findMm_gs, findMm_gn, findFolio_gs, findFolio_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countMmHolders_app_add, sumLockedVm_app_add, sumMlockCount_app_add, countMmHolders_findMm_ge, NoDupNat_mmId_ap_id, NoDupNat_mmId_updateMm_id, NoDupNat_fid_ap_id, NoDupNat_fid_updateFolio_id, countMmHolders_findMm_fle, sumLockedVm_findMm_fle, sumMlockCount_findFolio_fle, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, updateMm_NoDupNat_yk, updateFolio_yw, updateFolio_findFolio_fs, updateFolio_findFolio_fo, updateFolio_NoDupNat_yk, findMm_pk, findFolio_pk]; done)
  · grind [ValidMlock, stepMlock, NoDupNat, findMm, updateMm, findFolio, updateFolio, countMmHolders, sumLockedVm, sumMlockCount, findMm_mem, findMm_none, findMm_isNone, sumLockedVm_findMm_le, findFolio_mem, findFolio_none, findFolio_isNone, sumMlockCount_findFolio_le, sumLockedVm_append, sumMlockCount_append, NoDupNat_append, updateMm_len_le, updateMm_len_eq, updateFolio_len_le, updateFolio_len_eq, NoDupNat_app, NoDupNat_cat, findMm_gs, findMm_gn, findFolio_gs, findFolio_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countMmHolders_app_add, sumLockedVm_app_add, sumMlockCount_app_add, countMmHolders_findMm_ge, NoDupNat_mmId_ap_id, NoDupNat_mmId_updateMm_id, NoDupNat_fid_ap_id, NoDupNat_fid_updateFolio_id, countMmHolders_findMm_fle, sumLockedVm_findMm_fle, sumMlockCount_findFolio_fle, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, updateMm_NoDupNat_yk, updateFolio_yw, updateFolio_findFolio_fs, updateFolio_findFolio_fo, updateFolio_NoDupNat_yk, findMm_pk, findFolio_pk]
  · ((try simp only [stepMlock]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidMlock, stepMlock, NoDupNat, findMm, updateMm, findFolio, updateFolio, countMmHolders, sumLockedVm, sumMlockCount, findMm_mem, findMm_none, findMm_isNone, sumLockedVm_findMm_le, findFolio_mem, findFolio_none, findFolio_isNone, sumMlockCount_findFolio_le, sumLockedVm_append, sumMlockCount_append, NoDupNat_append, updateMm_len_le, updateMm_len_eq, updateFolio_len_le, updateFolio_len_eq, NoDupNat_app, NoDupNat_cat, findMm_gs, findMm_gn, findFolio_gs, findFolio_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countMmHolders_app_add, sumLockedVm_app_add, sumMlockCount_app_add, countMmHolders_findMm_ge, NoDupNat_mmId_ap_id, NoDupNat_mmId_updateMm_id, NoDupNat_fid_ap_id, NoDupNat_fid_updateFolio_id, countMmHolders_findMm_fle, sumLockedVm_findMm_fle, sumMlockCount_findFolio_fle, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, updateMm_NoDupNat_yk, updateFolio_yw, updateFolio_findFolio_fs, updateFolio_findFolio_fo, updateFolio_NoDupNat_yk, findMm_pk, findFolio_pk])
  · grind [ValidMlock, stepMlock, NoDupNat, findMm, updateMm, findFolio, updateFolio, countMmHolders, sumLockedVm, sumMlockCount, findMm_mem, findMm_none, findMm_isNone, sumLockedVm_findMm_le, findFolio_mem, findFolio_none, findFolio_isNone, sumMlockCount_findFolio_le, sumLockedVm_append, sumMlockCount_append, NoDupNat_append, updateMm_len_le, updateMm_len_eq, updateFolio_len_le, updateFolio_len_eq, NoDupNat_app, NoDupNat_cat, findMm_gs, findMm_gn, findFolio_gs, findFolio_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countMmHolders_app_add, sumLockedVm_app_add, sumMlockCount_app_add, countMmHolders_findMm_ge, NoDupNat_mmId_ap_id, NoDupNat_mmId_updateMm_id, NoDupNat_fid_ap_id, NoDupNat_fid_updateFolio_id, countMmHolders_findMm_fle, sumLockedVm_findMm_fle, sumMlockCount_findFolio_fle, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, updateMm_NoDupNat_yk, updateFolio_yw, updateFolio_findFolio_fs, updateFolio_findFolio_fo, updateFolio_NoDupNat_yk, findMm_pk, findFolio_pk]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
