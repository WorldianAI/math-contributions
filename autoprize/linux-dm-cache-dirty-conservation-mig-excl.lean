/-
  AutoPrize (autoprize.org), problem linux-dm-cache-dirty-conservation-mig-excl
  Accepted 2026-12-31, proof id 61229, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getEntry_mem (k : Nat) (l : List CacheEntry) (e : CacheEntry) (h : getEntry k l = some e) : e ∈ l ∧ e.cblock = k := by
  induction l <;> first | grind [getEntry] | grind (splits := 20) [getEntry, Option.isSome]
theorem getEntry_none (k : Nat) (l : List CacheEntry) (h : getEntry k l = none) : ∀ e ∈ l, e.cblock ≠ k := by
  induction l <;> first | grind [getEntry] | grind (splits := 20) [getEntry, Option.isSome]
theorem getEntry_isNone (k : Nat) (l : List CacheEntry) (h : (getEntry k l).isSome = false) : getEntry k l = none := by
  induction l <;> first | grind [getEntry, Option.isSome] | grind (splits := 20) [getEntry, Option.isSome, Option.isSome]
theorem updateEntry_mem (k : Nat) (fn : CacheEntry → CacheEntry) (l : List CacheEntry) (x : CacheEntry) (h : x ∈ updateEntry k fn l) : x ∈ l ∨ ∃ e, getEntry k l = some e ∧ x = fn e := by
  induction l <;> first | grind [getEntry, updateEntry] | grind (splits := 20) [getEntry, updateEntry, Option.isSome]
theorem updateEntry_same (k : Nat) (fn : CacheEntry → CacheEntry) (l : List CacheEntry) (hf : ∀ e, (fn e).cblock = e.cblock) : getEntry k (updateEntry k fn l) = (getEntry k l).map fn := by
  induction l <;> first | grind [getEntry, updateEntry] | grind (splits := 20) [getEntry, updateEntry, Option.isSome]
theorem updateEntry_other (k j : Nat) (fn : CacheEntry → CacheEntry) (l : List CacheEntry) (hf : ∀ e, (fn e).cblock = e.cblock) (h : j ≠ k) : getEntry j (updateEntry k fn l) = getEntry j l := by
  induction l <;> first | grind [getEntry, updateEntry] | grind (splits := 20) [getEntry, updateEntry, Option.isSome]
theorem countAllocated_updateEntry (k : Nat) (fn : CacheEntry → CacheEntry) (l : List CacheEntry) (e : CacheEntry) (h : getEntry k l = some e) : countAllocated (updateEntry k fn l) + ((if e.oblock.isSome then 1 else 0)) = countAllocated l + ((if (fn e).oblock.isSome then 1 else 0)) := by
  induction l <;> first | grind [getEntry, updateEntry, countAllocated] | grind (splits := 20) [getEntry, updateEntry, countAllocated, Option.isSome]
theorem countDirty_updateEntry (k : Nat) (fn : CacheEntry → CacheEntry) (l : List CacheEntry) (e : CacheEntry) (h : getEntry k l = some e) : countDirty (updateEntry k fn l) + ((if e.dirty then 1 else 0)) = countDirty l + ((if (fn e).dirty then 1 else 0)) := by
  induction l <;> first | grind [getEntry, updateEntry, countDirty] | grind (splits := 20) [getEntry, updateEntry, countDirty, Option.isSome]
theorem countMigrating_updateEntry (k : Nat) (fn : CacheEntry → CacheEntry) (l : List CacheEntry) (e : CacheEntry) (h : getEntry k l = some e) : countMigrating (updateEntry k fn l) + ((if e.migState != .idle then 1 else 0)) = countMigrating l + ((if (fn e).migState != .idle then 1 else 0)) := by
  induction l <;> first | grind [getEntry, updateEntry, countMigrating] | grind (splits := 20) [getEntry, updateEntry, countMigrating, Option.isSome]
theorem countAllocated_getEntry_le (k : Nat) (l : List CacheEntry) (e : CacheEntry) (h : getEntry k l = some e) : ((if e.oblock.isSome then 1 else 0)) ≤ countAllocated l := by
  induction l <;> first | grind [getEntry, countAllocated] | grind (splits := 20) [getEntry, countAllocated, Option.isSome]
theorem countDirty_getEntry_le (k : Nat) (l : List CacheEntry) (e : CacheEntry) (h : getEntry k l = some e) : ((if e.dirty then 1 else 0)) ≤ countDirty l := by
  induction l <;> first | grind [getEntry, countDirty] | grind (splits := 20) [getEntry, countDirty, Option.isSome]
theorem countMigrating_getEntry_le (k : Nat) (l : List CacheEntry) (e : CacheEntry) (h : getEntry k l = some e) : ((if e.migState != .idle then 1 else 0)) ≤ countMigrating l := by
  induction l <;> first | grind [getEntry, countMigrating] | grind (splits := 20) [getEntry, countMigrating, Option.isSome]
theorem updateEntry_length (k : Nat) (fn : CacheEntry → CacheEntry) (l : List CacheEntry) : (updateEntry k fn l).length = l.length := by
  induction l <;> first | grind [updateEntry] | grind (splits := 20) [updateEntry, Option.isSome]
theorem countAllocated_append (l m : List CacheEntry) : countAllocated (l ++ m) = countAllocated l + countAllocated m := by
  induction l <;> first | grind [countAllocated] | grind (splits := 20) [countAllocated, Option.isSome]
theorem countDirty_append (l m : List CacheEntry) : countDirty (l ++ m) = countDirty l + countDirty m := by
  induction l <;> first | grind [countDirty] | grind (splits := 20) [countDirty, Option.isSome]
theorem countMigrating_append (l m : List CacheEntry) : countMigrating (l ++ m) = countMigrating l + countMigrating m := by
  induction l <;> first | grind [countMigrating] | grind (splits := 20) [countMigrating, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getEntry_gs (cb : Nat) (l : List CacheEntry) (x : CacheEntry) (h : getEntry cb l = some x) : x ∈ l ∧ (x.cblock == cb) := by
  induction l <;> first | grind [getEntry] | grind (splits := 20) [getEntry, Option.isSome]
theorem getEntry_gn (cb : Nat) (l : List CacheEntry) (h : getEntry cb l = none) : ∀ x ∈ l, ¬(x.cblock == cb) := by
  induction l <;> first | grind [getEntry] | grind (splits := 20) [getEntry, Option.isSome]
theorem oblockMapped_gx (ob : Nat) (l : List CacheEntry) : oblockMapped ob l = true ↔ ∃ x ∈ l, ((x.oblock == some ob)) := by
  induction l <;> first | grind [oblockMapped] | grind (splits := 20) [oblockMapped, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem oblockMapped_app_or (ob : Nat) (l m : List CacheEntry) : oblockMapped ob (l ++ m) = (oblockMapped ob l || oblockMapped ob m) := by
  induction l <;> first | grind [oblockMapped] | grind (splits := 20) [oblockMapped, Option.isSome]
theorem countAllocated_app_add  (l m : List CacheEntry) : countAllocated  (l ++ m) = countAllocated  l + countAllocated  m := by
  induction l <;> first | grind [countAllocated] | grind (splits := 20) [countAllocated, Option.isSome]
theorem countDirty_app_add  (l m : List CacheEntry) : countDirty  (l ++ m) = countDirty  l + countDirty  m := by
  induction l <;> first | grind [countDirty] | grind (splits := 20) [countDirty, Option.isSome]
theorem countMigrating_app_add  (l m : List CacheEntry) : countMigrating  (l ++ m) = countMigrating  l + countMigrating  m := by
  induction l <;> first | grind [countMigrating] | grind (splits := 20) [countMigrating, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_cblock_ap_id (a : CacheEntry) (l : List CacheEntry) (h : NoDupNat (l.map (·.cblock))) (h2 : ∀ x ∈ l, x.cblock ≠ a.cblock) : NoDupNat ((l ++ [a]).map (·.cblock)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateEntry_cblock_s_hh (cb : Nat) (f : CacheEntry → CacheEntry) (l : List CacheEntry) (hf_f : ∀ x, (f x).cblock = x.cblock) : ((updateEntry cb f l).map (·.cblock)).Sublist (l.map (·.cblock)) := by
  induction l with
  | nil => simp [updateEntry]
  | cons a0 t ih =>
    simp only [updateEntry, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_cblock_updateEntry_id (cb : Nat) (f : CacheEntry → CacheEntry) (l : List CacheEntry) (hf_f : ∀ x, (f x).cblock = x.cblock) (h : NoDupNat (l.map (·.cblock))) : NoDupNat ((updateEntry cb f l).map (·.cblock)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateEntry_cblock_s_hh cb f l hf_f)
theorem countAllocated_getEntry_fle  (k0 : Nat) (l0 : List CacheEntry) (e0 : CacheEntry) (h : getEntry k0 l0 = some e0) : (if e0.oblock.isSome then 1 else 0) ≤ countAllocated l0 := by
  induction l0 with
  | nil => simp [getEntry] at h
  | cons a0 t0 ih =>
    simp only [getEntry] at h; split at h
    · cases h; simp only [countAllocated]; omega
    · have := ih h; simp only [countAllocated]; omega
theorem countDirty_getEntry_fle  (k0 : Nat) (l0 : List CacheEntry) (e0 : CacheEntry) (h : getEntry k0 l0 = some e0) : (if e0.dirty then 1 else 0) ≤ countDirty l0 := by
  induction l0 with
  | nil => simp [getEntry] at h
  | cons a0 t0 ih =>
    simp only [getEntry] at h; split at h
    · cases h; simp only [countDirty]; omega
    · have := ih h; simp only [countDirty]; omega
theorem countMigrating_getEntry_fle  (k0 : Nat) (l0 : List CacheEntry) (e0 : CacheEntry) (h : getEntry k0 l0 = some e0) : (if e0.migState != .idle then 1 else 0) ≤ countMigrating l0 := by
  induction l0 with
  | nil => simp [getEntry] at h
  | cons a0 t0 ih =>
    simp only [getEntry] at h; split at h
    · cases h; simp only [countMigrating]; omega
    · have := ih h; simp only [countMigrating]; omega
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
theorem NoDupNat_CacheEntry_cblock_uq_hh (l : List CacheEntry) (hn : NoDupNat (l.map (·.cblock))) (x y : CacheEntry) (hx : x ∈ l) (hy : y ∈ l) (e : x.cblock = y.cblock) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_CacheEntry_cblock_ax_hh (l : List CacheEntry) (a : CacheEntry) (hn : NoDupNat (l.map (·.cblock))) (h : ∀ y ∈ l, y.cblock ≠ a.cblock) : NoDupNat ((l ++ [a]).map (·.cblock)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updateEntry_yw (cb0 : Nat) (f0 : CacheEntry → CacheEntry) (l : List CacheEntry) (x : CacheEntry) (h : x ∈ updateEntry cb0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.cblock = cb0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateEntry] at h
  | cons a0 t ih => simp only [updateEntry] at h; grind
theorem updateEntry_yz_hh (cb0 : Nat) (f0 : CacheEntry → CacheEntry) (l : List CacheEntry) (h : ∀ y ∈ l, y.cblock ≠ cb0) : updateEntry cb0 f0 l = l := by
  induction l with
  | nil => simp [updateEntry]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateEntry, *]
theorem updateEntry_cblock_yk_hh (cb0 : Nat) (f0 : CacheEntry → CacheEntry) (l : List CacheEntry) (hf : ∀ y, (f0 y).cblock = y.cblock) (hn : (l.map (·.cblock)).Nodup) (x : CacheEntry) (h : x ∈ updateEntry cb0 f0 l) : (x ∈ l ∧ x.cblock ≠ cb0) ∨ ∃ y ∈ l, y.cblock = cb0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateEntry] at h
  | cons a0 t ih => have hz := updateEntry_yz_hh cb0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateEntry] at h; grind
theorem countAllocated_updateEntry_ym_hh  (cb0 : Nat) (f0 : CacheEntry → CacheEntry) (l : List CacheEntry) (e : CacheEntry) (hn : (l.map (·.cblock)).Nodup) (hm : e ∈ l) (hk : e.cblock = cb0) : countAllocated  (updateEntry cb0 f0 l) + countAllocated  [e] = countAllocated  l + countAllocated  [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateEntry_yz_hh cb0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateEntry, countAllocated, w, hk]; try omega
    · have := i g; have c : ¬ (a0.cblock = cb0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateEntry, countAllocated, c] at *; omega
theorem countAllocated_updateEntry_NoDupNat_yp_hh  (cb0 : Nat) (f0 : CacheEntry → CacheEntry) (l : List CacheEntry) (e : CacheEntry) (hn : NoDupNat (l.map (·.cblock))) (hm : e ∈ l) (hk : e.cblock = cb0) : countAllocated  (updateEntry cb0 f0 l) + countAllocated  [e] = countAllocated  l + countAllocated  [f0 e] := by
  rw [NoDupNat_n_hh] at hn; exact countAllocated_updateEntry_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countAllocated_updateEntry_NoDupNat_yp_hh => countAllocated  (updateEntry cb0 f0 l), e ∈ l
theorem countDirty_updateEntry_ym_hh  (cb0 : Nat) (f0 : CacheEntry → CacheEntry) (l : List CacheEntry) (e : CacheEntry) (hn : (l.map (·.cblock)).Nodup) (hm : e ∈ l) (hk : e.cblock = cb0) : countDirty  (updateEntry cb0 f0 l) + countDirty  [e] = countDirty  l + countDirty  [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateEntry_yz_hh cb0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateEntry, countDirty, w, hk]; try omega
    · have := i g; have c : ¬ (a0.cblock = cb0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateEntry, countDirty, c] at *; omega
theorem countDirty_updateEntry_NoDupNat_yp_hh  (cb0 : Nat) (f0 : CacheEntry → CacheEntry) (l : List CacheEntry) (e : CacheEntry) (hn : NoDupNat (l.map (·.cblock))) (hm : e ∈ l) (hk : e.cblock = cb0) : countDirty  (updateEntry cb0 f0 l) + countDirty  [e] = countDirty  l + countDirty  [f0 e] := by
  rw [NoDupNat_n_hh] at hn; exact countDirty_updateEntry_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countDirty_updateEntry_NoDupNat_yp_hh => countDirty  (updateEntry cb0 f0 l), e ∈ l
theorem countMigrating_updateEntry_ym_hh  (cb0 : Nat) (f0 : CacheEntry → CacheEntry) (l : List CacheEntry) (e : CacheEntry) (hn : (l.map (·.cblock)).Nodup) (hm : e ∈ l) (hk : e.cblock = cb0) : countMigrating  (updateEntry cb0 f0 l) + countMigrating  [e] = countMigrating  l + countMigrating  [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateEntry_yz_hh cb0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateEntry, countMigrating, w, hk]; try omega
    · have := i g; have c : ¬ (a0.cblock = cb0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateEntry, countMigrating, c] at *; omega
theorem countMigrating_updateEntry_NoDupNat_yp_hh  (cb0 : Nat) (f0 : CacheEntry → CacheEntry) (l : List CacheEntry) (e : CacheEntry) (hn : NoDupNat (l.map (·.cblock))) (hm : e ∈ l) (hk : e.cblock = cb0) : countMigrating  (updateEntry cb0 f0 l) + countMigrating  [e] = countMigrating  l + countMigrating  [f0 e] := by
  rw [NoDupNat_n_hh] at hn; exact countMigrating_updateEntry_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countMigrating_updateEntry_NoDupNat_yp_hh => countMigrating  (updateEntry cb0 f0 l), e ∈ l
theorem updateEntry_getEntry_fs (cb0 : Nat) (f0 : CacheEntry → CacheEntry) (l : List CacheEntry) (hf : ∀ y, (f0 y).cblock = y.cblock) : getEntry cb0 (updateEntry cb0 f0 l) = (getEntry cb0 l).map f0 := by
  induction l with
  | nil => simp [updateEntry, getEntry]
  | cons a0 t ih => by_cases c : a0.cblock = cb0 <;> simp [updateEntry, getEntry, c, hf, ih]
theorem updateEntry_getEntry_fo (cb0 : Nat) (f0 : CacheEntry → CacheEntry) (l : List CacheEntry) (j : Nat) (hf : ∀ y, (f0 y).cblock = y.cblock) (hj : j ≠ cb0) : getEntry j (updateEntry cb0 f0 l) = getEntry j l := by
  induction l with
  | nil => simp [updateEntry, getEntry]
  | cons a0 t ih => by_cases c : a0.cblock = cb0 <;> by_cases c2 : a0.cblock = j <;> first | (simp [updateEntry, getEntry, c, c2, hf, ih]; done) | (simp [updateEntry, getEntry, c, c2, hf, ih] <;> simp_all; done) | grind [updateEntry, getEntry]
theorem updateEntry_NoDupNat_yi_hh (cb0 : Nat) (f0 : CacheEntry → CacheEntry) (l : List CacheEntry) (y : CacheEntry) (hn : NoDupNat (l.map (·.cblock))) (h : y ∈ l) : (y ∈ updateEntry cb0 f0 l ∧ y.cblock ≠ cb0) ∨ (f0 y ∈ updateEntry cb0 f0 l ∧ y.cblock = cb0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateEntry_yz_hh cb0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.cblock = cb0
      · exact Or.inr ⟨by simp [updateEntry, c], c⟩
      · exact Or.inl ⟨by simp [updateEntry, c], c⟩
    · by_cases c : a0.cblock = cb0
      · have e : y.cblock ≠ cb0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateEntry, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateEntry, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateEntry, c, q.1], q.2⟩
grind_pattern updateEntry_NoDupNat_yi_hh => updateEntry cb0 f0 l, y ∈ l
theorem updateEntry_NoDupNat_ye_hh (cb0 : Nat) (f0 : CacheEntry → CacheEntry) (l : List CacheEntry) (e x : CacheEntry) (hf : ∀ y, (f0 y).cblock = y.cblock) (hn : NoDupNat (l.map (·.cblock))) (hm : e ∈ l) (hk : e.cblock = cb0) (h : x ∈ updateEntry cb0 f0 l) : (x ∈ l ∧ x.cblock ≠ cb0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateEntry_cblock_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_CacheEntry_cblock_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateEntry_NoDupNat_ye_hh => x ∈ updateEntry cb0 f0 l, e ∈ l
theorem updateEntry_NoDupNat_yk (cb0 : Nat) (f0 : CacheEntry → CacheEntry) (l : List CacheEntry) (hf : ∀ y, (f0 y).cblock = y.cblock) (hn : NoDupNat (l.map (·.cblock))) (x : CacheEntry) (h : x ∈ updateEntry cb0 f0 l) : (x ∈ l ∧ x.cblock ≠ cb0) ∨ ∃ y ∈ l, y.cblock = cb0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateEntry_cblock_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getEntry_pk_hh (cb0 : Nat) (l : List CacheEntry) (e : CacheEntry) (h : getEntry cb0 l = some e) : e ∈ l ∧ (e.cblock == cb0) := by
  induction l generalizing e with
  | nil => simp [getEntry] at h
  | cons a0 t ih => first | grind [getEntry] | (simp only [getEntry] at h; (repeat' split at h) <;> grind)
grind_pattern getEntry_pk_hh => getEntry cb0 l, some e
theorem getEntry_pk (cb0 : Nat) (l : List CacheEntry) (e : CacheEntry) (h : getEntry cb0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getEntry] at h
  | cons a0 t ih => first | grind [getEntry] | (simp only [getEntry] at h; (repeat' split at h) <;> grind)
theorem countAllocated_ml_hh  (l : List CacheEntry) (e : CacheEntry) (h : e ∈ l) : countAllocated  [e] ≤ countAllocated  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countAllocated]; omega
                    · have := ih g; simp only [countAllocated] at *; omega
grind_pattern countAllocated_ml_hh => countAllocated  l, e ∈ l
theorem countDirty_ml_hh  (l : List CacheEntry) (e : CacheEntry) (h : e ∈ l) : countDirty  [e] ≤ countDirty  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countDirty]; omega
                    · have := ih g; simp only [countDirty] at *; omega
grind_pattern countDirty_ml_hh => countDirty  l, e ∈ l
theorem countMigrating_ml_hh  (l : List CacheEntry) (e : CacheEntry) (h : e ∈ l) : countMigrating  [e] ≤ countMigrating  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countMigrating]; omega
                    · have := ih g; simp only [countMigrating] at *; omega
grind_pattern countMigrating_ml_hh => countMigrating  l, e ∈ l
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
def cn (g : CacheEntry → Nat) : List CacheEntry → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : CacheEntry → Nat) (l : List CacheEntry) (x : CacheEntry) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem ku (i : Nat) (f : CacheEntry → CacheEntry) (l : List CacheEntry) (p : CacheEntry) (h : getEntry i l = some p) (n : NoDupNat (l.map (·.cblock))) (hk : (f p).cblock = p.cblock) : (p ∈ l ∧ p.cblock = i) ∧ (updateEntry i f l).map (·.cblock) = l.map (·.cblock) ∧ (∀ x ∈ updateEntry i f l, x = f p ∨ (x ∈ l ∧ x.cblock ≠ i)) ∧ (∀ g : CacheEntry → Nat, cn g (updateEntry i f l) + g p = cn g l + g (f p)) ∧ getEntry i (updateEntry i f l) = some (f p) ∧ f p ∈ updateEntry i f l ∧ ∀ y ∈ l, y.cblock ≠ i → y ∈ updateEntry i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getEntry] at h; simp only [updateEntry]; split at h
    · rename_i z; cases h; have z' : p.cblock = i := by simpa using z
      rw [if_pos z]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [getEntry]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.cblock ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [getEntry]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem bq (a b : MigState) : (a == b) = decide (a = b) := by cases a <;> cases b <;> rfl
def IA (e : CacheEntry) : Nat := if e.oblock.isSome then 1 else 0
def ID (e : CacheEntry) : Nat := if e.dirty then 1 else 0
def IM (e : CacheEntry) : Nat := if e.migState != .idle then 1 else 0
theorem s1 (l : List CacheEntry) : countAllocated l = cn IA l ∧ countDirty l = cn ID l ∧ countMigrating l = cn IM l := by
  induction l with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons a r ih => simp only [countAllocated, countDirty, countMigrating, cn, ih, IA, ID, IM]; exact ⟨trivial, trivial, trivial⟩
def B (e : CacheEntry) : Prop := (e.oblock = none → e.dirty = false ∧ e.migState = .idle) ∧ (e.migState = .promoting → e.oblock.isSome ∧ e.dirty = false) ∧ (e.migState = .writeback → e.oblock.isSome ∧ e.dirty = true) ∧ (e.migState = .demoting → e.oblock.isSome ∧ e.dirty = false)
theorem sl (l : List CacheEntry) (h : ∀ x ∈ l, B x) : cn ID l ≤ cn IA l ∧ cn IA l ≤ l.length := by
  induction l with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons a t ih =>
    obtain ⟨i1, i2⟩ := ih fun x m => h x (List.mem_cons_of_mem _ m); have b := (h a (by simp)).1; simp only [cn, List.length_cons, ID, IA]
    rcases q : a.oblock with _ | k
    · rw [(b q).1]; simp; omega
    · simp; split <;> omega
theorem cl (g : CacheEntry → Nat) (l : List CacheEntry) (p : CacheEntry) (m : p ∈ l) : g p ≤ cn g l := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [cn]; rcases List.mem_cons.1 m with m | m
                   · rw [m]; omega
                   · have := ih m; omega
theorem fs (i : Nat) (f : CacheEntry → CacheEntry) (l : List CacheEntry) (p : CacheEntry) (e : getEntry i l = some p) (q : (f p).oblock = p.oblock) : (updateEntry i f l).filterMap (·.oblock) = l.filterMap (·.oblock) := by
  induction l with
  | nil => cases e
  | cons a t ih => simp only [getEntry] at e; simp only [updateEntry]; split at e
                   · rename_i z; cases e; rw [if_pos z]; simp only [List.filterMap_cons, q]
                   · rename_i z; rw [if_neg z]; simp only [List.filterMap_cons, ih e]
theorem fn (i : Nat) (f : CacheEntry → CacheEntry) (l : List CacheEntry) (p : CacheEntry) (e : getEntry i l = some p) (q : (f p).oblock = none) : ((updateEntry i f l).filterMap (·.oblock)).Sublist (l.filterMap (·.oblock)) := by
  induction l with
  | nil => cases e
  | cons a t ih => simp only [getEntry] at e; simp only [updateEntry]; split at e
                   · rename_i z; cases e; rw [if_pos z]; simp only [List.filterMap_cons, q]; split
                     · exact List.Sublist.refl _
                     · exact List.sublist_cons_self _ _
                   · rename_i z; rw [if_neg z]; simp only [List.filterMap_cons]; split
                     · exact ih e
                     · exact (ih e).cons₂ _
theorem om (b : Nat) (l : List CacheEntry) (h : oblockMapped b l = false) : b ∉ l.filterMap (·.oblock) := by
  induction l with
  | nil => intro m; cases m
  | cons a t ih =>
    simp only [oblockMapped, Bool.or_eq_false_iff] at h; intro m; obtain ⟨x, x1, x2⟩ := List.mem_filterMap.1 m
    rcases List.mem_cons.1 x1 with r | r
    · rw [r] at x2; have k := h.1; rw [x2] at k; simp at k
    · exact ih h.2 (List.mem_filterMap.2 ⟨x, r, x2⟩)
theorem fw (i b : Nat) (f : CacheEntry → CacheEntry) (l : List CacheEntry) (p : CacheEntry) (e : getEntry i l = some p) (o : p.oblock = none) (q : (f p).oblock = some b) (g : b ∉ l.filterMap (·.oblock)) (n : NoDupNat (l.filterMap (·.oblock))) : NoDupNat ((updateEntry i f l).filterMap (·.oblock)) ∧ ∀ x ∈ (updateEntry i f l).filterMap (·.oblock), x = b ∨ x ∈ l.filterMap (·.oblock) := by
  induction l with
  | nil => cases e
  | cons a t ih =>
    simp only [getEntry] at e; simp only [updateEntry]; split at e
    · rename_i z; cases e; rw [if_pos z]; simp only [List.filterMap_cons, o] at g n; simp only [List.filterMap_cons, q, o]
      exact ⟨⟨g, n⟩, fun x m => List.mem_cons.1 m⟩
    · rename_i z; rw [if_neg z]; rcases r : a.oblock with _ | k
      · simp only [List.filterMap_cons, r] at g n ⊢; exact ih e g n
      · simp only [List.filterMap_cons, r, List.mem_cons, not_or] at g n ⊢; obtain ⟨i1, i2⟩ := ih e g.2 n.2
        exact ⟨⟨fun m => (i2 k m).elim (fun q => g.1 q.symm) n.1, i1⟩, fun x m => m.elim (fun q => Or.inr (Or.inl q)) fun q => (i2 x q).imp id Or.inr⟩
theorem up (s : DmCacheState) (h : ValidDmCache s) (i : Nat) (p : CacheEntry) (e : getEntry i s.entries = some p) (f : CacheEntry → CacheEntry) (hk : (f p).cblock = p.cblock) (v : B (f p)) (nf : NoDupNat ((updateEntry i f s.entries).filterMap (·.oblock))) (A D M : Nat)
    (Q : IA p ≤ s.nrAllocated → ID p ≤ s.nrDirty → IM p ≤ s.nrMigrating → A + IA p = s.nrAllocated + IA (f p) ∧ D + ID p = s.nrDirty + ID (f p) ∧ M + IM p = s.nrMigrating + IM (f p)) (a b c d : Nat) : ValidDmCache ⟨s.cacheBlocks, updateEntry i f s.entries, A, D, M, a, b, c, d⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h; obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku i f _ p e h3 hk
  rw [(s1 _).1] at h5; rw [(s1 _).2.1] at h6; rw [(s1 _).2.2] at h7; have c1 := a4 IA; have c2 := a4 ID; have c3 := a4 IM
  obtain ⟨o1, o2, o3⟩ := Q (by rw [h5]; exact cl _ _ _ a1) (by rw [h6]; exact cl _ _ _ a1) (by rw [h7]; exact cl _ _ _ a1)
  have L : (updateEntry i f s.entries).length = s.entries.length := by have := congrArg List.length a2; simpa using this
  have N : ∀ x ∈ updateEntry i f s.entries, B x := fun x m => (a3 x m).elim (fun q => by rw [q]; exact v) fun q => h10 x q.1
  have t1 : A = cn IA (updateEntry i f s.entries) := by omega
  have t2 : D = cn ID (updateEntry i f s.entries) := by omega
  have t3 : M = cn IM (updateEntry i f s.entries) := by omega
  have k := sl _ N
  exact ⟨h1, L.trans h2, by (try dsimp only); rw [a2]; exact h3, nf, t1.trans (s1 _).1.symm, t2.trans (s1 _).2.1.symm, t3.trans (s1 _).2.2.symm, by (try dsimp only); omega, by (try dsimp only); omega, N⟩
theorem step_ok (s : DmCacheState) (o : DmCacheOp) (h : ValidDmCache s) : ValidDmCache (stepDmCache s o) := by
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hB⟩ := h
  cases o with
  | startPromote i b =>
    simp only [stepDmCache]; split
    · rename_i p e; have m := (ku i id _ p e h3 rfl).1.1; have w := hB p m; split
      · exact h
      · rename_i z; simp only [Bool.or_eq_true, not_or, bne, bq] at z; have ms : p.migState = .idle := by simpa using z.1.2
        rcases ob : p.oblock with _ | k
        · have dt := (w.1 ob).1
          exact up s h i p e (fun x => { x with oblock := some b, dirty := false, migState := .promoting }) rfl (by simp [B]) (fw i b _ _ p e ob rfl (om _ _ (Bool.eq_false_iff.2 z.2)) h4).1 _ _ _ (fun u1 u2 u3 => by simp [IA, ID, IM, ob, dt, ms, bne, bq] at u1 u2 u3 ⊢ <;> omega) _ _ _ _
        · simp [ob] at z
    · exact h
  | finishPromote i =>
    simp only [stepDmCache]; split
    · rename_i p e; have m := (ku i id _ p e h3 rfl).1.1; have w := hB p m; split
      · exact h
      · rename_i z; have ms : p.migState = .promoting := by simpa [bne, bq] using z
        have dt : p.dirty = false := (w.2.1 ms).2
        rcases ob : p.oblock with _ | b
        · have k := (w.2.1 ms).1; rw [ob] at k; cases k
        · exact up s h i p e (fun x => { x with migState := .idle }) rfl (by simp [B, ob, dt, ms]) (by rw [fs i _ _ p e rfl]; exact h4) _ _ _ (fun u1 u2 u3 => by simp [IA, ID, IM, ob, dt, ms, bne, bq] at u1 u2 u3 ⊢ <;> omega) _ _ _ _
    · exact h
  | markDirty i =>
    simp only [stepDmCache]; split
    · rename_i p e; have m := (ku i id _ p e h3 rfl).1.1; have w := hB p m; split
      · exact h
      · rename_i z; simp only [Bool.or_eq_true, not_or, bne, bq] at z; have ms : p.migState = .idle := by simpa using z.1.2
        have dt : p.dirty = false := by simpa using z.2
        rcases ob : p.oblock with _ | b
        · simp [ob] at z
        · exact up s h i p e (fun x => { x with dirty := true }) rfl (by simp [B, ob, dt, ms]) (by rw [fs i _ _ p e rfl]; exact h4) _ _ _ (fun u1 u2 u3 => by simp [IA, ID, IM, ob, dt, ms, bne, bq] at u1 u2 u3 ⊢ <;> omega) _ _ _ _
    · exact h
  | startWriteback i =>
    simp only [stepDmCache]; split
    · rename_i p e; have m := (ku i id _ p e h3 rfl).1.1; have w := hB p m; split
      · exact h
      · rename_i z; simp only [Bool.or_eq_true, not_or, bne, bq] at z; have ms : p.migState = .idle := by simpa using z.1.2
        have dt : p.dirty = true := by simpa using z.2
        rcases ob : p.oblock with _ | b
        · simp [ob] at z
        · exact up s h i p e (fun x => { x with migState := .writeback }) rfl (by simp [B, ob, dt, ms]) (by rw [fs i _ _ p e rfl]; exact h4) _ _ _ (fun u1 u2 u3 => by simp [IA, ID, IM, ob, dt, ms, bne, bq] at u1 u2 u3 ⊢ <;> omega) _ _ _ _
    · exact h
  | finishWriteback i =>
    simp only [stepDmCache]; split
    · rename_i p e; have m := (ku i id _ p e h3 rfl).1.1; have w := hB p m; split
      · exact h
      · rename_i z; simp only [Bool.or_eq_true, not_or, bne, bq] at z; have ms : p.migState = .writeback := by simpa using z.1
        have dt : p.dirty = true := (w.2.2.1 ms).2
        rcases ob : p.oblock with _ | b
        · have k := (w.2.2.1 ms).1; rw [ob] at k; cases k
        · exact up s h i p e (fun x => { x with dirty := false, migState := .idle }) rfl (by simp [B, ob, dt, ms]) (by rw [fs i _ _ p e rfl]; exact h4) _ _ _ (fun u1 u2 u3 => by simp [IA, ID, IM, ob, dt, ms, bne, bq] at u1 u2 u3 ⊢ <;> omega) _ _ _ _
    · exact h
  | startDemote i =>
    simp only [stepDmCache]; split
    · rename_i p e; have m := (ku i id _ p e h3 rfl).1.1; have w := hB p m; split
      · exact h
      · rename_i z; simp only [Bool.or_eq_true, not_or, bne, bq] at z; have ms : p.migState = .idle := by simpa using z.1.2
        have dt : p.dirty = false := by simpa using z.2
        rcases ob : p.oblock with _ | b
        · simp [ob] at z
        · exact up s h i p e (fun x => { x with migState := .demoting }) rfl (by simp [B, ob, dt, ms]) (by rw [fs i _ _ p e rfl]; exact h4) _ _ _ (fun u1 u2 u3 => by simp [IA, ID, IM, ob, dt, ms, bne, bq] at u1 u2 u3 ⊢ <;> omega) _ _ _ _
    · exact h
  | finishDemote i =>
    simp only [stepDmCache]; split
    · rename_i p e; have m := (ku i id _ p e h3 rfl).1.1; have w := hB p m; split
      · exact h
      · rename_i z; have ms : p.migState = .demoting := by simpa [bne, bq] using z
        have dt : p.dirty = false := (w.2.2.2 ms).2
        rcases ob : p.oblock with _ | b
        · have k := (w.2.2.2 ms).1; rw [ob] at k; cases k
        · exact up s h i p e (fun x => { x with oblock := none, dirty := false, migState := .idle }) rfl (by simp [B, ob, dt, ms]) (ns _ _ h4 (fn i _ _ p e rfl)) _ _ _ (fun u1 u2 u3 => by simp [IA, ID, IM, ob, dt, ms, bne, bq] at u1 u2 u3 ⊢ <;> omega) _ _ _ _
    · exact h
theorem mf (l : List CacheEntry) (h : NoDupNat (l.map (·.cblock))) (d : CacheEntry) (m : d ∈ l) : getEntry d.cblock l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [getEntry]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
theorem c1 (s : DmCacheState) (e : CacheEntry) (b : Nat) (h : ValidDmCache s) (m : e ∈ s.entries) (k : e.migState ≠ .idle) : (stepDmCache s (.startPromote e.cblock b)).entries = s.entries ∧ (stepDmCache s (.markDirty e.cblock)).entries = s.entries ∧ (stepDmCache s (.startWriteback e.cblock)).entries = s.entries ∧ (stepDmCache s (.startDemote e.cblock)).entries = s.entries ∧ (stepDmCache s (.startDemote e.cblock)).rejectCount = s.rejectCount + 1 := by
  have z : (e.migState != .idle) = true := by simpa [bne, bq] using k
  simp only [stepDmCache, mf _ h.2.2.1 e m, z, Bool.or_true, Bool.true_or, if_true]; exact ⟨trivial, trivial, trivial, trivial, trivial⟩
theorem c2 (s : DmCacheState) (e : CacheEntry) (h : ValidDmCache s) (m : e ∈ s.entries) (z : e.dirty = true) : (stepDmCache s (.startDemote e.cblock)).entries = s.entries ∧ (stepDmCache s (.startDemote e.cblock)).nrDirty = s.nrDirty ∧ (stepDmCache s (.startDemote e.cblock)).rejectCount = s.rejectCount + 1 := by
  simp only [stepDmCache, mf _ h.2.2.1 e m, z, Bool.or_true, if_true]; exact ⟨trivial, trivial, trivial⟩
theorem c3 (s : DmCacheState) (e : CacheEntry) (h : ValidDmCache s) (m : e ∈ s.entries) (a : e.oblock.isSome = true) (b : e.migState = .idle) (c : e.dirty = true) : (runDmCache s [.startWriteback e.cblock, .finishWriteback e.cblock]).nrDirty = s.nrDirty - 1 ∧ (runDmCache s [.startWriteback e.cblock, .finishWriteback e.cblock]).nrAllocated = s.nrAllocated ∧ ∃ x ∈ (runDmCache s [.startWriteback e.cblock, .finishWriteback e.cblock]).entries, x.cblock = e.cblock ∧ x.oblock = e.oblock ∧ x.dirty = false ∧ x.migState = .idle := by
  have E := mf _ h.2.2.1 e m; have k1 := ku e.cblock (fun x => { x with migState := .writeback }) _ e E h.2.2.1 rfl; have n1 := h.2.2.1; rw [← k1.2.1] at n1
  have k2 := ku e.cblock (fun x => { x with dirty := false, migState := .idle }) _ _ k1.2.2.2.2.1 n1 rfl
  have o : e.oblock.isNone = false := by cases q : e.oblock <;> simp_all
  have q1 : stepDmCache s (.startWriteback e.cblock) = { s with entries := updateEntry e.cblock (fun x => { x with migState := .writeback }) s.entries, nrMigrating := s.nrMigrating + 1 } := by simp only [stepDmCache, E, o, b, c]; rfl
  simp only [runDmCache]; rw [q1]; simp only [stepDmCache, k1.2.2.2.2.1, c]
  exact ⟨rfl, rfl, _, k2.2.2.2.2.2.1, rfl, rfl, rfl, rfl⟩
theorem mi (n i : Nat) : (mkInitEntriesAux i n).length = n ∧ NoDupNat ((mkInitEntriesAux i n).map (·.cblock)) ∧ (∀ w ∈ mkInitEntriesAux i n, i ≤ w.cblock ∧ w.oblock = none ∧ w.dirty = false ∧ w.migState = .idle) ∧ (mkInitEntriesAux i n).filterMap (·.oblock) = [] ∧ countAllocated (mkInitEntriesAux i n) = 0 ∧ countDirty (mkInitEntriesAux i n) = 0 ∧ countMigrating (mkInitEntriesAux i n) = 0 := by
  induction n generalizing i with
  | zero => exact ⟨rfl, trivial, fun w m => (by cases m), rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ih (i + 1); simp only [mkInitEntriesAux]
    refine ⟨by simp only [List.length_cons, a1], ⟨fun m => ?_, a2⟩, fun w m => ?_, a4, by simp only [countAllocated, a5]; rfl, by simp only [countDirty, a6]; rfl, by simp only [countMigrating, a7]; rfl⟩
    · obtain ⟨x, m, q⟩ := List.mem_map.1 m; have := (a3 x m).1; (try dsimp only at q); omega
    · rcases List.mem_cons.1 m with m | m
      · rw [m]; exact ⟨Nat.le_refl _, rfl, rfl, rfl⟩
      · have := a3 w m; exact ⟨by omega, this.2⟩
theorem ini (n : Nat) (h : n ≥ 1) : ValidDmCache (initDmCache n) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := mi n 0
  refine ⟨h, a1, a2, by simp only [initDmCache]; rw [a4]; trivial, a5.symm, a6.symm, a7.symm, Nat.le_refl _, Nat.zero_le _, fun e m => ?_⟩
  obtain ⟨-, b1, b2, b3⟩ := a3 e m; rw [b1, b2, b3]
  exact ⟨fun _ => ⟨rfl, rfl⟩, fun k => (by cases k), fun k => (by cases k), fun k => (by cases k)⟩
--nohint mi
--nohint ini



theorem run_ok (ops : List DmCacheOp) : ∀ s, ValidDmCache s → ValidDmCache (runDmCache s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i a; exact run_ok _ _ (ini _ a)
  · rename_i h m k; exact (c1 _ _ _ h m k).1
  · rename_i h m k; exact (c1 _ _ 0 h m k).2.1
  · rename_i h m k; exact (c1 _ _ 0 h m k).2.2.1
  · rename_i h m k; exact (c1 _ _ 0 h m k).2.2.2.1
  · rename_i h m k; exact (c1 _ _ 0 h m k).2.2.2.2
  · rename_i h m k; exact (c2 _ _ h m k).1
  · rename_i h m k; exact (c2 _ _ h m k).2.1
  · rename_i h m k; exact (c2 _ _ h m k).2.2
  · rename_i h m a b c; exact (c3 _ _ h m a b c).1
  · rename_i h m a b c; exact (c3 _ _ h m a b c).2.1
  · rename_i h m a b c; exact (c3 _ _ h m a b c).2.2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
