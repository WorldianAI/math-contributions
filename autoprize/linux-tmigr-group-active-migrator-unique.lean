/-
  AutoPrize (autoprize.org), problem linux-tmigr-group-active-migrator-unique
  Accepted 2026-12-31, proof id 61241, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getLeaf_mem (k : Nat) (l : List LeafGroup) (e : LeafGroup) (h : getLeaf k l = some e) : e ∈ l ∧ e.gid = k := by
  induction l <;> first | grind [getLeaf] | grind (splits := 20) [getLeaf, Option.isSome]
theorem getLeaf_none (k : Nat) (l : List LeafGroup) (h : getLeaf k l = none) : ∀ e ∈ l, e.gid ≠ k := by
  induction l <;> first | grind [getLeaf] | grind (splits := 20) [getLeaf, Option.isSome]
theorem getLeaf_isNone (k : Nat) (l : List LeafGroup) (h : (getLeaf k l).isSome = false) : getLeaf k l = none := by
  induction l <;> first | grind [getLeaf, Option.isSome] | grind (splits := 20) [getLeaf, Option.isSome, Option.isSome]
theorem getTmigrCpu_mem (k : Nat) (l : List TmigrCpu) (e : TmigrCpu) (h : getTmigrCpu k l = some e) : e ∈ l ∧ e.cpuId = k := by
  induction l <;> first | grind [getTmigrCpu] | grind (splits := 20) [getTmigrCpu, Option.isSome]
theorem getTmigrCpu_none (k : Nat) (l : List TmigrCpu) (h : getTmigrCpu k l = none) : ∀ e ∈ l, e.cpuId ≠ k := by
  induction l <;> first | grind [getTmigrCpu] | grind (splits := 20) [getTmigrCpu, Option.isSome]
theorem getTmigrCpu_isNone (k : Nat) (l : List TmigrCpu) (h : (getTmigrCpu k l).isSome = false) : getTmigrCpu k l = none := by
  induction l <;> first | grind [getTmigrCpu, Option.isSome] | grind (splits := 20) [getTmigrCpu, Option.isSome, Option.isSome]
theorem removeNat_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeNat k l) : x ∈ l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removeNat k l).length + 1 = l.length := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removeNat k l = l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removeNat k l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem NoDupNat_removeNat (k : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (removeNat k l) := by
  induction l <;> first | grind [removeNat, NoDupNat, removeNat_mem] | grind (splits := 20) [removeNat, NoDupNat, removeNat_mem, Option.isSome]
theorem removeNat_not (k : Nat) (l : List Nat) (h : NoDupNat l) : k ∉ removeNat k l := by
  induction l <;> first | grind [removeNat, NoDupNat, removeNat_mem] | grind (splits := 20) [removeNat, NoDupNat, removeNat_mem, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem setLeaf_len_le (gid : Nat) (f : LeafGroup → LeafGroup) (l : List LeafGroup) : (setLeaf gid f l).length ≤ l.length := by
  induction l <;> first | grind [setLeaf] | grind (splits := 20) [setLeaf, Option.isSome]
theorem setLeaf_len_eq (gid : Nat) (f : LeafGroup → LeafGroup) (l : List LeafGroup) : (setLeaf gid f l).length = l.length := by
  induction l <;> first | grind [setLeaf] | grind (splits := 20) [setLeaf, Option.isSome]
theorem setTmigrCpu_len_le (cid : Nat) (f : TmigrCpu → TmigrCpu) (l : List TmigrCpu) : (setTmigrCpu cid f l).length ≤ l.length := by
  induction l <;> first | grind [setTmigrCpu] | grind (splits := 20) [setTmigrCpu, Option.isSome]
theorem setTmigrCpu_len_eq (cid : Nat) (f : TmigrCpu → TmigrCpu) (l : List TmigrCpu) : (setTmigrCpu cid f l).length = l.length := by
  induction l <;> first | grind [setTmigrCpu] | grind (splits := 20) [setTmigrCpu, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getLeaf_gs (gid : Nat) (l : List LeafGroup) (x : LeafGroup) (h : getLeaf gid l = some x) : x ∈ l ∧ (x.gid == gid) := by
  induction l <;> first | grind [getLeaf] | grind (splits := 20) [getLeaf, Option.isSome]
theorem getLeaf_gn (gid : Nat) (l : List LeafGroup) (h : getLeaf gid l = none) : ∀ x ∈ l, ¬(x.gid == gid) := by
  induction l <;> first | grind [getLeaf] | grind (splits := 20) [getLeaf, Option.isSome]
theorem getTmigrCpu_gs (cid : Nat) (l : List TmigrCpu) (x : TmigrCpu) (h : getTmigrCpu cid l = some x) : x ∈ l ∧ (x.cpuId == cid) := by
  induction l <;> first | grind [getTmigrCpu] | grind (splits := 20) [getTmigrCpu, Option.isSome]
theorem getTmigrCpu_gn (cid : Nat) (l : List TmigrCpu) (h : getTmigrCpu cid l = none) : ∀ x ∈ l, ¬(x.cpuId == cid) := by
  induction l <;> first | grind [getTmigrCpu] | grind (splits := 20) [getTmigrCpu, Option.isSome]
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
theorem NoDupNat_gid_ap_id (a : LeafGroup) (l : List LeafGroup) (h : NoDupNat (l.map (·.gid))) (h2 : ∀ x ∈ l, x.gid ≠ a.gid) : NoDupNat ((l ++ [a]).map (·.gid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem setLeaf_gid_s_hh (gid : Nat) (f : LeafGroup → LeafGroup) (l : List LeafGroup) (hf_f : ∀ x, (f x).gid = x.gid) : ((setLeaf gid f l).map (·.gid)).Sublist (l.map (·.gid)) := by
  induction l with
  | nil => simp [setLeaf]
  | cons a0 t ih =>
    simp only [setLeaf, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_gid_setLeaf_id (gid : Nat) (f : LeafGroup → LeafGroup) (l : List LeafGroup) (hf_f : ∀ x, (f x).gid = x.gid) (h : NoDupNat (l.map (·.gid))) : NoDupNat ((setLeaf gid f l).map (·.gid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (setLeaf_gid_s_hh gid f l hf_f)
theorem NoDupNat_cpuId_ap_id (a : TmigrCpu) (l : List TmigrCpu) (h : NoDupNat (l.map (·.cpuId))) (h2 : ∀ x ∈ l, x.cpuId ≠ a.cpuId) : NoDupNat ((l ++ [a]).map (·.cpuId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem setTmigrCpu_cpuId_s_hh (cid : Nat) (f : TmigrCpu → TmigrCpu) (l : List TmigrCpu) (hf_f : ∀ x, (f x).cpuId = x.cpuId) : ((setTmigrCpu cid f l).map (·.cpuId)).Sublist (l.map (·.cpuId)) := by
  induction l with
  | nil => simp [setTmigrCpu]
  | cons a0 t ih =>
    simp only [setTmigrCpu, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_cpuId_setTmigrCpu_id (cid : Nat) (f : TmigrCpu → TmigrCpu) (l : List TmigrCpu) (hf_f : ∀ x, (f x).cpuId = x.cpuId) (h : NoDupNat (l.map (·.cpuId))) : NoDupNat ((setTmigrCpu cid f l).map (·.cpuId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (setTmigrCpu_cpuId_s_hh cid f l hf_f)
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
theorem NoDupNat_LeafGroup_gid_uq_hh (l : List LeafGroup) (hn : NoDupNat (l.map (·.gid))) (x y : LeafGroup) (hx : x ∈ l) (hy : y ∈ l) (e : x.gid = y.gid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_LeafGroup_gid_ax_hh (l : List LeafGroup) (a : LeafGroup) (hn : NoDupNat (l.map (·.gid))) (h : ∀ y ∈ l, y.gid ≠ a.gid) : NoDupNat ((l ++ [a]).map (·.gid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_TmigrCpu_cpuId_uq_hh (l : List TmigrCpu) (hn : NoDupNat (l.map (·.cpuId))) (x y : TmigrCpu) (hx : x ∈ l) (hy : y ∈ l) (e : x.cpuId = y.cpuId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_TmigrCpu_cpuId_ax_hh (l : List TmigrCpu) (a : TmigrCpu) (hn : NoDupNat (l.map (·.cpuId))) (h : ∀ y ∈ l, y.cpuId ≠ a.cpuId) : NoDupNat ((l ++ [a]).map (·.cpuId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem setLeaf_yw (gid0 : Nat) (f0 : LeafGroup → LeafGroup) (l : List LeafGroup) (x : LeafGroup) (h : x ∈ setLeaf gid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.gid = gid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [setLeaf] at h
  | cons a0 t ih => simp only [setLeaf] at h; grind
theorem setLeaf_yz_hh (gid0 : Nat) (f0 : LeafGroup → LeafGroup) (l : List LeafGroup) (h : ∀ y ∈ l, y.gid ≠ gid0) : setLeaf gid0 f0 l = l := by
  induction l with
  | nil => simp [setLeaf]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [setLeaf, *]
theorem setLeaf_gid_yk_hh (gid0 : Nat) (f0 : LeafGroup → LeafGroup) (l : List LeafGroup) (hf : ∀ y, (f0 y).gid = y.gid) (hn : (l.map (·.gid)).Nodup) (x : LeafGroup) (h : x ∈ setLeaf gid0 f0 l) : (x ∈ l ∧ x.gid ≠ gid0) ∨ ∃ y ∈ l, y.gid = gid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [setLeaf] at h
  | cons a0 t ih => have hz := setLeaf_yz_hh gid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [setLeaf] at h; grind
theorem setLeaf_getLeaf_fs (gid0 : Nat) (f0 : LeafGroup → LeafGroup) (l : List LeafGroup) (hf : ∀ y, (f0 y).gid = y.gid) : getLeaf gid0 (setLeaf gid0 f0 l) = (getLeaf gid0 l).map f0 := by
  induction l with
  | nil => simp [setLeaf, getLeaf]
  | cons a0 t ih => by_cases c : a0.gid = gid0 <;> simp [setLeaf, getLeaf, c, hf, ih]
theorem setLeaf_getLeaf_fo (gid0 : Nat) (f0 : LeafGroup → LeafGroup) (l : List LeafGroup) (j : Nat) (hf : ∀ y, (f0 y).gid = y.gid) (hj : j ≠ gid0) : getLeaf j (setLeaf gid0 f0 l) = getLeaf j l := by
  induction l with
  | nil => simp [setLeaf, getLeaf]
  | cons a0 t ih => by_cases c : a0.gid = gid0 <;> by_cases c2 : a0.gid = j <;> first | (simp [setLeaf, getLeaf, c, c2, hf, ih]; done) | (simp [setLeaf, getLeaf, c, c2, hf, ih] <;> simp_all; done) | grind [setLeaf, getLeaf]
theorem setLeaf_NoDupNat_yi_hh (gid0 : Nat) (f0 : LeafGroup → LeafGroup) (l : List LeafGroup) (y : LeafGroup) (hn : NoDupNat (l.map (·.gid))) (h : y ∈ l) : (y ∈ setLeaf gid0 f0 l ∧ y.gid ≠ gid0) ∨ (f0 y ∈ setLeaf gid0 f0 l ∧ y.gid = gid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := setLeaf_yz_hh gid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.gid = gid0
      · exact Or.inr ⟨by simp [setLeaf, c], c⟩
      · exact Or.inl ⟨by simp [setLeaf, c], c⟩
    · by_cases c : a0.gid = gid0
      · have e : y.gid ≠ gid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [setLeaf, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [setLeaf, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [setLeaf, c, q.1], q.2⟩
grind_pattern setLeaf_NoDupNat_yi_hh => setLeaf gid0 f0 l, y ∈ l
theorem setLeaf_NoDupNat_ye_hh (gid0 : Nat) (f0 : LeafGroup → LeafGroup) (l : List LeafGroup) (e x : LeafGroup) (hf : ∀ y, (f0 y).gid = y.gid) (hn : NoDupNat (l.map (·.gid))) (hm : e ∈ l) (hk : e.gid = gid0) (h : x ∈ setLeaf gid0 f0 l) : (x ∈ l ∧ x.gid ≠ gid0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases setLeaf_gid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_LeafGroup_gid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern setLeaf_NoDupNat_ye_hh => x ∈ setLeaf gid0 f0 l, e ∈ l
theorem setLeaf_NoDupNat_yk (gid0 : Nat) (f0 : LeafGroup → LeafGroup) (l : List LeafGroup) (hf : ∀ y, (f0 y).gid = y.gid) (hn : NoDupNat (l.map (·.gid))) (x : LeafGroup) (h : x ∈ setLeaf gid0 f0 l) : (x ∈ l ∧ x.gid ≠ gid0) ∨ ∃ y ∈ l, y.gid = gid0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact setLeaf_gid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem setTmigrCpu_yw (cid0 : Nat) (f0 : TmigrCpu → TmigrCpu) (l : List TmigrCpu) (x : TmigrCpu) (h : x ∈ setTmigrCpu cid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.cpuId = cid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [setTmigrCpu] at h
  | cons a0 t ih => simp only [setTmigrCpu] at h; grind
theorem setTmigrCpu_yz_hh (cid0 : Nat) (f0 : TmigrCpu → TmigrCpu) (l : List TmigrCpu) (h : ∀ y ∈ l, y.cpuId ≠ cid0) : setTmigrCpu cid0 f0 l = l := by
  induction l with
  | nil => simp [setTmigrCpu]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [setTmigrCpu, *]
theorem setTmigrCpu_cpuId_yk_hh (cid0 : Nat) (f0 : TmigrCpu → TmigrCpu) (l : List TmigrCpu) (hf : ∀ y, (f0 y).cpuId = y.cpuId) (hn : (l.map (·.cpuId)).Nodup) (x : TmigrCpu) (h : x ∈ setTmigrCpu cid0 f0 l) : (x ∈ l ∧ x.cpuId ≠ cid0) ∨ ∃ y ∈ l, y.cpuId = cid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [setTmigrCpu] at h
  | cons a0 t ih => have hz := setTmigrCpu_yz_hh cid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [setTmigrCpu] at h; grind
theorem setTmigrCpu_getTmigrCpu_fs (cid0 : Nat) (f0 : TmigrCpu → TmigrCpu) (l : List TmigrCpu) (hf : ∀ y, (f0 y).cpuId = y.cpuId) : getTmigrCpu cid0 (setTmigrCpu cid0 f0 l) = (getTmigrCpu cid0 l).map f0 := by
  induction l with
  | nil => simp [setTmigrCpu, getTmigrCpu]
  | cons a0 t ih => by_cases c : a0.cpuId = cid0 <;> simp [setTmigrCpu, getTmigrCpu, c, hf, ih]
theorem setTmigrCpu_getTmigrCpu_fo (cid0 : Nat) (f0 : TmigrCpu → TmigrCpu) (l : List TmigrCpu) (j : Nat) (hf : ∀ y, (f0 y).cpuId = y.cpuId) (hj : j ≠ cid0) : getTmigrCpu j (setTmigrCpu cid0 f0 l) = getTmigrCpu j l := by
  induction l with
  | nil => simp [setTmigrCpu, getTmigrCpu]
  | cons a0 t ih => by_cases c : a0.cpuId = cid0 <;> by_cases c2 : a0.cpuId = j <;> first | (simp [setTmigrCpu, getTmigrCpu, c, c2, hf, ih]; done) | (simp [setTmigrCpu, getTmigrCpu, c, c2, hf, ih] <;> simp_all; done) | grind [setTmigrCpu, getTmigrCpu]
theorem setTmigrCpu_NoDupNat_yi_hh (cid0 : Nat) (f0 : TmigrCpu → TmigrCpu) (l : List TmigrCpu) (y : TmigrCpu) (hn : NoDupNat (l.map (·.cpuId))) (h : y ∈ l) : (y ∈ setTmigrCpu cid0 f0 l ∧ y.cpuId ≠ cid0) ∨ (f0 y ∈ setTmigrCpu cid0 f0 l ∧ y.cpuId = cid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := setTmigrCpu_yz_hh cid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.cpuId = cid0
      · exact Or.inr ⟨by simp [setTmigrCpu, c], c⟩
      · exact Or.inl ⟨by simp [setTmigrCpu, c], c⟩
    · by_cases c : a0.cpuId = cid0
      · have e : y.cpuId ≠ cid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [setTmigrCpu, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [setTmigrCpu, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [setTmigrCpu, c, q.1], q.2⟩
grind_pattern setTmigrCpu_NoDupNat_yi_hh => setTmigrCpu cid0 f0 l, y ∈ l
theorem setTmigrCpu_NoDupNat_ye_hh (cid0 : Nat) (f0 : TmigrCpu → TmigrCpu) (l : List TmigrCpu) (e x : TmigrCpu) (hf : ∀ y, (f0 y).cpuId = y.cpuId) (hn : NoDupNat (l.map (·.cpuId))) (hm : e ∈ l) (hk : e.cpuId = cid0) (h : x ∈ setTmigrCpu cid0 f0 l) : (x ∈ l ∧ x.cpuId ≠ cid0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases setTmigrCpu_cpuId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_TmigrCpu_cpuId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern setTmigrCpu_NoDupNat_ye_hh => x ∈ setTmigrCpu cid0 f0 l, e ∈ l
theorem setTmigrCpu_NoDupNat_yk (cid0 : Nat) (f0 : TmigrCpu → TmigrCpu) (l : List TmigrCpu) (hf : ∀ y, (f0 y).cpuId = y.cpuId) (hn : NoDupNat (l.map (·.cpuId))) (x : TmigrCpu) (h : x ∈ setTmigrCpu cid0 f0 l) : (x ∈ l ∧ x.cpuId ≠ cid0) ∨ ∃ y ∈ l, y.cpuId = cid0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact setTmigrCpu_cpuId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getLeaf_pk_hh (gid0 : Nat) (l : List LeafGroup) (e : LeafGroup) (h : getLeaf gid0 l = some e) : e ∈ l ∧ (e.gid == gid0) := by
  induction l generalizing e with
  | nil => simp [getLeaf] at h
  | cons a0 t ih => first | grind [getLeaf] | (simp only [getLeaf] at h; (repeat' split at h) <;> grind)
grind_pattern getLeaf_pk_hh => getLeaf gid0 l, some e
theorem getLeaf_pk (gid0 : Nat) (l : List LeafGroup) (e : LeafGroup) (h : getLeaf gid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getLeaf] at h
  | cons a0 t ih => first | grind [getLeaf] | (simp only [getLeaf] at h; (repeat' split at h) <;> grind)
theorem getTmigrCpu_pk_hh (cid0 : Nat) (l : List TmigrCpu) (e : TmigrCpu) (h : getTmigrCpu cid0 l = some e) : e ∈ l ∧ (e.cpuId == cid0) := by
  induction l generalizing e with
  | nil => simp [getTmigrCpu] at h
  | cons a0 t ih => first | grind [getTmigrCpu] | (simp only [getTmigrCpu] at h; (repeat' split at h) <;> grind)
grind_pattern getTmigrCpu_pk_hh => getTmigrCpu cid0 l, some e
theorem getTmigrCpu_pk (cid0 : Nat) (l : List TmigrCpu) (e : TmigrCpu) (h : getTmigrCpu cid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getTmigrCpu] at h
  | cons a0 t ih => first | grind [getTmigrCpu] | (simp only [getTmigrCpu] at h; (repeat' split at h) <;> grind)
theorem setLeaf_mp_hh (gid0 : Nat) (f0 : LeafGroup → LeafGroup) (l : List LeafGroup) : setLeaf gid0 f0 l = l.map (fun y => (if y.gid == gid0 then f0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [setLeaf, List.map_cons, ih]
theorem setLeaf_mp_e_hh (gid0 : Nat) (f0 : LeafGroup → LeafGroup) (l : List LeafGroup) (x : LeafGroup) (h : x ∈ setLeaf gid0 f0 l) : ∃ y ∈ l, x = (if y.gid == gid0 then f0 y else y) := by
  rw [setLeaf_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern setLeaf_mp_e_hh => x ∈ setLeaf gid0 f0 l
theorem setTmigrCpu_mp_hh (cid0 : Nat) (f0 : TmigrCpu → TmigrCpu) (l : List TmigrCpu) : setTmigrCpu cid0 f0 l = l.map (fun y => (if y.cpuId == cid0 then f0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [setTmigrCpu, List.map_cons, ih]
theorem setTmigrCpu_mp_e_hh (cid0 : Nat) (f0 : TmigrCpu → TmigrCpu) (l : List TmigrCpu) (x : TmigrCpu) (h : x ∈ setTmigrCpu cid0 f0 l) : ∃ y ∈ l, x = (if y.cpuId == cid0 then f0 y else y) := by
  rw [setTmigrCpu_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern setTmigrCpu_mp_e_hh => x ∈ setTmigrCpu cid0 f0 l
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
def cn (g : LeafGroup → Nat) : List LeafGroup → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : LeafGroup → Nat) (l : List LeafGroup) (x : LeafGroup) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem uo (i : Nat) (f : LeafGroup → LeafGroup) (l : List LeafGroup) (h : i ∉ l.map (·.gid)) : setLeaf i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [setLeaf]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem ku (i : Nat) (f : LeafGroup → LeafGroup) (l : List LeafGroup) (p : LeafGroup) (h : getLeaf i l = some p) (n : NoDupNat (l.map (·.gid))) (hk : (f p).gid = p.gid) : (p ∈ l ∧ p.gid = i) ∧ (setLeaf i f l).map (·.gid) = l.map (·.gid) ∧ (∀ x ∈ setLeaf i f l, x = f p ∨ (x ∈ l ∧ x.gid ≠ i)) ∧ (∀ g : LeafGroup → Nat, cn g (setLeaf i f l) + g p = cn g l + g (f p)) ∧ getLeaf i (setLeaf i f l) = some (f p) ∧ f p ∈ setLeaf i f l ∧ ∀ y ∈ l, y.gid ≠ i → y ∈ setLeaf i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getLeaf] at h; simp only [setLeaf]; split at h
    · rename_i z; cases h; have z' : p.gid = i := by simpa using z
      rw [if_pos z, uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [getLeaf]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.gid ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [getLeaf]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem gn (i : Nat) (l : List LeafGroup) (h : getLeaf i l = none) : ∀ r ∈ l, r.gid ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getLeaf] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List LeafGroup) (h : getLeaf i l = none) : i ∉ l.map (·.gid) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem mf (l : List LeafGroup) (h : NoDupNat (l.map (·.gid))) (d : LeafGroup) (m : d ∈ l) : getLeaf d.gid l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [getLeaf]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
def t_cn (g : TmigrCpu → Nat) : List TmigrCpu → Nat | [] => 0 | b :: r => g b + t_cn g r
theorem t_ca (g : TmigrCpu → Nat) (l : List TmigrCpu) (x : TmigrCpu) : t_cn g (l ++ [x]) = t_cn g l + g x := by
  induction l with
  | nil => simp [t_cn]
  | cons a t ih => simp only [List.cons_append, t_cn, ih]; omega
theorem t_uo (i : Nat) (f : TmigrCpu → TmigrCpu) (l : List TmigrCpu) (h : i ∉ l.map (·.cpuId)) : setTmigrCpu i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [setTmigrCpu]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem t_ku (i : Nat) (f : TmigrCpu → TmigrCpu) (l : List TmigrCpu) (p : TmigrCpu) (h : getTmigrCpu i l = some p) (n : NoDupNat (l.map (·.cpuId))) (hk : (f p).cpuId = p.cpuId) : (p ∈ l ∧ p.cpuId = i) ∧ (setTmigrCpu i f l).map (·.cpuId) = l.map (·.cpuId) ∧ (∀ x ∈ setTmigrCpu i f l, x = f p ∨ (x ∈ l ∧ x.cpuId ≠ i)) ∧ (∀ g : TmigrCpu → Nat, t_cn g (setTmigrCpu i f l) + g p = t_cn g l + g (f p)) ∧ getTmigrCpu i (setTmigrCpu i f l) = some (f p) ∧ f p ∈ setTmigrCpu i f l ∧ ∀ y ∈ l, y.cpuId ≠ i → y ∈ setTmigrCpu i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getTmigrCpu] at h; simp only [setTmigrCpu]; split at h
    · rename_i z; cases h; have z' : p.cpuId = i := by simpa using z
      rw [if_pos z, t_uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [t_cn]; omega, by simp only [getTmigrCpu]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.cpuId ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [t_cn]; omega, by simp only [getTmigrCpu]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem t_gn (i : Nat) (l : List TmigrCpu) (h : getTmigrCpu i l = none) : ∀ r ∈ l, r.cpuId ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getTmigrCpu] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem t_gk (i : Nat) (l : List TmigrCpu) (h : getTmigrCpu i l = none) : i ∉ l.map (·.cpuId) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact t_gn i l h x m q
theorem t_mf (l : List TmigrCpu) (h : NoDupNat (l.map (·.cpuId))) (d : TmigrCpu) (m : d ∈ l) : getTmigrCpu d.cpuId l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [getTmigrCpu]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
theorem rm (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (removeNat x l) ∧ ∀ y, y ∈ removeNat x l ↔ y ∈ l ∧ y ≠ x := by
  induction l with
  | nil => exact ⟨trivial, fun y => ⟨fun m => (by cases m), fun m => (by cases m.1)⟩⟩
  | cons a t ih =>
    obtain ⟨i1, i2⟩ := ih h.2; simp only [removeNat]; split
    · rename_i z; have z : a = x := by simpa using z
      refine ⟨h.2, fun y => ⟨fun m => ⟨List.mem_cons_of_mem _ m, fun q => h.1 (by rw [z, ← q]; exact m)⟩, fun m => (List.mem_cons.1 m.1).resolve_left (by rw [z]; exact m.2)⟩⟩
    · rename_i z; have z : a ≠ x := by simpa using z
      refine ⟨⟨fun m => h.1 ((i2 a).1 m).1, i1⟩, fun y => ⟨fun m => ?_, fun m => ?_⟩⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact ⟨List.mem_cons_self, z⟩
        · exact ⟨List.mem_cons_of_mem _ ((i2 y).1 m).1, ((i2 y).1 m).2⟩
      · rcases List.mem_cons.1 m.1 with q | q
        · rw [q]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ ((i2 y).2 ⟨q, m.2⟩)
theorem up (s : TmigrState) (h : ValidTmigr s) (i j : Nat) (g : LeafGroup) (e : getLeaf j s.leaves = some g) (f : LeafGroup → LeafGroup) (ch A R : List Nat) (hf : f g = ⟨g.gid, ch, A, A.head?⟩) (C : List TmigrCpu) (d : Bool)
    (nC : NoDupNat (C.map (·.cpuId))) (q1 : ∀ x ∈ C, (x.cpuId = i ∧ x.groupId = j ∧ x.idle = d) ∨ (x ∈ s.cpus ∧ x.cpuId ≠ i)) (q2 : ∀ x ∈ s.cpus, ∃ y ∈ C, y.cpuId = x.cpuId ∧ y.groupId = x.groupId) (q3 : ∃ y ∈ C, y.cpuId = i ∧ y.groupId = j)
    (n1 : NoDupNat ch) (c1 : ∀ y, y ∈ ch ↔ y ∈ g.children ∨ y = i) (n2 : NoDupNat A) (c2 : ∀ y, y ≠ i → (y ∈ A ↔ y ∈ g.active)) (c3 : i ∈ A ↔ d = false)
    (n3 : NoDupNat R) (c4 : ∀ y, y ≠ j → (y ∈ R ↔ y ∈ s.rootActive)) (c5 : j ∈ R ↔ A ≠ []) (a b : Nat) : ValidTmigr ⟨setLeaf j f s.leaves, C, R, R.head?, a, b⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h; obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku j f _ g e h1 (by rw [hf])
  have L : ∀ x ∈ s.leaves, ∃ y ∈ setLeaf j f s.leaves, y.gid = x.gid ∧ ∀ z ∈ x.children, z ∈ y.children := fun x m => by
    by_cases z : x.gid = j
    · have := mf _ h1 x m; rw [z, e] at this; cases this; exact ⟨_, a6, by rw [hf], fun y k => by rw [hf]; exact (c1 y).2 (Or.inl k)⟩
    · exact ⟨x, a7 x m z, rfl, fun _ k => k⟩
  refine ⟨by (try dsimp only); rw [a2]; exact h1, nC, n3, rfl, fun y m => ?_, fun x m => ?_, fun x m => ?_⟩
  · by_cases z : y = j
    · exact ⟨_, a6, by rw [hf, z]; exact a0⟩
    · obtain ⟨u, u1, u2⟩ := h5 y ((c4 y z).1 m); obtain ⟨v, v1, v2, -⟩ := L u u1; exact ⟨v, v1, v2.trans u2⟩
  · rcases q1 x m with ⟨k1, k2, -⟩ | k
    · exact ⟨_, a6, by rw [hf, k2]; exact a0, by rw [hf, k1]; exact (c1 i).2 (Or.inr rfl)⟩
    · obtain ⟨u, u1, u2, u3⟩ := h6 x k.1; obtain ⟨v, v1, v2, v3⟩ := L u u1; exact ⟨v, v1, v2.trans u2, v3 _ u3⟩
  · rcases a3 x m with q | ⟨m, z⟩
    · obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h7 g a1; rw [q, hf]; refine ⟨n1, n2, rfl, fun y k => ?_, by rw [a0]; exact c5, fun u k r => ?_, fun y k => ?_⟩
      · by_cases z : y = i
        · exact (c1 y).2 (Or.inr z)
        · exact (c1 y).2 (Or.inl (b4 y ((c2 y z).1 k)))
      · rcases q1 u k with ⟨k1, k2, k3⟩ | k
        · rw [k1, k3]; exact c3
        · exact (c2 _ k.2).trans (b6 u k.1 r)
      · rcases (c1 y).1 k with k | k
        · obtain ⟨u, u1, u2, u3⟩ := b7 y k; obtain ⟨v, v1, v2, v3⟩ := q2 u u1; exact ⟨v, v1, v2.trans u2, v3.trans u3⟩
        · obtain ⟨v, v1, v2, v3⟩ := q3; exact ⟨v, v1, v2.trans k.symm, v3.trans a0.symm⟩
    · obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h7 x m; refine ⟨b1, b2, b3, b4, (c4 _ z).trans b5, fun u k r => ?_, fun y k => ?_⟩
      · rcases q1 u k with ⟨k1, k2, k3⟩ | k
        · exact absurd (r.symm.trans k2) z
        · exact b6 u k.1 r
      · obtain ⟨u, u1, u2, u3⟩ := b7 y k; obtain ⟨v, v1, v2, v3⟩ := q2 u u1; exact ⟨v, v1, v2.trans u2, v3.trans u3⟩
theorem ro (R A : List Nat) (j : Nat) (n : NoDupNat R) (h : j ∈ R ↔ A ≠ []) (i : Nat) : NoDupNat (if A.isEmpty then R ++ [j] else R) ∧ (∀ y, y ≠ j → (y ∈ (if A.isEmpty then R ++ [j] else R) ↔ y ∈ R)) ∧ (j ∈ (if A.isEmpty then R ++ [j] else R) ↔ A ++ [i] ≠ []) := by
  cases A with
  | nil => exact ⟨na _ _ n fun m => h.1 m rfl, fun y z => ⟨fun m => (List.mem_append.1 m).elim id fun k => absurd (List.mem_singleton.1 k) z, List.mem_append_left _⟩, ⟨fun _ => by simp, fun _ => List.mem_append_right _ (by simp)⟩⟩
  | cons a t => exact ⟨n, fun y z => Iff.rfl, ⟨fun _ => by simp, fun _ => h.2 (by simp)⟩⟩
theorem rq (R A : List Nat) (j : Nat) (n : NoDupNat R) (h : j ∈ R) : NoDupNat (if A.isEmpty then removeNat j R else R) ∧ (∀ y, y ≠ j → (y ∈ (if A.isEmpty then removeNat j R else R) ↔ y ∈ R)) ∧ (j ∈ (if A.isEmpty then removeNat j R else R) ↔ A ≠ []) := by
  cases A with
  | nil => have r := rm j R n; exact ⟨r.1, fun y z => ⟨fun m => ((r.2 y).1 m).1, fun m => (r.2 y).2 ⟨m, z⟩⟩, ⟨fun m => absurd rfl ((r.2 j).1 m).2, fun k => absurd rfl k⟩⟩
  | cons a t => exact ⟨n, fun y z => Iff.rfl, ⟨fun _ => by simp, fun _ => h⟩⟩
theorem ap (A : List Nat) (i : Nat) (n : NoDupNat A) (h : i ∉ A) : NoDupNat (A ++ [i]) ∧ (∀ y, y ≠ i → (y ∈ A ++ [i] ↔ y ∈ A)) ∧ i ∈ A ++ [i] :=
  ⟨na _ _ n h, fun y z => ⟨fun m => (List.mem_append.1 m).elim id fun k => absurd (List.mem_singleton.1 k) z, List.mem_append_left _⟩, List.mem_append_right _ (by simp)⟩
theorem cu (s : TmigrState) (h : ValidTmigr s) (i : Nat) (c : TmigrCpu) (e : getTmigrCpu i s.cpus = some c) (d : Bool) : c ∈ s.cpus ∧ c.cpuId = i ∧ NoDupNat ((setTmigrCpu i (fun x => { x with idle := d }) s.cpus).map (·.cpuId)) ∧ (∀ x ∈ setTmigrCpu i (fun x => { x with idle := d }) s.cpus, (x.cpuId = i ∧ x.groupId = c.groupId ∧ x.idle = d) ∨ (x ∈ s.cpus ∧ x.cpuId ≠ i)) ∧ (∀ x ∈ s.cpus, ∃ y ∈ setTmigrCpu i (fun x => { x with idle := d }) s.cpus, y.cpuId = x.cpuId ∧ y.groupId = x.groupId) ∧ ∃ y ∈ setTmigrCpu i (fun x => { x with idle := d }) s.cpus, y.cpuId = i ∧ y.groupId = c.groupId := by
  obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := t_ku i (fun x => { x with idle := d }) _ c e h.2.1 rfl
  refine ⟨a1, a0, by rw [a2]; exact h.2.1, fun x m => (a3 x m).imp (fun q => by rw [q]; exact ⟨a0, rfl, rfl⟩) id, fun x m => ?_, _, a6, a0, rfl⟩
  by_cases z : x.cpuId = i
  · have := t_mf _ h.2.1 x m; rw [z, e] at this; cases this; exact ⟨_, a6, rfl, rfl⟩
  · exact ⟨x, a7 x m z, rfl, rfl⟩
theorem c4 (s : TmigrState) (i j : Nat) (c : TmigrCpu) (g : LeafGroup) (h : ValidTmigr s) (e : getTmigrCpu i s.cpus = some c) (d : c.idle = false) (eg : getLeaf c.groupId s.leaves = some g) (m : j ∈ g.active) (n : j ≠ i) : ∃ g' m, getLeaf c.groupId (stepTmigr s (.cpuDeactivate i)).leaves = some g' ∧ g'.migrator = some m ∧ m ≠ i ∧ m ∈ g'.active := by
  have k := ku c.groupId (fun x => { x with active := removeNat i g.active, migrator := (removeNat i g.active).head? }) _ g eg h.1 rfl
  have a := k.2.2.2.2.1; obtain ⟨-, r2⟩ := rm i g.active (h.2.2.2.2.2.2 g k.1.1).2.1
  have E : (stepTmigr s (.cpuDeactivate i)).leaves = setLeaf c.groupId (fun x => { x with active := removeNat i g.active, migrator := (removeNat i g.active).head? }) s.leaves := by
    simp only [stepTmigr, e, d, eg]; rfl
  rw [E, a]; have z1 := (r2 j).2 ⟨m, n⟩
  have q : ∃ b t, removeNat i g.active = b :: t := by
    cases z : removeNat i g.active with
    | nil => rw [z] at z1; cases z1
    | cons b t => exact ⟨b, t, rfl⟩
  obtain ⟨b, t, z⟩ := q; have b1 : b ∈ removeNat i g.active := by rw [z]; exact List.mem_cons_self
  exact ⟨_, b, rfl, by (try dsimp only); rw [z]; rfl, ((r2 b).1 b1).2, b1⟩
theorem hd (l : List Nat) (h : l ≠ []) : ∃ b, l.head? = some b ∧ b ∈ l := by
  cases l with
  | nil => exact absurd rfl h
  | cons b t => exact ⟨b, rfl, List.mem_cons_self⟩
theorem c5 (s : TmigrState) (c : TmigrCpu) (h : ValidTmigr s) (m : c ∈ s.cpus) (d : c.idle = false) : ∃ mg g mc, s.rootMigrator = some mg ∧ getLeaf mg s.leaves = some g ∧ g.migrator = some mc ∧ ∃ cm ∈ s.cpus, cm.cpuId = mc ∧ cm.idle = false := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h; obtain ⟨g, mg, e, -⟩ := h6 c m; obtain ⟨-, -, -, -, a5, a6, -⟩ := h7 g mg
  have : g.active ≠ [] := fun k => by have := (a6 c m e.symm).2 d; rw [k] at this; cases this
  obtain ⟨r, r1, r2⟩ := hd s.rootActive fun k => by have := a5.2 this; rw [k] at this; cases this
  obtain ⟨u, mu, eu⟩ := h5 r r2; obtain ⟨-, -, b3, b4, b5, b6, b7⟩ := h7 u mu
  obtain ⟨x, x1, x2⟩ := hd u.active (b5.1 (by rw [eu]; exact r2)); obtain ⟨w, mw, w1, w2⟩ := b7 x (b4 x x2)
  exact ⟨r, u, x, h4.trans r1, by rw [← eu]; exact mf _ h1 u mu, b3.trans x1, w, mw, w1, (b6 w mw w2).1 (by rw [w1]; exact x2)⟩
theorem step_ok (s : TmigrState) (o : TmigrOp) (h : ValidTmigr s) : ValidTmigr (stepTmigr s o) := by
  have ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases o with
  | addLeafGroup j =>
    simp only [stepTmigr]; split
    · exact h
    · rename_i z; have g := gn _ _ (oi _ (Bool.eq_false_iff.2 z)); have g' := gk _ _ (oi _ (Bool.eq_false_iff.2 z))
      refine ⟨by (try dsimp only); rw [List.map_append]; exact na _ _ h1 g', h2, h3, h4, fun y m => ?_, fun x m => ?_, fun x m => ?_⟩
      · obtain ⟨u, u1, u2⟩ := h5 y m; exact ⟨u, List.mem_append_left _ u1, u2⟩
      · obtain ⟨u, u1, u2⟩ := h6 x m; exact ⟨u, List.mem_append_left _ u1, u2⟩
      · rcases List.mem_append.1 m with m | m
        · exact h7 x m
        · rw [List.mem_singleton.1 m]; refine ⟨trivial, trivial, rfl, fun x m => (by cases m), ⟨fun k => ?_, fun k => absurd rfl k⟩, fun c m r => ?_, fun x m => (by cases m)⟩
          · obtain ⟨u, u1, u2⟩ := h5 j k; exact absurd u2 (g u u1)
          · obtain ⟨u, u1, u2, -⟩ := h6 c m; exact absurd (u2.trans r) (g u u1)
  | addCpu i j =>
    simp only [stepTmigr]; split
    · exact h
    · rename_i z; have z1 := t_gn _ _ (oi _ (Bool.eq_false_iff.2 z)); have z2 := t_gk _ _ (oi _ (Bool.eq_false_iff.2 z)); split
      · exact h
      · rename_i g e; have a := (ku j id _ g e h1 rfl).1; obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h7 g a.1
        have c0 : i ∉ g.children := fun k => by obtain ⟨u, u1, u2, -⟩ := b7 i k; exact z1 u u1 u2
        have A := ap g.active i b2 fun k => c0 (b4 i k); have C := ap g.children i b1 c0; rw [a.2] at b5; have r := ro s.rootActive g.active j h3 b5 i
        exact up s h i j g e _ (g.children ++ [i]) (g.active ++ [i]) _ rfl _ false (by rw [List.map_append]; exact na _ _ h2 z2) (fun x m => (List.mem_append.1 m).elim (fun k => Or.inr ⟨k, z1 x k⟩) fun k => Or.inl (by rw [List.mem_singleton.1 k]; exact ⟨rfl, rfl, rfl⟩)) (fun x m => ⟨x, List.mem_append_left _ m, rfl, rfl⟩) ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl), rfl, rfl⟩ C.1 (fun y => by simp) A.1 A.2.1 ⟨fun _ => rfl, fun _ => A.2.2⟩ r.1 r.2.1 r.2.2 _ _
  | cpuDeactivate i =>
    simp only [stepTmigr]; split
    · exact h
    · rename_i c e2; split
      · exact h
      · rename_i z; have z : c.idle = false := by simpa using z
        split
        · exact h
        · rename_i g e; have a := (ku c.groupId id _ g e h1 rfl).1; obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h7 g a.1; obtain ⟨u1, u2, u3, u4, u5, u6⟩ := cu s h i c e2 true
          have m : i ∈ g.active := by have := (b6 c u1 a.2.symm).2 z; rw [u2] at this; exact this
          have A := rm i g.active b2; have r := rq s.rootActive (removeNat i g.active) c.groupId h3 (by rw [← a.2]; exact b5.2 (List.ne_nil_of_mem m))
          exact up s h i c.groupId g e _ g.children (removeNat i g.active) _ rfl _ true u3 u4 u5 u6 b1 (fun y => ⟨Or.inl, fun k => k.elim id fun k => by rw [k]; exact b4 i m⟩) A.1 (fun y z => ⟨fun k => ((A.2 y).1 k).1, fun k => (A.2 y).2 ⟨k, z⟩⟩) ⟨fun k => absurd rfl ((A.2 i).1 k).2, fun k => (by cases k)⟩ r.1 r.2.1 r.2.2 _ _
  | cpuActivate i =>
    simp only [stepTmigr]; split
    · exact h
    · rename_i c e2; split
      · exact h
      · rename_i z; have z : c.idle = true := by simpa using z
        split
        · exact h
        · rename_i g e; have a := (ku c.groupId id _ g e h1 rfl).1; obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h7 g a.1; obtain ⟨u1, u2, u3, u4, u5, u6⟩ := cu s h i c e2 false
          have m : i ∉ g.active := fun k => by have := (b6 c u1 a.2.symm).1 (by rw [u2]; exact k); rw [z] at this; cases this
          have m2 : i ∈ g.children := by
            obtain ⟨u, v1, v2, v3⟩ := h6 c u1; have := mf _ h1 u v1; rw [v2, e] at this; cases this; rw [u2] at v3; exact v3
          have A := ap g.active i b2 m; rw [a.2] at b5; have r := ro s.rootActive g.active c.groupId h3 b5 i
          exact up s h i c.groupId g e _ g.children (g.active ++ [i]) _ rfl _ false u3 u4 u5 u6 b1 (fun y => ⟨Or.inl, fun k => k.elim id fun k => by rw [k]; exact m2⟩) A.1 A.2.1 ⟨fun _ => rfl, fun _ => A.2.2⟩ r.1 r.2.1 r.2.2 _ _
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
--nohint t_gn
--nohint t_gk
--nohint t_mf
--nohint rm
--nohint up
--nohint ro
--nohint rq
--nohint ap
--nohint cu



theorem run_ok (ops : List TmigrOp) : ∀ s, ValidTmigr s → ValidTmigr (runTmigr s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidTmigr (initTmigr ) := by
  first | (simp [ValidTmigr, initTmigr, NoDupNat, removeNat, getLeaf, setLeaf, getTmigrCpu, setTmigrCpu, rejTmigr, getLeaf_mem, getLeaf_none, getLeaf_isNone, getTmigrCpu_mem, getTmigrCpu_none, getTmigrCpu_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setLeaf_len_le, setLeaf_len_eq, setTmigrCpu_len_le, setTmigrCpu_len_eq, NoDupNat_app, NoDupNat_cat, getLeaf_gs, getLeaf_gn, getTmigrCpu_gs, getTmigrCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gid_ap_id, NoDupNat_gid_setLeaf_id, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_setTmigrCpu_id, setLeaf_yw, setLeaf_getLeaf_fs, setLeaf_getLeaf_fo, setLeaf_NoDupNat_yk, setTmigrCpu_yw, setTmigrCpu_getTmigrCpu_fs, setTmigrCpu_getTmigrCpu_fo, setTmigrCpu_NoDupNat_yk, getLeaf_pk, getTmigrCpu_pk, c4, c5]; done) | grind [ValidTmigr, initTmigr, NoDupNat, removeNat, getLeaf, setLeaf, getTmigrCpu, setTmigrCpu, rejTmigr, getLeaf_mem, getLeaf_none, getLeaf_isNone, getTmigrCpu_mem, getTmigrCpu_none, getTmigrCpu_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setLeaf_len_le, setLeaf_len_eq, setTmigrCpu_len_le, setTmigrCpu_len_eq, NoDupNat_app, NoDupNat_cat, getLeaf_gs, getLeaf_gn, getTmigrCpu_gs, getTmigrCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gid_ap_id, NoDupNat_gid_setLeaf_id, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_setTmigrCpu_id, setLeaf_yw, setLeaf_getLeaf_fs, setLeaf_getLeaf_fo, setLeaf_NoDupNat_yk, setTmigrCpu_yw, setTmigrCpu_getTmigrCpu_fs, setTmigrCpu_getTmigrCpu_fo, setTmigrCpu_NoDupNat_yk, getLeaf_pk, getTmigrCpu_pk, c4, c5] | (simp [ValidTmigr, initTmigr, NoDupNat, removeNat, getLeaf, setLeaf, getTmigrCpu, setTmigrCpu, rejTmigr, getLeaf_mem, getLeaf_none, getLeaf_isNone, getTmigrCpu_mem, getTmigrCpu_none, getTmigrCpu_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setLeaf_len_le, setLeaf_len_eq, setTmigrCpu_len_le, setTmigrCpu_len_eq, NoDupNat_app, NoDupNat_cat, getLeaf_gs, getLeaf_gn, getTmigrCpu_gs, getTmigrCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gid_ap_id, NoDupNat_gid_setLeaf_id, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_setTmigrCpu_id, setLeaf_yw, setLeaf_getLeaf_fs, setLeaf_getLeaf_fo, setLeaf_NoDupNat_yk, setTmigrCpu_yw, setTmigrCpu_getTmigrCpu_fs, setTmigrCpu_getTmigrCpu_fo, setTmigrCpu_NoDupNat_yk, getLeaf_pk, getTmigrCpu_pk, c4, c5]; omega)
theorem reach_ok  (ops : List TmigrOp) : ValidTmigr (runTmigr (initTmigr ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runTmigr (initTmigr ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTmigr, initTmigr, NoDupNat, removeNat, getLeaf, setLeaf, getTmigrCpu, setTmigrCpu, rejTmigr, getLeaf_mem, getLeaf_none, getLeaf_isNone, getTmigrCpu_mem, getTmigrCpu_none, getTmigrCpu_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setLeaf_len_le, setLeaf_len_eq, setTmigrCpu_len_le, setTmigrCpu_len_eq, NoDupNat_app, NoDupNat_cat, getLeaf_gs, getLeaf_gn, getTmigrCpu_gs, getTmigrCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gid_ap_id, NoDupNat_gid_setLeaf_id, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_setTmigrCpu_id, setLeaf_yw, setLeaf_getLeaf_fs, setLeaf_getLeaf_fo, setLeaf_NoDupNat_yk, setTmigrCpu_yw, setTmigrCpu_getTmigrCpu_fs, setTmigrCpu_getTmigrCpu_fo, setTmigrCpu_NoDupNat_yk, getLeaf_pk, getTmigrCpu_pk, c4, c5]; done) | grind [ValidTmigr, initTmigr, NoDupNat, removeNat, getLeaf, setLeaf, getTmigrCpu, setTmigrCpu, rejTmigr, getLeaf_mem, getLeaf_none, getLeaf_isNone, getTmigrCpu_mem, getTmigrCpu_none, getTmigrCpu_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setLeaf_len_le, setLeaf_len_eq, setTmigrCpu_len_le, setTmigrCpu_len_eq, NoDupNat_app, NoDupNat_cat, getLeaf_gs, getLeaf_gn, getTmigrCpu_gs, getTmigrCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gid_ap_id, NoDupNat_gid_setLeaf_id, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_setTmigrCpu_id, setLeaf_yw, setLeaf_getLeaf_fs, setLeaf_getLeaf_fo, setLeaf_NoDupNat_yk, setTmigrCpu_yw, setTmigrCpu_getTmigrCpu_fs, setTmigrCpu_getTmigrCpu_fo, setTmigrCpu_NoDupNat_yk, getLeaf_pk, getTmigrCpu_pk, c4, c5] | (simp [ValidTmigr, initTmigr, NoDupNat, removeNat, getLeaf, setLeaf, getTmigrCpu, setTmigrCpu, rejTmigr, getLeaf_mem, getLeaf_none, getLeaf_isNone, getTmigrCpu_mem, getTmigrCpu_none, getTmigrCpu_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setLeaf_len_le, setLeaf_len_eq, setTmigrCpu_len_le, setTmigrCpu_len_eq, NoDupNat_app, NoDupNat_cat, getLeaf_gs, getLeaf_gn, getTmigrCpu_gs, getTmigrCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gid_ap_id, NoDupNat_gid_setLeaf_id, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_setTmigrCpu_id, setLeaf_yw, setLeaf_getLeaf_fs, setLeaf_getLeaf_fo, setLeaf_NoDupNat_yk, setTmigrCpu_yw, setTmigrCpu_getTmigrCpu_fs, setTmigrCpu_getTmigrCpu_fo, setTmigrCpu_NoDupNat_yk, getLeaf_pk, getTmigrCpu_pk, c4, c5]; omega))
  · (simp_all [NoDupNat, removeNat, getLeaf, setLeaf, getTmigrCpu, setTmigrCpu, initTmigr, rejTmigr, stepTmigr, runTmigr, ValidTmigr, tmigrWitness, getLeaf_mem, getLeaf_none, getLeaf_isNone, getTmigrCpu_mem, getTmigrCpu_none, getTmigrCpu_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setLeaf_len_le, setLeaf_len_eq, setTmigrCpu_len_le, setTmigrCpu_len_eq, NoDupNat_app, NoDupNat_cat, getLeaf_gs, getLeaf_gn, getTmigrCpu_gs, getTmigrCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gid_ap_id, NoDupNat_gid_setLeaf_id, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_setTmigrCpu_id, setLeaf_yw, setLeaf_getLeaf_fs, setLeaf_getLeaf_fo, setLeaf_NoDupNat_yk, setTmigrCpu_yw, setTmigrCpu_getTmigrCpu_fs, setTmigrCpu_getTmigrCpu_fo, setTmigrCpu_NoDupNat_yk, getLeaf_pk, getTmigrCpu_pk, c4, c5]; done)
  · (simp_all [NoDupNat, removeNat, getLeaf, setLeaf, getTmigrCpu, setTmigrCpu, initTmigr, rejTmigr, stepTmigr, runTmigr, ValidTmigr, tmigrWitness, getLeaf_mem, getLeaf_none, getLeaf_isNone, getTmigrCpu_mem, getTmigrCpu_none, getTmigrCpu_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setLeaf_len_le, setLeaf_len_eq, setTmigrCpu_len_le, setTmigrCpu_len_eq, NoDupNat_app, NoDupNat_cat, getLeaf_gs, getLeaf_gn, getTmigrCpu_gs, getTmigrCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gid_ap_id, NoDupNat_gid_setLeaf_id, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_setTmigrCpu_id, setLeaf_yw, setLeaf_getLeaf_fs, setLeaf_getLeaf_fo, setLeaf_NoDupNat_yk, setTmigrCpu_yw, setTmigrCpu_getTmigrCpu_fs, setTmigrCpu_getTmigrCpu_fo, setTmigrCpu_NoDupNat_yk, getLeaf_pk, getTmigrCpu_pk, c4, c5]; done)
  · ((try simp only [stepTmigr]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidTmigr, stepTmigr, NoDupNat, removeNat, getLeaf, setLeaf, getTmigrCpu, setTmigrCpu, rejTmigr, getLeaf_mem, getLeaf_none, getLeaf_isNone, getTmigrCpu_mem, getTmigrCpu_none, getTmigrCpu_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setLeaf_len_le, setLeaf_len_eq, setTmigrCpu_len_le, setTmigrCpu_len_eq, NoDupNat_app, NoDupNat_cat, getLeaf_gs, getLeaf_gn, getTmigrCpu_gs, getTmigrCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gid_ap_id, NoDupNat_gid_setLeaf_id, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_setTmigrCpu_id, setLeaf_yw, setLeaf_getLeaf_fs, setLeaf_getLeaf_fo, setLeaf_NoDupNat_yk, setTmigrCpu_yw, setTmigrCpu_getTmigrCpu_fs, setTmigrCpu_getTmigrCpu_fo, setTmigrCpu_NoDupNat_yk, getLeaf_pk, getTmigrCpu_pk, c4, c5])
  · rename_i h e d eg m n; exact c4 _ _ _ _ _ h e d eg m n
  · rename_i h m d; exact c5 _ _ h m d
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
