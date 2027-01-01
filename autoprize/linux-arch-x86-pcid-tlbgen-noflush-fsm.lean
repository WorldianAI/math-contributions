/-
  AutoPrize (autoprize.org), problem linux-arch-x86-pcid-tlbgen-noflush-fsm
  Accepted 2026-12-31, proof id 60105, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findMm_mem (k : Nat) (l : List MmCtx) (e : MmCtx) (h : findMm k l = some e) : e ∈ l ∧ e.mmId = k := by
  induction l <;> first | grind [findMm] | grind (splits := 20) [findMm, Option.isSome]
theorem findMm_none (k : Nat) (l : List MmCtx) (h : findMm k l = none) : ∀ e ∈ l, e.mmId ≠ k := by
  induction l <;> first | grind [findMm] | grind (splits := 20) [findMm, Option.isSome]
theorem findMm_isNone (k : Nat) (l : List MmCtx) (h : (findMm k l).isSome = false) : findMm k l = none := by
  induction l <;> first | grind [findMm, Option.isSome] | grind (splits := 20) [findMm, Option.isSome, Option.isSome]
theorem findMm_uniq (l : List MmCtx) (e : MmCtx) (hn : NoDupMmId l) (h : e ∈ l) : findMm e.mmId l = some e := by
  induction l <;> first | grind [findMm, NoDupMmId] | grind (splits := 20) [findMm, NoDupMmId, Option.isSome]
theorem updateMm_mem (k : Nat) (fn : MmCtx → MmCtx) (l : List MmCtx) (x : MmCtx) (h : x ∈ updateMm k fn l) : x ∈ l ∨ ∃ e, findMm k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findMm, updateMm] | grind (splits := 20) [findMm, updateMm, Option.isSome]
theorem updateMm_same (k : Nat) (fn : MmCtx → MmCtx) (l : List MmCtx) (hf : ∀ e, (fn e).mmId = e.mmId) : findMm k (updateMm k fn l) = (findMm k l).map fn := by
  induction l <;> first | grind [findMm, updateMm] | grind (splits := 20) [findMm, updateMm, Option.isSome]
theorem updateMm_other (k j : Nat) (fn : MmCtx → MmCtx) (l : List MmCtx) (hf : ∀ e, (fn e).mmId = e.mmId) (h : j ≠ k) : findMm j (updateMm k fn l) = findMm j l := by
  induction l <;> first | grind [findMm, updateMm] | grind (splits := 20) [findMm, updateMm, Option.isSome]
theorem updateMm_memk (k : Nat) (fn : MmCtx → MmCtx) (l : List MmCtx) (x : MmCtx) (hf : ∀ e, (fn e).mmId = e.mmId) (hn : NoDupMmId l) (h : x ∈ updateMm k fn l) : (x ∈ l ∧ x.mmId ≠ k) ∨ ∃ e, findMm k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findMm, updateMm, NoDupMmId, updateMm_mem, findMm_mem] | grind (splits := 20) [findMm, updateMm, NoDupMmId, updateMm_mem, findMm_mem, Option.isSome]
theorem findSlotByAsid_mem (k : Nat) (l : List PcidSlot) (e : PcidSlot) (h : findSlotByAsid k l = some e) : e ∈ l ∧ e.asid = k := by
  induction l <;> first | grind [findSlotByAsid] | grind (splits := 20) [findSlotByAsid, Option.isSome]
theorem findSlotByAsid_none (k : Nat) (l : List PcidSlot) (h : findSlotByAsid k l = none) : ∀ e ∈ l, e.asid ≠ k := by
  induction l <;> first | grind [findSlotByAsid] | grind (splits := 20) [findSlotByAsid, Option.isSome]
theorem findSlotByAsid_isNone (k : Nat) (l : List PcidSlot) (h : (findSlotByAsid k l).isSome = false) : findSlotByAsid k l = none := by
  induction l <;> first | grind [findSlotByAsid, Option.isSome] | grind (splits := 20) [findSlotByAsid, Option.isSome, Option.isSome]
theorem findSlotByAsid_uniq (l : List PcidSlot) (e : PcidSlot) (hn : NoDupAsid l) (h : e ∈ l) : findSlotByAsid e.asid l = some e := by
  induction l <;> first | grind [findSlotByAsid, NoDupAsid] | grind (splits := 20) [findSlotByAsid, NoDupAsid, Option.isSome]
theorem updateSlotByAsid_mem (k : Nat) (fn : PcidSlot → PcidSlot) (l : List PcidSlot) (x : PcidSlot) (h : x ∈ updateSlotByAsid k fn l) : x ∈ l ∨ ∃ e, findSlotByAsid k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findSlotByAsid, updateSlotByAsid] | grind (splits := 20) [findSlotByAsid, updateSlotByAsid, Option.isSome]
theorem updateSlotByAsid_same (k : Nat) (fn : PcidSlot → PcidSlot) (l : List PcidSlot) (hf : ∀ e, (fn e).asid = e.asid) : findSlotByAsid k (updateSlotByAsid k fn l) = (findSlotByAsid k l).map fn := by
  induction l <;> first | grind [findSlotByAsid, updateSlotByAsid] | grind (splits := 20) [findSlotByAsid, updateSlotByAsid, Option.isSome]
theorem updateSlotByAsid_other (k j : Nat) (fn : PcidSlot → PcidSlot) (l : List PcidSlot) (hf : ∀ e, (fn e).asid = e.asid) (h : j ≠ k) : findSlotByAsid j (updateSlotByAsid k fn l) = findSlotByAsid j l := by
  induction l <;> first | grind [findSlotByAsid, updateSlotByAsid] | grind (splits := 20) [findSlotByAsid, updateSlotByAsid, Option.isSome]
theorem updateSlotByAsid_memk (k : Nat) (fn : PcidSlot → PcidSlot) (l : List PcidSlot) (x : PcidSlot) (hf : ∀ e, (fn e).asid = e.asid) (hn : NoDupAsid l) (h : x ∈ updateSlotByAsid k fn l) : (x ∈ l ∧ x.asid ≠ k) ∨ ∃ e, findSlotByAsid k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findSlotByAsid, updateSlotByAsid, NoDupAsid, updateSlotByAsid_mem, findSlotByAsid_mem] | grind (splits := 20) [findSlotByAsid, updateSlotByAsid, NoDupAsid, updateSlotByAsid_mem, findSlotByAsid_mem, Option.isSome]
theorem updateMm_length (k : Nat) (fn : MmCtx → MmCtx) (l : List MmCtx) : (updateMm k fn l).length = l.length := by
  induction l <;> first | grind [updateMm] | grind (splits := 20) [updateMm, Option.isSome]
theorem NoDupMmId_updateMm (k : Nat) (fn : MmCtx → MmCtx) (l : List MmCtx) (hf : ∀ e, (fn e).mmId = e.mmId) (h : NoDupMmId l) : NoDupMmId (updateMm k fn l) := by
  induction l <;> first | grind [updateMm, NoDupMmId, findMm_mem, updateMm_mem] | grind (splits := 20) [updateMm, NoDupMmId, findMm_mem, updateMm_mem, Option.isSome]
theorem updateSlotByAsid_length (k : Nat) (fn : PcidSlot → PcidSlot) (l : List PcidSlot) : (updateSlotByAsid k fn l).length = l.length := by
  induction l <;> first | grind [updateSlotByAsid] | grind (splits := 20) [updateSlotByAsid, Option.isSome]
theorem NoDupAsid_updateSlotByAsid (k : Nat) (fn : PcidSlot → PcidSlot) (l : List PcidSlot) (hf : ∀ e, (fn e).asid = e.asid) (h : NoDupAsid l) : NoDupAsid (updateSlotByAsid k fn l) := by
  induction l <;> first | grind [updateSlotByAsid, NoDupAsid, findSlotByAsid_mem, updateSlotByAsid_mem] | grind (splits := 20) [updateSlotByAsid, NoDupAsid, findSlotByAsid_mem, updateSlotByAsid_mem, Option.isSome]
theorem NoDupAsid_append (l : List PcidSlot) (a : PcidSlot) (h : NoDupAsid l) (h2 : ∀ x ∈ l, x.asid ≠ a.asid) : NoDupAsid (l ++ [a]) := by
  induction l <;> first | grind [NoDupAsid] | grind (splits := 20) [NoDupAsid, Option.isSome]
theorem NoDupMmId_append (l : List MmCtx) (a : MmCtx) (h : NoDupMmId l) (h2 : ∀ x ∈ l, x.mmId ≠ a.mmId) : NoDupMmId (l ++ [a]) := by
  induction l <;> first | grind [NoDupMmId] | grind (splits := 20) [NoDupMmId, Option.isSome]
theorem NoDupAsid_cat_asid (l m : List PcidSlot) : NoDupAsid (l ++ m) ↔ NoDupAsid l ∧ NoDupAsid m ∧ ∀ x ∈ l, ∀ y ∈ m, x.asid ≠ y.asid := by
  induction l <;> first | grind [NoDupAsid] | grind (splits := 20) [NoDupAsid, Option.isSome]
theorem NoDupMmId_cat_mmId (l m : List MmCtx) : NoDupMmId (l ++ m) ↔ NoDupMmId l ∧ NoDupMmId m ∧ ∀ x ∈ l, ∀ y ∈ m, x.mmId ≠ y.mmId := by
  induction l <;> first | grind [NoDupMmId] | grind (splits := 20) [NoDupMmId, Option.isSome]
theorem findMm_gs (mid : Nat) (l : List MmCtx) (x : MmCtx) (h : findMm mid l = some x) : x ∈ l ∧ (x.mmId == mid) := by
  induction l <;> first | grind [findMm] | grind (splits := 20) [findMm, Option.isSome]
theorem findMm_gn (mid : Nat) (l : List MmCtx) (h : findMm mid l = none) : ∀ x ∈ l, ¬(x.mmId == mid) := by
  induction l <;> first | grind [findMm] | grind (splits := 20) [findMm, Option.isSome]
theorem findSlotByAsid_gs (a : Nat) (l : List PcidSlot) (x : PcidSlot) (h : findSlotByAsid a l = some x) : x ∈ l ∧ (x.asid == a) := by
  induction l <;> first | grind [findSlotByAsid] | grind (splits := 20) [findSlotByAsid, Option.isSome]
theorem findSlotByAsid_gn (a : Nat) (l : List PcidSlot) (h : findSlotByAsid a l = none) : ∀ x ∈ l, ¬(x.asid == a) := by
  induction l <;> first | grind [findSlotByAsid] | grind (splits := 20) [findSlotByAsid, Option.isSome]
theorem findSlotByMm_gs (mid : Nat) (l : List PcidSlot) (x : PcidSlot) (h : findSlotByMm mid l = some x) : x ∈ l ∧ (x.mmId == mid && 0 < mid) := by
  induction l <;> first | grind [findSlotByMm] | grind (splits := 20) [findSlotByMm, Option.isSome]
theorem findSlotByMm_gn (mid : Nat) (l : List PcidSlot) (h : findSlotByMm mid l = none) : ∀ x ∈ l, ¬(x.mmId == mid && 0 < mid) := by
  induction l <;> first | grind [findSlotByMm] | grind (splits := 20) [findSlotByMm, Option.isSome]
theorem NoDupAsid_n_hh (l : List PcidSlot) : (NoDupAsid l) ↔ (l.map (·.asid)).Nodup := by
  induction l with
  | nil => simp [NoDupAsid]
  | cons a0 t ih => simp only [NoDupAsid, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupMmId_n_hh (l : List MmCtx) : (NoDupMmId l) ↔ (l.map (·.mmId)).Nodup := by
  induction l with
  | nil => simp [NoDupMmId]
  | cons a0 t ih => simp only [NoDupMmId, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupAsid_ap_id (a : PcidSlot) (l : List PcidSlot) (h : NoDupAsid l) (h2 : ∀ x ∈ l, x.asid ≠ a.asid) : NoDupAsid (l ++ [a]) := by
  rw [NoDupAsid_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateSlotByAsid_asid_s_hh (a : Nat) (f : PcidSlot → PcidSlot) (l : List PcidSlot) (hf_f : ∀ x, (f x).asid = x.asid) : ((updateSlotByAsid a f l).map (·.asid)).Sublist (l.map (·.asid)) := by
  induction l with
  | nil => simp [updateSlotByAsid]
  | cons a0 t ih =>
    simp only [updateSlotByAsid, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupAsid_updateSlotByAsid_id (a : Nat) (f : PcidSlot → PcidSlot) (l : List PcidSlot) (hf_f : ∀ x, (f x).asid = x.asid) (h : NoDupAsid l) : NoDupAsid (updateSlotByAsid a f l) := by
  rw [NoDupAsid_n_hh] at h ⊢; exact h.sublist (updateSlotByAsid_asid_s_hh a f l hf_f)
theorem NoDupMmId_ap_id (a : MmCtx) (l : List MmCtx) (h : NoDupMmId l) (h2 : ∀ x ∈ l, x.mmId ≠ a.mmId) : NoDupMmId (l ++ [a]) := by
  rw [NoDupMmId_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateMm_mmId_s_hh (mid : Nat) (f : MmCtx → MmCtx) (l : List MmCtx) (hf_f : ∀ x, (f x).mmId = x.mmId) : ((updateMm mid f l).map (·.mmId)).Sublist (l.map (·.mmId)) := by
  induction l with
  | nil => simp [updateMm]
  | cons a0 t ih =>
    simp only [updateMm, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupMmId_updateMm_id (mid : Nat) (f : MmCtx → MmCtx) (l : List MmCtx) (hf_f : ∀ x, (f x).mmId = x.mmId) (h : NoDupMmId l) : NoDupMmId (updateMm mid f l) := by
  rw [NoDupMmId_n_hh] at h ⊢; exact h.sublist (updateMm_mmId_s_hh mid f l hf_f)
theorem updateSlotByAsid_mmId_s_hh (a : Nat) (f : PcidSlot → PcidSlot) (l : List PcidSlot) (hf_f : ∀ x, (f x).mmId = x.mmId) : ((updateSlotByAsid a f l).map (·.mmId)).Sublist (l.map (·.mmId)) := by
  induction l with
  | nil => simp [updateSlotByAsid]
  | cons a0 t ih =>
    simp only [updateSlotByAsid, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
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
theorem NoDupAsid_PcidSlot_asid_uq_hh (l : List PcidSlot) (hn : NoDupAsid l) (x y : PcidSlot) (hx : x ∈ l) (hy : y ∈ l) (e : x.asid = y.asid) : x = y := by
  rw [NoDupAsid_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupMmId_MmCtx_mmId_uq_hh (l : List MmCtx) (hn : NoDupMmId l) (x y : MmCtx) (hx : x ∈ l) (hy : y ∈ l) (e : x.mmId = y.mmId) : x = y := by
  rw [NoDupMmId_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updateMm_yw (mid0 : Nat) (f0 : MmCtx → MmCtx) (l : List MmCtx) (x : MmCtx) (h : x ∈ updateMm mid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.mmId = mid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateMm] at h
  | cons a0 t ih => simp only [updateMm] at h; grind
theorem updateMm_yz_hh (mid0 : Nat) (f0 : MmCtx → MmCtx) (l : List MmCtx) (h : ∀ y ∈ l, y.mmId ≠ mid0) : updateMm mid0 f0 l = l := by
  induction l with
  | nil => simp [updateMm]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateMm, *]
theorem updateMm_mmId_yk_hh (mid0 : Nat) (f0 : MmCtx → MmCtx) (l : List MmCtx) (hf : ∀ y, (f0 y).mmId = y.mmId) (hn : (l.map (·.mmId)).Nodup) (x : MmCtx) (h : x ∈ updateMm mid0 f0 l) : (x ∈ l ∧ x.mmId ≠ mid0) ∨ ∃ y ∈ l, y.mmId = mid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateMm] at h
  | cons a0 t ih => have hz := updateMm_yz_hh mid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateMm] at h; grind
theorem updateMm_findMm_fs (mid0 : Nat) (f0 : MmCtx → MmCtx) (l : List MmCtx) (hf : ∀ y, (f0 y).mmId = y.mmId) : findMm mid0 (updateMm mid0 f0 l) = (findMm mid0 l).map f0 := by
  induction l with
  | nil => simp [updateMm, findMm]
  | cons a0 t ih => by_cases c : a0.mmId = mid0 <;> simp [updateMm, findMm, c, hf, ih]
theorem updateMm_findMm_fo (mid0 : Nat) (f0 : MmCtx → MmCtx) (l : List MmCtx) (j : Nat) (hf : ∀ y, (f0 y).mmId = y.mmId) (hj : j ≠ mid0) : findMm j (updateMm mid0 f0 l) = findMm j l := by
  induction l with
  | nil => simp [updateMm, findMm]
  | cons a0 t ih => by_cases c : a0.mmId = mid0 <;> by_cases c2 : a0.mmId = j <;> first | (simp [updateMm, findMm, c, c2, hf, ih]; done) | (simp [updateMm, findMm, c, c2, hf, ih] <;> simp_all; done) | grind [updateMm, findMm]
theorem updateMm_NoDupMmId_yi_hh (mid0 : Nat) (f0 : MmCtx → MmCtx) (l : List MmCtx) (y : MmCtx) (hn : NoDupMmId l) (h : y ∈ l) : (y ∈ updateMm mid0 f0 l ∧ y.mmId ≠ mid0) ∨ (f0 y ∈ updateMm mid0 f0 l ∧ y.mmId = mid0) := by
  rw [NoDupMmId_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateMm_yz_hh mid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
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
grind_pattern updateMm_NoDupMmId_yi_hh => updateMm mid0 f0 l, y ∈ l
theorem updateMm_NoDupMmId_ye_hh (mid0 : Nat) (f0 : MmCtx → MmCtx) (l : List MmCtx) (e x : MmCtx) (hf : ∀ y, (f0 y).mmId = y.mmId) (hn : NoDupMmId l) (hm : e ∈ l) (hk : e.mmId = mid0) (h : x ∈ updateMm mid0 f0 l) : (x ∈ l ∧ x.mmId ≠ mid0) ∨ x = f0 e := by
  have q := hn; rw [NoDupMmId_n_hh] at q
  rcases updateMm_mmId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupMmId_MmCtx_mmId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateMm_NoDupMmId_ye_hh => x ∈ updateMm mid0 f0 l, e ∈ l
theorem updateMm_NoDupMmId_yk (mid0 : Nat) (f0 : MmCtx → MmCtx) (l : List MmCtx) (hf : ∀ y, (f0 y).mmId = y.mmId) (hn : NoDupMmId l) (x : MmCtx) (h : x ∈ updateMm mid0 f0 l) : (x ∈ l ∧ x.mmId ≠ mid0) ∨ ∃ y ∈ l, y.mmId = mid0 ∧ x = f0 y := by
  rw [NoDupMmId_n_hh] at hn; exact updateMm_mmId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem updateSlotByAsid_yw (a0 : Nat) (f0 : PcidSlot → PcidSlot) (l : List PcidSlot) (x : PcidSlot) (h : x ∈ updateSlotByAsid a0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.asid = a0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateSlotByAsid] at h
  | cons a0 t ih => simp only [updateSlotByAsid] at h; grind
theorem updateSlotByAsid_yz_hh (a0 : Nat) (f0 : PcidSlot → PcidSlot) (l : List PcidSlot) (h : ∀ y ∈ l, y.asid ≠ a0) : updateSlotByAsid a0 f0 l = l := by
  induction l with
  | nil => simp [updateSlotByAsid]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateSlotByAsid, *]
theorem findMm_pk_hh (mid0 : Nat) (l : List MmCtx) (e : MmCtx) (h : findMm mid0 l = some e) : e ∈ l ∧ (e.mmId == mid0) := by
  induction l generalizing e with
  | nil => simp [findMm] at h
  | cons a0 t ih => first | grind [findMm] | (simp only [findMm] at h; (repeat' split at h) <;> grind)
grind_pattern findMm_pk_hh => findMm mid0 l, some e
theorem findMm_pk (mid0 : Nat) (l : List MmCtx) (e : MmCtx) (h : findMm mid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findMm] at h
  | cons a0 t ih => first | grind [findMm] | (simp only [findMm] at h; (repeat' split at h) <;> grind)
theorem findSlotByAsid_pk_hh (a0 : Nat) (l : List PcidSlot) (e : PcidSlot) (h : findSlotByAsid a0 l = some e) : e ∈ l ∧ (e.asid == a0) := by
  induction l generalizing e with
  | nil => simp [findSlotByAsid] at h
  | cons a0 t ih => first | grind [findSlotByAsid] | (simp only [findSlotByAsid] at h; (repeat' split at h) <;> grind)
grind_pattern findSlotByAsid_pk_hh => findSlotByAsid a0 l, some e
theorem findSlotByAsid_pk (a0 : Nat) (l : List PcidSlot) (e : PcidSlot) (h : findSlotByAsid a0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findSlotByAsid] at h
  | cons a0 t ih => first | grind [findSlotByAsid] | (simp only [findSlotByAsid] at h; (repeat' split at h) <;> grind)
theorem findSlotByMm_pk_hh (mid0 : Nat) (l : List PcidSlot) (e : PcidSlot) (h : findSlotByMm mid0 l = some e) : e ∈ l ∧ (e.mmId == mid0 && 0 < mid0) := by
  induction l generalizing e with
  | nil => simp [findSlotByMm] at h
  | cons a0 t ih => first | grind [findSlotByMm] | (simp only [findSlotByMm] at h; (repeat' split at h) <;> grind)
grind_pattern findSlotByMm_pk_hh => findSlotByMm mid0 l, some e
theorem findSlotByMm_pk (mid0 : Nat) (l : List PcidSlot) (e : PcidSlot) (h : findSlotByMm mid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findSlotByMm] at h
  | cons a0 t ih => first | grind [findSlotByMm] | (simp only [findSlotByMm] at h; (repeat' split at h) <;> grind)
theorem NoDupAsid_pw_hh (l : List PcidSlot) : NoDupAsid l ↔ l.Pairwise (fun uu vv => uu.asid ≠ vv.asid) := by
  induction l with
  | nil => simp [NoDupAsid]
  | cons a t ih => first | (simp only [NoDupAsid, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupAsid]
    | cons c u =>
      simp only [NoDupAsid] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupAsid_sl_hh (l m : List PcidSlot) (h : m.Sublist l) (h2 : NoDupAsid l) : NoDupAsid m := by
  rw [NoDupAsid_pw_hh] at *; exact h2.sublist h
theorem NoDupAsid_tail_sq (l : List PcidSlot) (h : NoDupAsid l) : NoDupAsid l.tail := NoDupAsid_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupAsid_dropLast_sq (l : List PcidSlot) (h : NoDupAsid l) : NoDupAsid l.dropLast := NoDupAsid_sl_hh _ _ (List.dropLast_sublist _) h
theorem NoDupMmId_pw_hh (l : List MmCtx) : NoDupMmId l ↔ l.Pairwise (fun uu vv => uu.mmId ≠ vv.mmId) := by
  induction l with
  | nil => simp [NoDupMmId]
  | cons a t ih => first | (simp only [NoDupMmId, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupMmId]
    | cons c u =>
      simp only [NoDupMmId] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupMmId_sl_hh (l m : List MmCtx) (h : m.Sublist l) (h2 : NoDupMmId l) : NoDupMmId m := by
  rw [NoDupMmId_pw_hh] at *; exact h2.sublist h
theorem NoDupMmId_tail_sq (l : List MmCtx) (h : NoDupMmId l) : NoDupMmId l.tail := NoDupMmId_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupMmId_dropLast_sq (l : List MmCtx) (h : NoDupMmId l) : NoDupMmId l.dropLast := NoDupMmId_sl_hh _ _ (List.dropLast_sublist _) h
theorem um (a : Nat) (f : PcidSlot → PcidSlot) (l : List PcidSlot) (x : PcidSlot) (h : x ∈ updateSlotByAsid a f l) : (∃ y ∈ l, y.asid = a ∧ x = f y) ∨ x ∈ l := by
  induction l with
  | nil => simp [updateSlotByAsid] at h
  | cons b t ih =>
    simp only [updateSlotByAsid] at h; split at h
    · rename_i c; rcases List.mem_cons.1 h with h | h
      · exact Or.inl ⟨b, by simp, by simpa using c, h⟩
      · exact Or.inr (by simp [h])
    · rcases List.mem_cons.1 h with h | h
      · exact Or.inr (by simp [h])
      · rcases ih h with ⟨y, h1, h2⟩ | h
        · exact Or.inl ⟨y, by simp [h1], h2⟩
        · exact Or.inr (by simp [h])
theorem nb (a g : Nat) (l : List PcidSlot) (h : NoDupBoundMm l) : NoDupBoundMm (updateSlotByAsid a (fun x => { x with ctxGen := g }) l) := by
  induction l with
  | nil => exact h
  | cons b t ih =>
    simp only [updateSlotByAsid]; split
    · exact h
    · refine ⟨fun p x hx => ?_, ih h.2⟩
      rcases um _ _ _ _ hx with ⟨y, h1, _, h3⟩ | hx
      · rw [h3]; exact h.1 p y h1
      · exact h.1 p x hx
theorem ns (m : Nat) (l : List PcidSlot) (hm : 0 < m) (h : findSlotByMm m l = none) : ∀ x ∈ l, x.mmId ≠ m := by
  induction l with
  | nil => simp
  | cons b t ih =>
    simp only [findSlotByMm] at h; split at h
    · simp at h
    · rename_i c; simp at c; intro x hx; rcases List.mem_cons.1 hx with rfl | hx
      · intro e; have := c e; omega
      · exact ih h x hx
theorem nc (a g m : Nat) (l : List PcidSlot) (h : NoDupBoundMm l) (hn : ∀ x ∈ l, x.mmId ≠ m) : NoDupBoundMm (updateSlotByAsid a (fun x => { x with mmId := m, ctxGen := g }) l) := by
  induction l with
  | nil => exact h
  | cons b t ih =>
    simp only [updateSlotByAsid]; split
    · exact ⟨fun _ x hx => (hn x (by simp [hx])).symm, h.2⟩
    · refine ⟨fun p x hx => ?_, ih h.2 (fun x hx => hn x (by simp [hx]))⟩
      rcases um _ _ _ _ hx with ⟨y, h1, _, h3⟩ | hx
      · rw [h3]; exact hn b (by simp)
      · exact h.1 p x hx
theorem mp (k : Nat) (l : List MmCtx) (e : MmCtx) (h : findMm k l = some e) : e ∈ l ∧ e.mmId = k := by
  induction l with
  | nil => simp [findMm] at h
  | cons a t ih => simp only [findMm] at h; split at h <;> grind
theorem ne (s : X86TlbState) (m g : Nat) (e : MmCtx) (hv : ValidX86Tlb s) (he : findMm m s.mms = some e) (h : findSlotByMm m s.slots = none) : NoDupBoundMm (updateSlotByAsid s.nextVictim (fun x => { x with mmId := m, ctxGen := g }) s.slots) := by
  have q := mp _ _ _ he
  have := (hv.2.2.2.2.2.2.2.1 e q.1).1
  exact nc _ _ _ _ hv.2.2.2.2.2.2.1 (ns _ _ (by omega) h)
theorem ph (n : Nat) : ∀ l : List Nat, l.Nodup → (∀ x ∈ l, x < n) → l.length ≤ n := by
  induction n with
  | zero => intro l _ h; cases l with | nil => simp | cons a t => have := h a (by simp); omega
  | succ n ih =>
    intro l hu h
    have := ih (l.erase n) (hu.erase n) (fun x hx => by
      have q := (List.Nodup.mem_erase_iff hu).1 hx
      have := h x q.2; have := q.1; omega)
    rw [List.length_erase] at this; split at this <;> omega
theorem nd (l : List PcidSlot) (h : NoDupAsid l) : (l.map (·.asid)).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons]; refine ⟨fun m => ?_, ih h.2⟩
    obtain ⟨y, h1, h2⟩ := List.mem_map.1 m; exact h.1 y h1 h2.symm
theorem fz (a : Nat) (l : List PcidSlot) (h : findSlotByAsid a l = none) : a ∉ l.map (·.asid) := by
  induction l with
  | nil => simp
  | cons b t ih =>
    simp only [findSlotByAsid] at h; split at h
    · simp at h
    · rename_i c; simp at c; rw [List.map_cons, List.mem_cons]; rintro (e | e)
      · exact c e.symm
      · exact ih h e
theorem ex (s : X86TlbState) (hv : ValidX86Tlb s) : ∃ w, findSlotByAsid s.nextVictim s.slots = some w := by
  cases q : findSlotByAsid s.nextVictim s.slots with
  | some w => exact ⟨w, rfl⟩
  | none =>
    have := ph s.nrAsids (s.nextVictim :: s.slots.map (·.asid)) (List.nodup_cons.2 ⟨fz _ _ q, nd _ hv.2.2.2.2.1⟩) (fun x hx => by
      rcases List.mem_cons.1 hx with hx | hx
      · rw [hx]; exact hv.2.1
      · obtain ⟨y, h1, h2⟩ := List.mem_map.1 hx; rw [← h2]; exact (hv.2.2.2.2.2.2.2.2.1 y h1).1)
    have := hv.2.2.1; simp at *; omega
theorem fu (a : Nat) (f : PcidSlot → PcidSlot) (hf : ∀ x, (f x).asid = x.asid) (l : List PcidSlot) : findSlotByAsid a (updateSlotByAsid a f l) = (findSlotByAsid a l).map f := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    simp only [updateSlotByAsid, findSlotByAsid]; split
    · rename_i c; simp only [findSlotByAsid, hf, c, if_true, Option.map_some]
    · rename_i c; simp only [findSlotByAsid, c, Bool.false_eq_true, if_false, ih]
theorem ee (s : X86TlbState) (m g : Nat) (hv : ValidX86Tlb s) : ∃ sl, findSlotByAsid s.nextVictim (updateSlotByAsid s.nextVictim (fun x => { x with mmId := m, ctxGen := g }) s.slots) = some sl ∧ sl.mmId = m ∧ sl.ctxGen = g := by
  obtain ⟨w, h⟩ := ex s hv
  refine ⟨{ w with mmId := m, ctxGen := g }, ?_, rfl, rfl⟩
  rw [fu _ (fun x => { x with mmId := m, ctxGen := g }) (fun _ => rfl), h]; rfl
theorem mo (s : X86TlbState) (hv : ValidX86Tlb s) (a : Nat) : a % s.nrAsids < s.nrAsids := Nat.mod_lt _ hv.1
--nohint um
--nohint ns
--nohint nc
--nohint ph
--nohint nd
--nohint fz
theorem na (l : List PcidSlot) (h : NoDupAsid l) (x y : PcidSlot) (hx : x ∈ l) (hy : y ∈ l) (e : x.asid = y.asid) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih => rcases List.mem_cons.1 hx with p | p <;> rcases List.mem_cons.1 hy with q | q
                   · rw [p, q]
                   · subst p; exact absurd e (h.1 y q)
                   · subst q; exact absurd e.symm (h.1 x p)
                   · exact ih h.2 p q
theorem sm (m : Nat) (l : List PcidSlot) (c : PcidSlot) (h : findSlotByMm m l = some c) : c ∈ l ∧ c.mmId = m ∧ 0 < m := by
  induction l with
  | nil => simp [findSlotByMm] at h
  | cons a t ih => simp only [findSlotByMm] at h; split at h
                   · cases h; rename_i d; simp at d; simp [d]
                   · have := ih h; simp [this]
theorem m1 (n : Nat) : (mkMms n).length = n ∧ NoDupMmId (mkMms n) ∧ ∀ x ∈ mkMms n, 0 < x.mmId ∧ x.mmId ≤ n ∧ 1 ≤ x.tlbGen := by
  have ap : ∀ (l : List MmCtx) (a : MmCtx), NoDupMmId l → (∀ x ∈ l, x.mmId ≠ a.mmId) → NoDupMmId (l ++ [a]) := by
    intro l a; induction l with
    | nil => intro _ _; simp [NoDupMmId]
    | cons b t ih => intro h g; refine ⟨fun x hx => ?_, ih h.2 (fun x hx => g x (by simp [hx]))⟩; rcases List.mem_append.1 hx with q | q
                     · exact h.1 x q
                     · rw [List.mem_singleton.1 q]; exact g b (by simp)
  induction n with
  | zero => simp [mkMms, NoDupMmId]
  | succ n ih => refine ⟨by simp [mkMms, ih.1], ap _ _ ih.2.1 (fun x hx => by have := ih.2.2 x hx; simp only; omega), fun x hx => ?_⟩
                 rcases List.mem_append.1 hx with q | q
                 · have := ih.2.2 x q; omega
                 · rw [List.mem_singleton.1 q]; simp
theorem m2 (n : Nat) : (mkPcidSlots n).length = n ∧ NoDupAsid (mkPcidSlots n) ∧ ∀ x ∈ mkPcidSlots n, x.asid < n ∧ x.mmId = 0 ∧ x.ctxGen = 0 := by
  have ap : ∀ (l : List PcidSlot) (a : PcidSlot), NoDupAsid l → (∀ x ∈ l, x.asid ≠ a.asid) → NoDupAsid (l ++ [a]) := by
    intro l a; induction l with
    | nil => intro _ _; simp [NoDupAsid]
    | cons b t ih => intro h g; refine ⟨fun x hx => ?_, ih h.2 (fun x hx => g x (by simp [hx]))⟩; rcases List.mem_append.1 hx with q | q
                     · exact h.1 x q
                     · rw [List.mem_singleton.1 q]; exact g b (by simp)
  induction n with
  | zero => simp [mkPcidSlots, NoDupAsid]
  | succ n ih => refine ⟨by simp [mkPcidSlots, ih.1], ap _ _ ih.2.1 (fun x hx => by have := ih.2.2 x hx; simp only; omega), fun x hx => ?_⟩
                 rcases List.mem_append.1 hx with q | q
                 · have := ih.2.2 x q; exact ⟨by omega, this.2⟩
                 · rw [List.mem_singleton.1 q]; simp
theorem m3 (l : List PcidSlot) (h : ∀ x ∈ l, x.mmId = 0) : NoDupBoundMm l := by
  induction l with
  | nil => trivial
  | cons a t ih => exact ⟨fun z => absurd (h a (by simp)) z, ih (fun x hx => h x (by simp [hx]))⟩
theorem iv (a b : Nat) : ValidX86Tlb (initX86Tlb a b) := by
  have g : ∀ p q, 0 < p → 0 < q → ValidX86Tlb { nrAsids := p, nextVictim := 0, loadedAsid := 0, loadedMm := 0, isLazy := true, mms := mkMms q, slots := mkPcidSlots p, totalSwitches := 0, noflushHits := 0, switchFlushes := 0, bumpFlushes := 0, evictions := 0, rejectCount := 0 } := by
    intro p q hp hq; have A := m1 q; have B := m2 p
    refine ⟨hp, hp, B.1, by simp only [A.1]; exact hq, B.2.1, A.2.1, m3 _ (fun x hx => (B.2.2 x hx).2.1), fun m hm => ⟨(A.2.2 m hm).1, (A.2.2 m hm).2.2⟩, fun x hx => ?_, (fun z => by cases z), rfl⟩
    have := B.2.2 x hx; exact ⟨this.1, fun _ => this.2.2, fun z => absurd this.2.1 z⟩
  unfold initX86Tlb; apply g
  · split <;> simp_all <;> omega
  · split <;> simp_all <;> omega
--nohint na
--nohint sm
--nohint m1
--nohint m2
--nohint m3
--nohint iv

set_option maxHeartbeats 0 in
theorem step_ok (s : X86TlbState) (op : TlbOp) (h : ValidX86Tlb s) : ValidX86Tlb (stepX86Tlb s op) := by
  have hv0 := h
  simp only [ValidX86Tlb] at h
  cases op <;> (try simp only [stepX86Tlb]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidX86Tlb]); (repeat' apply And.intro)))
  · omega
  · omega
  · omega
  · omega
  · grind [findMm, findSlotByMm, NoDupAsid, findMm_mem, findMm_none, findMm_isNone, NoDupAsid_append, NoDupAsid_cat_asid, findMm_gs, findMm_gn, findSlotByMm_gs, findSlotByMm_gn, NoDupAsid_ap_id, findMm_pk, findSlotByMm_pk, NoDupAsid_tail_sq, NoDupAsid_dropLast_sq, mp]
  · grind [findMm, findSlotByMm, NoDupMmId, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, NoDupMmId_append, NoDupMmId_cat_mmId, findMm_gs, findMm_gn, findSlotByMm_gs, findSlotByMm_gn, NoDupMmId_ap_id, findMm_pk, findSlotByMm_pk, NoDupMmId_tail_sq, NoDupMmId_dropLast_sq, mp]
  · grind [findMm, findSlotByMm, NoDupBoundMm, findMm_mem, findMm_none, findMm_isNone, findMm_gs, findMm_gn, findSlotByMm_gs, findSlotByMm_gn, findMm_pk, findSlotByMm_pk, mp]
  · grind [findMm, findSlotByMm, findMm_mem, findMm_none, findMm_isNone, findMm_gs, findMm_gn, findSlotByMm_gs, findSlotByMm_gn, findMm_pk, findSlotByMm_pk, mp]
  · grind [findMm, findSlotByMm, findMm_mem, findMm_none, findMm_isNone, findMm_gs, findMm_gn, findSlotByMm_gs, findSlotByMm_gn, findMm_pk, findSlotByMm_pk, mp]
  · grind [findMm, findSlotByAsid, findSlotByMm, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, updateMm_mem, updateMm_same, updateMm_other, updateMm_memk, findSlotByAsid_mem, findSlotByAsid_none, findSlotByAsid_isNone, findSlotByAsid_uniq, updateSlotByAsid_mem, updateSlotByAsid_same, updateSlotByAsid_other, updateSlotByAsid_memk, findMm_gs, findMm_gn, findSlotByAsid_gs, findSlotByAsid_gn, findSlotByMm_gs, findSlotByMm_gn, updateMm_findMm_fs, updateMm_findMm_fo, findMm_pk, findSlotByAsid_pk, findSlotByMm_pk, mp, ex, fu]
  · omega
  · omega
  · omega
  · grind [findMm, findSlotByMm, updateSlotByAsid, findMm_mem, findMm_none, findMm_isNone, updateSlotByAsid_length, findMm_gs, findMm_gn, findSlotByMm_gs, findSlotByMm_gn, updateSlotByAsid_yw, findMm_pk, findSlotByMm_pk, mp]
  · omega
  · grind [findMm, findSlotByMm, updateSlotByAsid, NoDupAsid, findMm_mem, findMm_none, findMm_isNone, updateSlotByAsid_length, NoDupAsid_updateSlotByAsid, NoDupAsid_append, NoDupAsid_cat_asid, findMm_gs, findMm_gn, findSlotByMm_gs, findSlotByMm_gn, NoDupAsid_ap_id, NoDupAsid_updateSlotByAsid_id, updateSlotByAsid_yw, findMm_pk, findSlotByMm_pk, NoDupAsid_tail_sq, NoDupAsid_dropLast_sq, mp]
  · grind [findMm, findSlotByMm, NoDupMmId, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, NoDupMmId_append, NoDupMmId_cat_mmId, findMm_gs, findMm_gn, findSlotByMm_gs, findSlotByMm_gn, NoDupMmId_ap_id, findMm_pk, findSlotByMm_pk, NoDupMmId_tail_sq, NoDupMmId_dropLast_sq, mp]
  · (apply Autoprize.nb <;> first | (intro _; rfl) | assumption | omega | (exact h.1) | grind [Option.isSome, findMm, findSlotByMm, updateSlotByAsid, NoDupBoundMm, findMm_mem, findMm_none, findMm_isNone, updateSlotByAsid_length, findMm_gs, findMm_gn, findSlotByMm_gs, findSlotByMm_gn, updateSlotByAsid_yw, findMm_pk, findSlotByMm_pk, mp])
  · grind [findMm, findSlotByMm, findMm_mem, findMm_none, findMm_isNone, findMm_gs, findMm_gn, findSlotByMm_gs, findSlotByMm_gn, findMm_pk, findSlotByMm_pk, mp]
  · intro x hx
    rename_i mm e1 _ c e2 _
    have q := sm _ _ _ e2
    rcases um _ _ _ _ hx with ⟨y, y1, y2, y3⟩ | g
    · have z := na _ h.2.2.2.2.1 y c y1 q.1 y2; subst z; subst y3
      exact ⟨(h.2.2.2.2.2.2.2.2.1 _ y1).1, fun z => absurd z (by simp only; omega), fun _ => ⟨mm, by simp only [q.2.1]; exact e1, Nat.le_refl _⟩⟩
    · exact h.2.2.2.2.2.2.2.2.1 x g
  · grind [findMm, findSlotByAsid, findSlotByMm, updateSlotByAsid, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, updateMm_mem, updateMm_same, updateMm_other, updateMm_memk, findSlotByAsid_mem, findSlotByAsid_none, findSlotByAsid_isNone, findSlotByAsid_uniq, updateSlotByAsid_mem, updateSlotByAsid_same, updateSlotByAsid_other, updateSlotByAsid_memk, updateSlotByAsid_length, NoDupAsid_updateSlotByAsid, findMm_gs, findMm_gn, findSlotByAsid_gs, findSlotByAsid_gn, findSlotByMm_gs, findSlotByMm_gn, NoDupAsid_updateSlotByAsid_id, updateMm_findMm_fs, updateMm_findMm_fo, updateSlotByAsid_yw, findMm_pk, findSlotByAsid_pk, findSlotByMm_pk, mp, ex, fu]
  · omega
  · omega
  · (refine Nat.mod_lt _ ?_; first | omega | grind)
  · grind [findMm, findSlotByMm, updateSlotByAsid, findMm_mem, findMm_none, findMm_isNone, updateSlotByAsid_length, findMm_gs, findMm_gn, findSlotByMm_gs, findSlotByMm_gn, updateSlotByAsid_yw, findMm_pk, findSlotByMm_pk, mp]
  · omega
  · grind [findMm, findSlotByMm, updateSlotByAsid, NoDupAsid, findMm_mem, findMm_none, findMm_isNone, updateSlotByAsid_length, NoDupAsid_updateSlotByAsid, NoDupAsid_append, NoDupAsid_cat_asid, findMm_gs, findMm_gn, findSlotByMm_gs, findSlotByMm_gn, NoDupAsid_ap_id, NoDupAsid_updateSlotByAsid_id, updateSlotByAsid_yw, findMm_pk, findSlotByMm_pk, NoDupAsid_tail_sq, NoDupAsid_dropLast_sq, mp]
  · grind [findMm, findSlotByMm, NoDupMmId, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, NoDupMmId_append, NoDupMmId_cat_mmId, findMm_gs, findMm_gn, findSlotByMm_gs, findSlotByMm_gn, NoDupMmId_ap_id, findMm_pk, findSlotByMm_pk, NoDupMmId_tail_sq, NoDupMmId_dropLast_sq, mp]
  · (apply Autoprize.nc <;> first | (intro _; rfl) | assumption | omega | (exact h.1) | grind [Option.isSome, findMm, findSlotByMm, updateSlotByAsid, NoDupBoundMm, findMm_mem, findMm_none, findMm_isNone, updateSlotByAsid_length, findMm_gs, findMm_gn, findSlotByMm_gs, findSlotByMm_gn, updateSlotByAsid_yw, findMm_pk, findSlotByMm_pk, mp])
  · grind [findMm, findSlotByMm, findMm_mem, findMm_none, findMm_isNone, findMm_gs, findMm_gn, findSlotByMm_gs, findSlotByMm_gn, findMm_pk, findSlotByMm_pk, mp]
  · grind [findMm, findSlotByMm, updateSlotByAsid, findMm_mem, findMm_none, findMm_isNone, updateSlotByAsid_length, findMm_gs, findMm_gn, findSlotByMm_gs, findSlotByMm_gn, updateSlotByAsid_yw, findMm_pk, findSlotByMm_pk, mp]
  · grind [findMm, findSlotByAsid, findSlotByMm, updateSlotByAsid, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, updateMm_mem, updateMm_same, updateMm_other, updateMm_memk, findSlotByAsid_mem, findSlotByAsid_none, findSlotByAsid_isNone, findSlotByAsid_uniq, updateSlotByAsid_mem, updateSlotByAsid_same, updateSlotByAsid_other, updateSlotByAsid_memk, updateSlotByAsid_length, NoDupAsid_updateSlotByAsid, findMm_gs, findMm_gn, findSlotByAsid_gs, findSlotByAsid_gn, findSlotByMm_gs, findSlotByMm_gn, NoDupAsid_updateSlotByAsid_id, updateMm_findMm_fs, updateMm_findMm_fo, updateSlotByAsid_yw, findMm_pk, findSlotByAsid_pk, findSlotByMm_pk, mp, ex, fu]
  · omega
  · omega
  · omega
  · grind [findMm, updateSlotByAsid, findMm_mem, findMm_none, findMm_isNone, updateSlotByAsid_length, findMm_gs, findMm_gn, updateSlotByAsid_yw, findMm_pk, mp]
  · grind [findMm, updateMm, findMm_mem, findMm_none, findMm_isNone, updateMm_mem, updateMm_same, updateMm_other, updateMm_length, findMm_gs, findMm_gn, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, findMm_pk, mp]
  · grind [findMm, updateSlotByAsid, NoDupAsid, findMm_mem, findMm_none, findMm_isNone, updateSlotByAsid_length, NoDupAsid_updateSlotByAsid, NoDupAsid_append, NoDupAsid_cat_asid, findMm_gs, findMm_gn, NoDupAsid_ap_id, NoDupAsid_updateSlotByAsid_id, updateSlotByAsid_yw, findMm_pk, NoDupAsid_tail_sq, NoDupAsid_dropLast_sq, mp]
  · grind [findMm, updateMm, NoDupMmId, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, updateMm_mem, updateMm_same, updateMm_other, updateMm_memk, updateMm_length, NoDupMmId_updateMm, NoDupMmId_append, NoDupMmId_cat_mmId, findMm_gs, findMm_gn, NoDupMmId_ap_id, NoDupMmId_updateMm_id, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, updateMm_NoDupMmId_yk, findMm_pk, NoDupMmId_tail_sq, NoDupMmId_dropLast_sq, mp]
  · (apply Autoprize.nb <;> first | (intro _; rfl) | assumption | omega | (exact h.1) | grind [Option.isSome, findMm, updateSlotByAsid, NoDupBoundMm, findMm_mem, findMm_none, findMm_isNone, updateSlotByAsid_length, findMm_gs, findMm_gn, updateSlotByAsid_yw, findMm_pk, mp])
  · grind [findMm, updateMm, findMm_mem, findMm_none, findMm_isNone, updateMm_mem, updateMm_same, updateMm_other, updateMm_length, findMm_gs, findMm_gn, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, findMm_pk, mp]
  · grind [findMm, updateMm, updateSlotByAsid, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, updateMm_mem, updateMm_same, updateMm_other, updateMm_memk, updateSlotByAsid_mem, updateSlotByAsid_same, updateSlotByAsid_other, updateSlotByAsid_memk, updateMm_length, NoDupMmId_updateMm, updateSlotByAsid_length, NoDupAsid_updateSlotByAsid, findMm_gs, findMm_gn, NoDupAsid_updateSlotByAsid_id, NoDupMmId_updateMm_id, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, updateMm_NoDupMmId_yk, updateSlotByAsid_yw, findMm_pk, mp, fu]
  · grind [findMm, updateMm, findSlotByAsid, updateSlotByAsid, findMm_mem, findMm_none, findMm_isNone, updateMm_mem, updateMm_same, updateMm_other, findSlotByAsid_mem, findSlotByAsid_none, findSlotByAsid_isNone, updateSlotByAsid_mem, updateSlotByAsid_same, updateSlotByAsid_other, updateMm_length, updateSlotByAsid_length, findMm_gs, findMm_gn, findSlotByAsid_gs, findSlotByAsid_gn, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, updateSlotByAsid_yw, findMm_pk, findSlotByAsid_pk, mp, fu]
  · omega
  · omega
  · omega
  · omega
  · grind [findMm, updateMm, findMm_mem, findMm_none, findMm_isNone, updateMm_mem, updateMm_same, updateMm_other, updateMm_length, findMm_gs, findMm_gn, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, findMm_pk, mp]
  · grind [findMm, NoDupAsid, findMm_mem, findMm_none, findMm_isNone, NoDupAsid_append, NoDupAsid_cat_asid, findMm_gs, findMm_gn, NoDupAsid_ap_id, findMm_pk, NoDupAsid_tail_sq, NoDupAsid_dropLast_sq, mp]
  · grind [findMm, updateMm, NoDupMmId, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, updateMm_mem, updateMm_same, updateMm_other, updateMm_memk, updateMm_length, NoDupMmId_updateMm, NoDupMmId_append, NoDupMmId_cat_mmId, findMm_gs, findMm_gn, NoDupMmId_ap_id, NoDupMmId_updateMm_id, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, updateMm_NoDupMmId_yk, findMm_pk, NoDupMmId_tail_sq, NoDupMmId_dropLast_sq, mp]
  · grind [findMm, NoDupBoundMm, findMm_mem, findMm_none, findMm_isNone, findMm_gs, findMm_gn, findMm_pk, mp]
  · grind [findMm, updateMm, findMm_mem, findMm_none, findMm_isNone, updateMm_mem, updateMm_same, updateMm_other, updateMm_length, findMm_gs, findMm_gn, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, findMm_pk, mp]
  · grind [findMm, updateMm, findMm_mem, findMm_none, findMm_isNone, updateMm_mem, updateMm_same, updateMm_other, updateMm_length, findMm_gs, findMm_gn, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, findMm_pk, mp]
  · grind [findMm, updateMm, findSlotByAsid, findMm_mem, findMm_none, findMm_isNone, updateMm_mem, updateMm_same, updateMm_other, findSlotByAsid_mem, findSlotByAsid_none, findSlotByAsid_isNone, updateMm_length, findMm_gs, findMm_gn, findSlotByAsid_gs, findSlotByAsid_gn, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, findMm_pk, findSlotByAsid_pk, mp]
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind [NoDupAsid, NoDupAsid_append, NoDupAsid_cat_asid, NoDupAsid_ap_id, NoDupAsid_tail_sq, NoDupAsid_dropLast_sq]
  · grind [NoDupMmId, NoDupMmId_append, NoDupMmId_cat_mmId, NoDupMmId_ap_id, NoDupMmId_tail_sq, NoDupMmId_dropLast_sq]
  · grind [NoDupBoundMm]
  · grind []
  · grind [findMm, findMm_mem, findMm_none, findMm_isNone, findMm_gs, findMm_gn, findMm_pk, mp]
  · grind [findMm, findSlotByAsid, findMm_mem, findMm_none, findMm_isNone, findSlotByAsid_mem, findSlotByAsid_none, findSlotByAsid_isNone, findMm_gs, findMm_gn, findSlotByAsid_gs, findSlotByAsid_gn, findMm_pk, findSlotByAsid_pk, mp]
  · omega
theorem run_ok (ops : List TlbOp) : ∀ s, ValidX86Tlb s → ValidX86Tlb (runX86Tlb s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ (iv _ _)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepX86Tlb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findMm, updateMm, findSlotByAsid, findSlotByMm, updateSlotByAsid, mkMms, mkPcidSlots, NoDupAsid, NoDupMmId, NoDupBoundMm, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, updateMm_mem, updateMm_same, updateMm_other, updateMm_memk, findSlotByAsid_mem, findSlotByAsid_none, findSlotByAsid_isNone, findSlotByAsid_uniq, updateSlotByAsid_mem, updateSlotByAsid_same, updateSlotByAsid_other, updateSlotByAsid_memk, updateMm_length, NoDupMmId_updateMm, updateSlotByAsid_length, NoDupAsid_updateSlotByAsid, NoDupAsid_append, NoDupMmId_append, NoDupAsid_cat_asid, NoDupMmId_cat_mmId, findMm_gs, findMm_gn, findSlotByAsid_gs, findSlotByAsid_gn, findSlotByMm_gs, findSlotByMm_gn, NoDupAsid_ap_id, NoDupAsid_updateSlotByAsid_id, NoDupMmId_ap_id, NoDupMmId_updateMm_id, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, updateMm_NoDupMmId_yk, updateSlotByAsid_yw, findMm_pk, findSlotByAsid_pk, findSlotByMm_pk, NoDupAsid_tail_sq, NoDupAsid_dropLast_sq, NoDupMmId_tail_sq, NoDupMmId_dropLast_sq, mp, ex, fu, mo])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepX86Tlb]) <;> (repeat' split) <;> first | rfl | grind [findMm, updateMm, findSlotByAsid, findSlotByMm, updateSlotByAsid, mkMms, mkPcidSlots, NoDupAsid, NoDupMmId, NoDupBoundMm, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, updateMm_mem, updateMm_same, updateMm_other, updateMm_memk, findSlotByAsid_mem, findSlotByAsid_none, findSlotByAsid_isNone, findSlotByAsid_uniq, updateSlotByAsid_mem, updateSlotByAsid_same, updateSlotByAsid_other, updateSlotByAsid_memk, updateMm_length, NoDupMmId_updateMm, updateSlotByAsid_length, NoDupAsid_updateSlotByAsid, NoDupAsid_append, NoDupMmId_append, NoDupAsid_cat_asid, NoDupMmId_cat_mmId, findMm_gs, findMm_gn, findSlotByAsid_gs, findSlotByAsid_gn, findSlotByMm_gs, findSlotByMm_gn, NoDupAsid_ap_id, NoDupAsid_updateSlotByAsid_id, NoDupMmId_ap_id, NoDupMmId_updateMm_id, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, updateMm_NoDupMmId_yk, updateSlotByAsid_yw, findMm_pk, findSlotByAsid_pk, findSlotByMm_pk, NoDupAsid_tail_sq, NoDupAsid_dropLast_sq, NoDupMmId_tail_sq, NoDupMmId_dropLast_sq, mp, ex, fu, mo]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepX86Tlb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findMm, updateMm, findSlotByAsid, findSlotByMm, updateSlotByAsid, mkMms, mkPcidSlots, NoDupAsid, NoDupMmId, NoDupBoundMm, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, updateMm_mem, updateMm_same, updateMm_other, updateMm_memk, findSlotByAsid_mem, findSlotByAsid_none, findSlotByAsid_isNone, findSlotByAsid_uniq, updateSlotByAsid_mem, updateSlotByAsid_same, updateSlotByAsid_other, updateSlotByAsid_memk, updateMm_length, NoDupMmId_updateMm, updateSlotByAsid_length, NoDupAsid_updateSlotByAsid, NoDupAsid_append, NoDupMmId_append, NoDupAsid_cat_asid, NoDupMmId_cat_mmId, findMm_gs, findMm_gn, findSlotByAsid_gs, findSlotByAsid_gn, findSlotByMm_gs, findSlotByMm_gn, NoDupAsid_ap_id, NoDupAsid_updateSlotByAsid_id, NoDupMmId_ap_id, NoDupMmId_updateMm_id, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, updateMm_NoDupMmId_yk, updateSlotByAsid_yw, findMm_pk, findSlotByAsid_pk, findSlotByMm_pk, NoDupAsid_tail_sq, NoDupAsid_dropLast_sq, NoDupMmId_tail_sq, NoDupMmId_dropLast_sq, mp, ex, fu, mo])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepX86Tlb]) <;> (repeat' split) <;> first | rfl | grind [findMm, updateMm, findSlotByAsid, findSlotByMm, updateSlotByAsid, mkMms, mkPcidSlots, NoDupAsid, NoDupMmId, NoDupBoundMm, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, updateMm_mem, updateMm_same, updateMm_other, updateMm_memk, findSlotByAsid_mem, findSlotByAsid_none, findSlotByAsid_isNone, findSlotByAsid_uniq, updateSlotByAsid_mem, updateSlotByAsid_same, updateSlotByAsid_other, updateSlotByAsid_memk, updateMm_length, NoDupMmId_updateMm, updateSlotByAsid_length, NoDupAsid_updateSlotByAsid, NoDupAsid_append, NoDupMmId_append, NoDupAsid_cat_asid, NoDupMmId_cat_mmId, findMm_gs, findMm_gn, findSlotByAsid_gs, findSlotByAsid_gn, findSlotByMm_gs, findSlotByMm_gn, NoDupAsid_ap_id, NoDupAsid_updateSlotByAsid_id, NoDupMmId_ap_id, NoDupMmId_updateMm_id, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, updateMm_NoDupMmId_yk, updateSlotByAsid_yw, findMm_pk, findSlotByAsid_pk, findSlotByMm_pk, NoDupAsid_tail_sq, NoDupAsid_dropLast_sq, NoDupMmId_tail_sq, NoDupMmId_dropLast_sq, mp, ex, fu, mo]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepX86Tlb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findMm, updateMm, findSlotByAsid, findSlotByMm, updateSlotByAsid, mkMms, mkPcidSlots, NoDupAsid, NoDupMmId, NoDupBoundMm, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, updateMm_mem, updateMm_same, updateMm_other, updateMm_memk, findSlotByAsid_mem, findSlotByAsid_none, findSlotByAsid_isNone, findSlotByAsid_uniq, updateSlotByAsid_mem, updateSlotByAsid_same, updateSlotByAsid_other, updateSlotByAsid_memk, updateMm_length, NoDupMmId_updateMm, updateSlotByAsid_length, NoDupAsid_updateSlotByAsid, NoDupAsid_append, NoDupMmId_append, NoDupAsid_cat_asid, NoDupMmId_cat_mmId, findMm_gs, findMm_gn, findSlotByAsid_gs, findSlotByAsid_gn, findSlotByMm_gs, findSlotByMm_gn, NoDupAsid_ap_id, NoDupAsid_updateSlotByAsid_id, NoDupMmId_ap_id, NoDupMmId_updateMm_id, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, updateMm_NoDupMmId_yk, updateSlotByAsid_yw, findMm_pk, findSlotByAsid_pk, findSlotByMm_pk, NoDupAsid_tail_sq, NoDupAsid_dropLast_sq, NoDupMmId_tail_sq, NoDupMmId_dropLast_sq, mp, ex, fu, mo])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepX86Tlb]) <;> (repeat' split) <;> first | rfl | grind [findMm, updateMm, findSlotByAsid, findSlotByMm, updateSlotByAsid, mkMms, mkPcidSlots, NoDupAsid, NoDupMmId, NoDupBoundMm, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, updateMm_mem, updateMm_same, updateMm_other, updateMm_memk, findSlotByAsid_mem, findSlotByAsid_none, findSlotByAsid_isNone, findSlotByAsid_uniq, updateSlotByAsid_mem, updateSlotByAsid_same, updateSlotByAsid_other, updateSlotByAsid_memk, updateMm_length, NoDupMmId_updateMm, updateSlotByAsid_length, NoDupAsid_updateSlotByAsid, NoDupAsid_append, NoDupMmId_append, NoDupAsid_cat_asid, NoDupMmId_cat_mmId, findMm_gs, findMm_gn, findSlotByAsid_gs, findSlotByAsid_gn, findSlotByMm_gs, findSlotByMm_gn, NoDupAsid_ap_id, NoDupAsid_updateSlotByAsid_id, NoDupMmId_ap_id, NoDupMmId_updateMm_id, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, updateMm_NoDupMmId_yk, updateSlotByAsid_yw, findMm_pk, findSlotByAsid_pk, findSlotByMm_pk, NoDupAsid_tail_sq, NoDupAsid_dropLast_sq, NoDupMmId_tail_sq, NoDupMmId_dropLast_sq, mp, ex, fu, mo]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepX86Tlb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findMm, updateMm, findSlotByAsid, findSlotByMm, updateSlotByAsid, mkMms, mkPcidSlots, NoDupAsid, NoDupMmId, NoDupBoundMm, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, updateMm_mem, updateMm_same, updateMm_other, updateMm_memk, findSlotByAsid_mem, findSlotByAsid_none, findSlotByAsid_isNone, findSlotByAsid_uniq, updateSlotByAsid_mem, updateSlotByAsid_same, updateSlotByAsid_other, updateSlotByAsid_memk, updateMm_length, NoDupMmId_updateMm, updateSlotByAsid_length, NoDupAsid_updateSlotByAsid, NoDupAsid_append, NoDupMmId_append, NoDupAsid_cat_asid, NoDupMmId_cat_mmId, findMm_gs, findMm_gn, findSlotByAsid_gs, findSlotByAsid_gn, findSlotByMm_gs, findSlotByMm_gn, NoDupAsid_ap_id, NoDupAsid_updateSlotByAsid_id, NoDupMmId_ap_id, NoDupMmId_updateMm_id, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, updateMm_NoDupMmId_yk, updateSlotByAsid_yw, findMm_pk, findSlotByAsid_pk, findSlotByMm_pk, NoDupAsid_tail_sq, NoDupAsid_dropLast_sq, NoDupMmId_tail_sq, NoDupMmId_dropLast_sq, mp, ex, fu, mo])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepX86Tlb]) <;> (repeat' split) <;> first | rfl | grind [findMm, updateMm, findSlotByAsid, findSlotByMm, updateSlotByAsid, mkMms, mkPcidSlots, NoDupAsid, NoDupMmId, NoDupBoundMm, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, updateMm_mem, updateMm_same, updateMm_other, updateMm_memk, findSlotByAsid_mem, findSlotByAsid_none, findSlotByAsid_isNone, findSlotByAsid_uniq, updateSlotByAsid_mem, updateSlotByAsid_same, updateSlotByAsid_other, updateSlotByAsid_memk, updateMm_length, NoDupMmId_updateMm, updateSlotByAsid_length, NoDupAsid_updateSlotByAsid, NoDupAsid_append, NoDupMmId_append, NoDupAsid_cat_asid, NoDupMmId_cat_mmId, findMm_gs, findMm_gn, findSlotByAsid_gs, findSlotByAsid_gn, findSlotByMm_gs, findSlotByMm_gn, NoDupAsid_ap_id, NoDupAsid_updateSlotByAsid_id, NoDupMmId_ap_id, NoDupMmId_updateMm_id, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, updateMm_NoDupMmId_yk, updateSlotByAsid_yw, findMm_pk, findSlotByAsid_pk, findSlotByMm_pk, NoDupAsid_tail_sq, NoDupAsid_dropLast_sq, NoDupMmId_tail_sq, NoDupMmId_dropLast_sq, mp, ex, fu, mo]))
  · grind [ValidX86Tlb, stepX86Tlb, findMm, updateMm, findSlotByAsid, findSlotByMm, updateSlotByAsid, mkMms, mkPcidSlots, NoDupAsid, NoDupMmId, NoDupBoundMm, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, updateMm_mem, updateMm_same, updateMm_other, updateMm_memk, findSlotByAsid_mem, findSlotByAsid_none, findSlotByAsid_isNone, findSlotByAsid_uniq, updateSlotByAsid_mem, updateSlotByAsid_same, updateSlotByAsid_other, updateSlotByAsid_memk, updateMm_length, NoDupMmId_updateMm, updateSlotByAsid_length, NoDupAsid_updateSlotByAsid, NoDupAsid_append, NoDupMmId_append, NoDupAsid_cat_asid, NoDupMmId_cat_mmId, findMm_gs, findMm_gn, findSlotByAsid_gs, findSlotByAsid_gn, findSlotByMm_gs, findSlotByMm_gn, NoDupAsid_ap_id, NoDupAsid_updateSlotByAsid_id, NoDupMmId_ap_id, NoDupMmId_updateMm_id, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, updateMm_NoDupMmId_yk, updateSlotByAsid_yw, findMm_pk, findSlotByAsid_pk, findSlotByMm_pk, NoDupAsid_tail_sq, NoDupAsid_dropLast_sq, NoDupMmId_tail_sq, NoDupMmId_dropLast_sq, mp, ex, fu, mo]
  · grind [ValidX86Tlb, stepX86Tlb, findMm, updateMm, findSlotByAsid, findSlotByMm, updateSlotByAsid, mkMms, mkPcidSlots, NoDupAsid, NoDupMmId, NoDupBoundMm, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, updateMm_mem, updateMm_same, updateMm_other, updateMm_memk, findSlotByAsid_mem, findSlotByAsid_none, findSlotByAsid_isNone, findSlotByAsid_uniq, updateSlotByAsid_mem, updateSlotByAsid_same, updateSlotByAsid_other, updateSlotByAsid_memk, updateMm_length, NoDupMmId_updateMm, updateSlotByAsid_length, NoDupAsid_updateSlotByAsid, NoDupAsid_append, NoDupMmId_append, NoDupAsid_cat_asid, NoDupMmId_cat_mmId, findMm_gs, findMm_gn, findSlotByAsid_gs, findSlotByAsid_gn, findSlotByMm_gs, findSlotByMm_gn, NoDupAsid_ap_id, NoDupAsid_updateSlotByAsid_id, NoDupMmId_ap_id, NoDupMmId_updateMm_id, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, updateMm_NoDupMmId_yk, updateSlotByAsid_yw, findMm_pk, findSlotByAsid_pk, findSlotByMm_pk, NoDupAsid_tail_sq, NoDupAsid_dropLast_sq, NoDupMmId_tail_sq, NoDupMmId_dropLast_sq, mp, ex, fu, mo]
  · grind [ValidX86Tlb, stepX86Tlb, findMm, updateMm, findSlotByAsid, findSlotByMm, updateSlotByAsid, mkMms, mkPcidSlots, NoDupAsid, NoDupMmId, NoDupBoundMm, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, updateMm_mem, updateMm_same, updateMm_other, updateMm_memk, findSlotByAsid_mem, findSlotByAsid_none, findSlotByAsid_isNone, findSlotByAsid_uniq, updateSlotByAsid_mem, updateSlotByAsid_same, updateSlotByAsid_other, updateSlotByAsid_memk, updateMm_length, NoDupMmId_updateMm, updateSlotByAsid_length, NoDupAsid_updateSlotByAsid, NoDupAsid_append, NoDupMmId_append, NoDupAsid_cat_asid, NoDupMmId_cat_mmId, findMm_gs, findMm_gn, findSlotByAsid_gs, findSlotByAsid_gn, findSlotByMm_gs, findSlotByMm_gn, NoDupAsid_ap_id, NoDupAsid_updateSlotByAsid_id, NoDupMmId_ap_id, NoDupMmId_updateMm_id, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, updateMm_NoDupMmId_yk, updateSlotByAsid_yw, findMm_pk, findSlotByAsid_pk, findSlotByMm_pk, NoDupAsid_tail_sq, NoDupAsid_dropLast_sq, NoDupMmId_tail_sq, NoDupMmId_dropLast_sq, mp, ex, fu, mo]
  · (simp_all [findMm, updateMm, findSlotByAsid, findSlotByMm, updateSlotByAsid, mkMms, mkPcidSlots, initX86Tlb, stepX86Tlb, runX86Tlb, NoDupAsid, NoDupMmId, NoDupBoundMm, ValidX86Tlb, tlbWitnessTrace, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, updateMm_mem, updateMm_same, updateMm_other, updateMm_memk, findSlotByAsid_mem, findSlotByAsid_none, findSlotByAsid_isNone, findSlotByAsid_uniq, updateSlotByAsid_mem, updateSlotByAsid_same, updateSlotByAsid_other, updateSlotByAsid_memk, updateMm_length, NoDupMmId_updateMm, updateSlotByAsid_length, NoDupAsid_updateSlotByAsid, NoDupAsid_append, NoDupMmId_append, NoDupAsid_cat_asid, NoDupMmId_cat_mmId, findMm_gs, findMm_gn, findSlotByAsid_gs, findSlotByAsid_gn, findSlotByMm_gs, findSlotByMm_gn, NoDupAsid_ap_id, NoDupAsid_updateSlotByAsid_id, NoDupMmId_ap_id, NoDupMmId_updateMm_id, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, updateMm_NoDupMmId_yk, updateSlotByAsid_yw, findMm_pk, findSlotByAsid_pk, findSlotByMm_pk, NoDupAsid_tail_sq, NoDupAsid_dropLast_sq, NoDupMmId_tail_sq, NoDupMmId_dropLast_sq, mp, ex, fu, mo]; done)
  · (simp_all [findMm, updateMm, findSlotByAsid, findSlotByMm, updateSlotByAsid, mkMms, mkPcidSlots, initX86Tlb, stepX86Tlb, runX86Tlb, NoDupAsid, NoDupMmId, NoDupBoundMm, ValidX86Tlb, tlbWitnessTrace, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, updateMm_mem, updateMm_same, updateMm_other, updateMm_memk, findSlotByAsid_mem, findSlotByAsid_none, findSlotByAsid_isNone, findSlotByAsid_uniq, updateSlotByAsid_mem, updateSlotByAsid_same, updateSlotByAsid_other, updateSlotByAsid_memk, updateMm_length, NoDupMmId_updateMm, updateSlotByAsid_length, NoDupAsid_updateSlotByAsid, NoDupAsid_append, NoDupMmId_append, NoDupAsid_cat_asid, NoDupMmId_cat_mmId, findMm_gs, findMm_gn, findSlotByAsid_gs, findSlotByAsid_gn, findSlotByMm_gs, findSlotByMm_gn, NoDupAsid_ap_id, NoDupAsid_updateSlotByAsid_id, NoDupMmId_ap_id, NoDupMmId_updateMm_id, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, updateMm_NoDupMmId_yk, updateSlotByAsid_yw, findMm_pk, findSlotByAsid_pk, findSlotByMm_pk, NoDupAsid_tail_sq, NoDupAsid_dropLast_sq, NoDupMmId_tail_sq, NoDupMmId_dropLast_sq, mp, ex, fu, mo]; done)
  · (simp_all [findMm, updateMm, findSlotByAsid, findSlotByMm, updateSlotByAsid, mkMms, mkPcidSlots, initX86Tlb, stepX86Tlb, runX86Tlb, NoDupAsid, NoDupMmId, NoDupBoundMm, ValidX86Tlb, tlbWitnessTrace, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, updateMm_mem, updateMm_same, updateMm_other, updateMm_memk, findSlotByAsid_mem, findSlotByAsid_none, findSlotByAsid_isNone, findSlotByAsid_uniq, updateSlotByAsid_mem, updateSlotByAsid_same, updateSlotByAsid_other, updateSlotByAsid_memk, updateMm_length, NoDupMmId_updateMm, updateSlotByAsid_length, NoDupAsid_updateSlotByAsid, NoDupAsid_append, NoDupMmId_append, NoDupAsid_cat_asid, NoDupMmId_cat_mmId, findMm_gs, findMm_gn, findSlotByAsid_gs, findSlotByAsid_gn, findSlotByMm_gs, findSlotByMm_gn, NoDupAsid_ap_id, NoDupAsid_updateSlotByAsid_id, NoDupMmId_ap_id, NoDupMmId_updateMm_id, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, updateMm_NoDupMmId_yk, updateSlotByAsid_yw, findMm_pk, findSlotByAsid_pk, findSlotByMm_pk, NoDupAsid_tail_sq, NoDupAsid_dropLast_sq, NoDupMmId_tail_sq, NoDupMmId_dropLast_sq, mp, ex, fu, mo]; done)
  · grind [ValidX86Tlb, stepX86Tlb, findMm, updateMm, findSlotByAsid, findSlotByMm, updateSlotByAsid, mkMms, mkPcidSlots, NoDupAsid, NoDupMmId, NoDupBoundMm, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, updateMm_mem, updateMm_same, updateMm_other, updateMm_memk, findSlotByAsid_mem, findSlotByAsid_none, findSlotByAsid_isNone, findSlotByAsid_uniq, updateSlotByAsid_mem, updateSlotByAsid_same, updateSlotByAsid_other, updateSlotByAsid_memk, updateMm_length, NoDupMmId_updateMm, updateSlotByAsid_length, NoDupAsid_updateSlotByAsid, NoDupAsid_append, NoDupMmId_append, NoDupAsid_cat_asid, NoDupMmId_cat_mmId, findMm_gs, findMm_gn, findSlotByAsid_gs, findSlotByAsid_gn, findSlotByMm_gs, findSlotByMm_gn, NoDupAsid_ap_id, NoDupAsid_updateSlotByAsid_id, NoDupMmId_ap_id, NoDupMmId_updateMm_id, updateMm_yw, updateMm_findMm_fs, updateMm_findMm_fo, updateMm_NoDupMmId_yk, updateSlotByAsid_yw, findMm_pk, findSlotByAsid_pk, findSlotByMm_pk, NoDupAsid_tail_sq, NoDupAsid_dropLast_sq, NoDupMmId_tail_sq, NoDupMmId_dropLast_sq, mp, ex, fu, mo]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
