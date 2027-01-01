/-
  AutoPrize (autoprize.org), problem linux-iouring-openclose-direct-alloc-ebadf-fsm
  Accepted 2026-12-31, proof id 60116, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findSlot_mem (k : Nat) (l : List FileSlot) (e : FileSlot) (h : findSlot k l = some e) : e ∈ l ∧ e.idx = k := by
  induction l <;> first | grind [findSlot] | grind (splits := 20) [findSlot, Option.isSome]
theorem findSlot_none (k : Nat) (l : List FileSlot) (h : findSlot k l = none) : ∀ e ∈ l, e.idx ≠ k := by
  induction l <;> first | grind [findSlot] | grind (splits := 20) [findSlot, Option.isSome]
theorem findSlot_isNone (k : Nat) (l : List FileSlot) (h : (findSlot k l).isSome = false) : findSlot k l = none := by
  induction l <;> first | grind [findSlot, Option.isSome] | grind (splits := 20) [findSlot, Option.isSome, Option.isSome]
theorem updateSlot_mem (k : Nat) (fn : FileSlot → FileSlot) (l : List FileSlot) (x : FileSlot) (h : x ∈ updateSlot k fn l) : x ∈ l ∨ ∃ e, findSlot k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findSlot, updateSlot] | grind (splits := 20) [findSlot, updateSlot, Option.isSome]
theorem updateSlot_same (k : Nat) (fn : FileSlot → FileSlot) (l : List FileSlot) (hf : ∀ e, (fn e).idx = e.idx) : findSlot k (updateSlot k fn l) = (findSlot k l).map fn := by
  induction l <;> first | grind [findSlot, updateSlot] | grind (splits := 20) [findSlot, updateSlot, Option.isSome]
theorem updateSlot_other (k j : Nat) (fn : FileSlot → FileSlot) (l : List FileSlot) (hf : ∀ e, (fn e).idx = e.idx) (h : j ≠ k) : findSlot j (updateSlot k fn l) = findSlot j l := by
  induction l <;> first | grind [findSlot, updateSlot] | grind (splits := 20) [findSlot, updateSlot, Option.isSome]
theorem countInUse_updateSlot (k : Nat) (fn : FileSlot → FileSlot) (l : List FileSlot) (e : FileSlot) (h : findSlot k l = some e) : countInUse (updateSlot k fn l) + ((if e.inUse then 1 else 0)) = countInUse l + ((if (fn e).inUse then 1 else 0)) := by
  induction l <;> first | grind [findSlot, updateSlot, countInUse] | grind (splits := 20) [findSlot, updateSlot, countInUse, Option.isSome]
theorem countInUse_findSlot_le (k : Nat) (l : List FileSlot) (e : FileSlot) (h : findSlot k l = some e) : ((if e.inUse then 1 else 0)) ≤ countInUse l := by
  induction l <;> first | grind [findSlot, countInUse] | grind (splits := 20) [findSlot, countInUse, Option.isSome]
theorem updateSlot_length (k : Nat) (fn : FileSlot → FileSlot) (l : List FileSlot) : (updateSlot k fn l).length = l.length := by
  induction l <;> first | grind [updateSlot] | grind (splits := 20) [updateSlot, Option.isSome]
theorem countInUse_append (l m : List FileSlot) : countInUse (l ++ m) = countInUse l + countInUse m := by
  induction l <;> first | grind [countInUse] | grind (splits := 20) [countInUse, Option.isSome]
theorem noDupNat_append (l : List Nat) (a : Nat) (h : noDupNat l) (h2 : a ∉ l) : noDupNat (l ++ [a]) := by
  induction l <;> first | grind [noDupNat] | grind (splits := 20) [noDupNat, Option.isSome]
theorem removeNat_len_le (x : Nat) (l : List Nat) : (removeNat x l).length ≤ l.length := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem noDupNat_app (l : List Nat) (m : List Nat) (h : noDupNat (l ++ m)) : noDupNat l := by
  induction l <;> first | grind [noDupNat] | grind (splits := 20) [noDupNat, Option.isSome]
theorem noDupNat_cat (l m : List Nat) : noDupNat (l ++ m) ↔ noDupNat l ∧ noDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDupNat] | grind (splits := 20) [noDupNat, Option.isSome]
theorem memNat_iff (k : Nat) (l : List Nat) : memNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem findSlot_gs (idx : Nat) (l : List FileSlot) (x : FileSlot) (h : findSlot idx l = some x) : x ∈ l ∧ (x.idx == idx) := by
  induction l <;> first | grind [findSlot] | grind (splits := 20) [findSlot, Option.isSome]
theorem findSlot_gn (idx : Nat) (l : List FileSlot) (h : findSlot idx l = none) : ∀ x ∈ l, ¬(x.idx == idx) := by
  induction l <;> first | grind [findSlot] | grind (splits := 20) [findSlot, Option.isSome]
theorem memNat_app_or (x : Nat) (l m : List Nat) : memNat x (l ++ m) = (memNat x l || memNat x m) := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem countInUse_app_add  (l m : List FileSlot) : countInUse  (l ++ m) = countInUse  l + countInUse  m := by
  induction l <;> first | grind [countInUse] | grind (splits := 20) [countInUse, Option.isSome]
theorem noDupNat_n_hh (l : List Nat) : (noDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons a0 t ih => first | (simp only [noDupNat, List.nodup_cons, ih]; done) | grind [noDupNat, List.nodup_cons]
theorem noDupSlots_n_hh (l : List FileSlot) : (noDupSlots l) ↔ (l.map (·.idx)).Nodup := by
  induction l with
  | nil => simp [noDupSlots]
  | cons a0 t ih => simp only [noDupSlots, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupSlots_ap_id (a : FileSlot) (l : List FileSlot) (h : noDupSlots l) (h2 : ∀ x ∈ l, x.idx ≠ a.idx) : noDupSlots (l ++ [a]) := by
  rw [noDupSlots_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateSlot_idx_s_hh (idx : Nat) (f : FileSlot → FileSlot) (l : List FileSlot) (hf_f : ∀ x, (f x).idx = x.idx) : ((updateSlot idx f l).map (·.idx)).Sublist (l.map (·.idx)) := by
  induction l with
  | nil => simp [updateSlot]
  | cons a0 t ih =>
    simp only [updateSlot, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupSlots_updateSlot_id (idx : Nat) (f : FileSlot → FileSlot) (l : List FileSlot) (hf_f : ∀ x, (f x).idx = x.idx) (h : noDupSlots l) : noDupSlots (updateSlot idx f l) := by
  rw [noDupSlots_n_hh] at h ⊢; exact h.sublist (updateSlot_idx_s_hh idx f l hf_f)
theorem countInUse_findSlot_fle  (k0 : Nat) (l0 : List FileSlot) (e0 : FileSlot) (h : findSlot k0 l0 = some e0) : (if e0.inUse then 1 else 0) ≤ countInUse l0 := by
  induction l0 with
  | nil => simp [findSlot] at h
  | cons a0 t0 ih =>
    simp only [findSlot] at h; split at h
    · cases h; simp only [countInUse]; omega
    · have := ih h; simp only [countInUse]; omega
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
theorem noDupNat_FileSlot_idx_uq_hh (l : List FileSlot) (hn : noDupNat (l.map (·.idx))) (x y : FileSlot) (hx : x ∈ l) (hy : y ∈ l) (e : x.idx = y.idx) : x = y := by
  rw [noDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem noDupNat_FileSlot_idx_ax_hh (l : List FileSlot) (a : FileSlot) (hn : noDupNat (l.map (·.idx))) (h : ∀ y ∈ l, y.idx ≠ a.idx) : noDupNat ((l ++ [a]).map (·.idx)) := by
  rw [noDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem noDupSlots_FileSlot_idx_uq_hh (l : List FileSlot) (hn : noDupSlots l) (x y : FileSlot) (hx : x ∈ l) (hy : y ∈ l) (e : x.idx = y.idx) : x = y := by
  rw [noDupSlots_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updateSlot_yw (idx0 : Nat) (f0 : FileSlot → FileSlot) (l : List FileSlot) (x : FileSlot) (h : x ∈ updateSlot idx0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.idx = idx0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateSlot] at h
  | cons a0 t ih => simp only [updateSlot] at h; grind
theorem updateSlot_yz_hh (idx0 : Nat) (f0 : FileSlot → FileSlot) (l : List FileSlot) (h : ∀ y ∈ l, y.idx ≠ idx0) : updateSlot idx0 f0 l = l := by
  induction l with
  | nil => simp [updateSlot]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateSlot, *]
theorem updateSlot_idx_yk_hh (idx0 : Nat) (f0 : FileSlot → FileSlot) (l : List FileSlot) (hf : ∀ y, (f0 y).idx = y.idx) (hn : (l.map (·.idx)).Nodup) (x : FileSlot) (h : x ∈ updateSlot idx0 f0 l) : (x ∈ l ∧ x.idx ≠ idx0) ∨ ∃ y ∈ l, y.idx = idx0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateSlot] at h
  | cons a0 t ih => have hz := updateSlot_yz_hh idx0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateSlot] at h; grind
theorem countInUse_updateSlot_ym_hh  (idx0 : Nat) (f0 : FileSlot → FileSlot) (l : List FileSlot) (e : FileSlot) (hn : (l.map (·.idx)).Nodup) (hm : e ∈ l) (hk : e.idx = idx0) : countInUse  (updateSlot idx0 f0 l) + countInUse  [e] = countInUse  l + countInUse  [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateSlot_yz_hh idx0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateSlot, countInUse, w, hk]; try omega
    · have := i g; have c : ¬ (a0.idx = idx0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateSlot, countInUse, c] at *; omega
theorem countInUse_updateSlot_noDupNat_yp_hh  (idx0 : Nat) (f0 : FileSlot → FileSlot) (l : List FileSlot) (e : FileSlot) (hn : noDupNat (l.map (·.idx))) (hm : e ∈ l) (hk : e.idx = idx0) : countInUse  (updateSlot idx0 f0 l) + countInUse  [e] = countInUse  l + countInUse  [f0 e] := by
  rw [noDupNat_n_hh] at hn; exact countInUse_updateSlot_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countInUse_updateSlot_noDupNat_yp_hh => countInUse  (updateSlot idx0 f0 l), e ∈ l
theorem countInUse_updateSlot_noDupSlots_yp_hh  (idx0 : Nat) (f0 : FileSlot → FileSlot) (l : List FileSlot) (e : FileSlot) (hn : noDupSlots l) (hm : e ∈ l) (hk : e.idx = idx0) : countInUse  (updateSlot idx0 f0 l) + countInUse  [e] = countInUse  l + countInUse  [f0 e] := by
  rw [noDupSlots_n_hh] at hn; exact countInUse_updateSlot_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countInUse_updateSlot_noDupSlots_yp_hh => countInUse  (updateSlot idx0 f0 l), e ∈ l
theorem updateSlot_findSlot_fs (idx0 : Nat) (f0 : FileSlot → FileSlot) (l : List FileSlot) (hf : ∀ y, (f0 y).idx = y.idx) : findSlot idx0 (updateSlot idx0 f0 l) = (findSlot idx0 l).map f0 := by
  induction l with
  | nil => simp [updateSlot, findSlot]
  | cons a0 t ih => by_cases c : a0.idx = idx0 <;> simp [updateSlot, findSlot, c, hf, ih]
theorem updateSlot_findSlot_fo (idx0 : Nat) (f0 : FileSlot → FileSlot) (l : List FileSlot) (j : Nat) (hf : ∀ y, (f0 y).idx = y.idx) (hj : j ≠ idx0) : findSlot j (updateSlot idx0 f0 l) = findSlot j l := by
  induction l with
  | nil => simp [updateSlot, findSlot]
  | cons a0 t ih => by_cases c : a0.idx = idx0 <;> by_cases c2 : a0.idx = j <;> first | (simp [updateSlot, findSlot, c, c2, hf, ih]; done) | (simp [updateSlot, findSlot, c, c2, hf, ih] <;> simp_all; done) | grind [updateSlot, findSlot]
theorem updateSlot_noDupNat_yi_hh (idx0 : Nat) (f0 : FileSlot → FileSlot) (l : List FileSlot) (y : FileSlot) (hn : noDupNat (l.map (·.idx))) (h : y ∈ l) : (y ∈ updateSlot idx0 f0 l ∧ y.idx ≠ idx0) ∨ (f0 y ∈ updateSlot idx0 f0 l ∧ y.idx = idx0) := by
  rw [noDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateSlot_yz_hh idx0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.idx = idx0
      · exact Or.inr ⟨by simp [updateSlot, c], c⟩
      · exact Or.inl ⟨by simp [updateSlot, c], c⟩
    · by_cases c : a0.idx = idx0
      · have e : y.idx ≠ idx0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateSlot, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateSlot, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateSlot, c, q.1], q.2⟩
grind_pattern updateSlot_noDupNat_yi_hh => updateSlot idx0 f0 l, y ∈ l
theorem updateSlot_noDupSlots_yi_hh (idx0 : Nat) (f0 : FileSlot → FileSlot) (l : List FileSlot) (y : FileSlot) (hn : noDupSlots l) (h : y ∈ l) : (y ∈ updateSlot idx0 f0 l ∧ y.idx ≠ idx0) ∨ (f0 y ∈ updateSlot idx0 f0 l ∧ y.idx = idx0) := by
  rw [noDupSlots_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateSlot_yz_hh idx0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.idx = idx0
      · exact Or.inr ⟨by simp [updateSlot, c], c⟩
      · exact Or.inl ⟨by simp [updateSlot, c], c⟩
    · by_cases c : a0.idx = idx0
      · have e : y.idx ≠ idx0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateSlot, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateSlot, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateSlot, c, q.1], q.2⟩
grind_pattern updateSlot_noDupSlots_yi_hh => updateSlot idx0 f0 l, y ∈ l
theorem updateSlot_noDupNat_ye_hh (idx0 : Nat) (f0 : FileSlot → FileSlot) (l : List FileSlot) (e x : FileSlot) (hf : ∀ y, (f0 y).idx = y.idx) (hn : noDupNat (l.map (·.idx))) (hm : e ∈ l) (hk : e.idx = idx0) (h : x ∈ updateSlot idx0 f0 l) : (x ∈ l ∧ x.idx ≠ idx0) ∨ x = f0 e := by
  have q := hn; rw [noDupNat_n_hh] at q
  rcases updateSlot_idx_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, noDupNat_FileSlot_idx_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateSlot_noDupNat_ye_hh => x ∈ updateSlot idx0 f0 l, e ∈ l
theorem updateSlot_noDupSlots_ye_hh (idx0 : Nat) (f0 : FileSlot → FileSlot) (l : List FileSlot) (e x : FileSlot) (hf : ∀ y, (f0 y).idx = y.idx) (hn : noDupSlots l) (hm : e ∈ l) (hk : e.idx = idx0) (h : x ∈ updateSlot idx0 f0 l) : (x ∈ l ∧ x.idx ≠ idx0) ∨ x = f0 e := by
  have q := hn; rw [noDupSlots_n_hh] at q
  rcases updateSlot_idx_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, noDupSlots_FileSlot_idx_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateSlot_noDupSlots_ye_hh => x ∈ updateSlot idx0 f0 l, e ∈ l
theorem updateSlot_noDupNat_yk (idx0 : Nat) (f0 : FileSlot → FileSlot) (l : List FileSlot) (hf : ∀ y, (f0 y).idx = y.idx) (hn : noDupNat (l.map (·.idx))) (x : FileSlot) (h : x ∈ updateSlot idx0 f0 l) : (x ∈ l ∧ x.idx ≠ idx0) ∨ ∃ y ∈ l, y.idx = idx0 ∧ x = f0 y := by
  rw [noDupNat_n_hh] at hn; exact updateSlot_idx_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem updateSlot_noDupSlots_yk (idx0 : Nat) (f0 : FileSlot → FileSlot) (l : List FileSlot) (hf : ∀ y, (f0 y).idx = y.idx) (hn : noDupSlots l) (x : FileSlot) (h : x ∈ updateSlot idx0 f0 l) : (x ∈ l ∧ x.idx ≠ idx0) ∨ ∃ y ∈ l, y.idx = idx0 ∧ x = f0 y := by
  rw [noDupSlots_n_hh] at hn; exact updateSlot_idx_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findSlot_pk_hh (idx0 : Nat) (l : List FileSlot) (e : FileSlot) (h : findSlot idx0 l = some e) : e ∈ l ∧ (e.idx == idx0) := by
  induction l generalizing e with
  | nil => simp [findSlot] at h
  | cons a0 t ih => first | grind [findSlot] | (simp only [findSlot] at h; (repeat' split at h) <;> grind)
grind_pattern findSlot_pk_hh => findSlot idx0 l, some e
theorem findSlot_pk (idx0 : Nat) (l : List FileSlot) (e : FileSlot) (h : findSlot idx0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findSlot] at h
  | cons a0 t ih => first | grind [findSlot] | (simp only [findSlot] at h; (repeat' split at h) <;> grind)
theorem countInUse_ml_hh  (l : List FileSlot) (e : FileSlot) (h : e ∈ l) : countInUse  [e] ≤ countInUse  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countInUse]; omega
                    · have := ih g; simp only [countInUse] at *; omega
grind_pattern countInUse_ml_hh => countInUse  l, e ∈ l
theorem noDupNat_pw_hh (l : List Nat) : noDupNat l ↔ l.Pairwise (fun uu vv => vv ≠ uu) := by
  induction l with
  | nil => simp [noDupNat]
  | cons a t ih => first | (simp only [noDupNat, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [noDupNat]
    | cons c u =>
      simp only [noDupNat] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem noDupNat_sl_hh (l m : List Nat) (h : m.Sublist l) (h2 : noDupNat l) : noDupNat m := by
  rw [noDupNat_pw_hh] at *; exact h2.sublist h
theorem noDupNat_tail_sq (l : List Nat) (h : noDupNat l) : noDupNat l.tail := noDupNat_sl_hh _ _ (List.tail_sublist _) h
theorem noDupNat_dropLast_sq (l : List Nat) (h : noDupNat l) : noDupNat l.dropLast := noDupNat_sl_hh _ _ (List.dropLast_sublist _) h
theorem removeNat_sb_hh (x0 : Nat) (l : List Nat) : (removeNat x0 l).Sublist l := by
  induction l with
  | nil => simp [removeNat]
  | cons a0 t ih => simp only [removeNat]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | exact List.Sublist.refl _
theorem noDupNat_removeNat_sq (x0 : Nat) (l : List Nat) (h : noDupNat l) : noDupNat (removeNat x0 l) := noDupNat_sl_hh _ _ (removeNat_sb_hh x0 l) h
--auto
theorem mn (x : Nat) (l : List Nat) : memNat x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [memNat]
  | cons a t ih => simp only [memNat, Bool.or_eq_true, beq_iff_eq, List.mem_cons, ih]; exact or_congr_left eq_comm
theorem ff (r c : Nat) (b : List Nat) (i : Nat) (h : findFirstFreeAux c r b = some i) : c ≤ i ∧ i < c + r ∧ i ∉ b := by
  induction r generalizing c with
  | zero => simp [findFirstFreeAux] at h
  | succ r ih => simp only [findFirstFreeAux] at h; split at h
                 · rename_i d; cases h; refine ⟨by omega, by omega, fun z => ?_⟩; rw [(mn _ _).2 z] at d; simp at d
                 · have := ih _ h; exact ⟨by omega, by omega, this.2.2⟩
theorem fg (a e : Nat) (b : List Nat) (i : Nat) (hh : a ≤ e) (h : findFirstFree a e b = some i) : a ≤ i ∧ i < e ∧ i ∉ b := by
  have := ff _ _ _ _ h; exact ⟨this.1, by omega, this.2.2⟩
theorem rm (i x : Nat) (l : List Nat) : x ∈ removeNat i l ↔ x ∈ l ∧ x ≠ i := by
  induction l with
  | nil => simp [removeNat]
  | cons a t ih => simp only [removeNat]; split
                   · rename_i d; simp at d; subst d; rw [ih, List.mem_cons]; constructor
                     · exact fun z => ⟨Or.inr z.1, z.2⟩
                     · rintro ⟨z | z, y⟩
                       · exact absurd z y
                       · exact ⟨z, y⟩
                   · rename_i d; simp at d; rw [List.mem_cons, ih, List.mem_cons]; constructor
                     · rintro (z | z)
                       · exact ⟨Or.inl z, by rw [z]; exact d⟩
                       · exact ⟨Or.inr z.1, z.2⟩
                     · rintro ⟨z | z, y⟩
                       · exact Or.inl z
                       · exact Or.inr ⟨z, y⟩
theorem fs (i : Nat) (l : List FileSlot) (c : FileSlot) (h : findSlot i l = some c) : c ∈ l ∧ c.idx = i := by
  induction l with
  | nil => simp [findSlot] at h
  | cons a t ih => simp only [findSlot] at h; split at h
                   · cases h; rename_i d; simp at d; simp [d]
                   · have := ih h; simp [this]
theorem uo (i : Nat) (f : FileSlot → FileSlot) (l : List FileSlot) (hn : noDupSlots l) (c : FileSlot) (h : findSlot i l = some c) (x : FileSlot) (hx : x ∈ updateSlot i f l) : x = f c ∨ (x ∈ l ∧ x.idx ≠ i) := by
  induction l with
  | nil => simp [updateSlot] at hx
  | cons a t ih => simp only [findSlot] at h; simp only [updateSlot] at hx; split at h
                   · rename_i d; rw [if_pos d] at hx; cases h; simp at d; rcases List.mem_cons.1 hx with g | g
                     · exact Or.inl g
                     · exact Or.inr ⟨by simp [g], by rw [← d]; exact hn.1 x g⟩
                   · rename_i d; rw [if_neg d] at hx; simp at d; rcases List.mem_cons.1 hx with g | g
                     · exact Or.inr ⟨by simp [g], by rw [g]; exact d⟩
                     · rcases ih hn.2 h g with q | q
                       · exact Or.inl q
                       · exact Or.inr ⟨by simp [q.1], q.2⟩
theorem cu (i : Nat) (f : FileSlot → FileSlot) (l : List FileSlot) (c : FileSlot) (h : findSlot i l = some c) : countInUse (updateSlot i f l) + (if c.inUse then 1 else 0) = countInUse l + (if (f c).inUse then 1 else 0) := by
  induction l with
  | nil => simp [findSlot] at h
  | cons a t ih => simp only [findSlot] at h; simp only [updateSlot]; split at h
                   · rename_i d; cases h; rw [if_pos d]; simp only [countInUse]; omega
                   · rename_i d; rw [if_neg d]; simp only [countInUse]; have := ih h; omega
theorem al (s : DirectTableState) (i : Nat) (h : ValidDirectTable s) (e : findFirstFree s.allocStart s.allocEnd s.allocBitmap = some i) (n : Nat) : countInUse (updateSlot i (fun x => { idx := x.idx, inUse := true, fileId := n }) s.slots) = countInUse s.slots + 1 := by
  have q := fg _ _ _ _ h.1 e; have b := h.2.1; have z := h.2.2.2.2.2.1 i (by omega)
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 z; have g := fs _ _ _ hc
  have u := cu i (fun x => { idx := x.idx, inUse := true, fileId := n }) _ _ hc
  have y := h.2.2.2.2.2.2.2.1 c g.1 (by omega) (by omega); rw [g.2] at y
  have k : ¬ c.inUse = true := fun w => q.2.2 (y.1 w)
  rw [if_neg k] at u; simpa using u
theorem mk (n : Nat) : noDupSlots (mkFileSlots n) ∧ countInUse (mkFileSlots n) = 0 ∧ (∀ x ∈ mkFileSlots n, x.idx < n ∧ x.inUse = false) ∧ (∀ i, i < n → (findSlot i (mkFileSlots n)).isSome = true) := by
  induction n with
  | zero => simp [mkFileSlots, noDupSlots, countInUse]
  | succ n ih => refine ⟨⟨fun x hx => ?_, ih.1⟩, by simp only [mkFileSlots, countInUse, ih.2.1]; rfl, fun x hx => ?_, fun i hi => ?_⟩
                 · have := (ih.2.2.1 x hx).1; simp only; omega
                 · rcases List.mem_cons.1 hx with q | q
                   · rw [q]; exact ⟨Nat.lt_succ_self _, rfl⟩
                   · have := ih.2.2.1 x q; exact ⟨by omega, this.2⟩
                 · simp only [mkFileSlots, findSlot]; split
                   · rfl
                   · rename_i d; simp at d; exact ih.2.2.2 i (by omega)
theorem iv (a b c : Nat) : ValidDirectTable (initDirect a b c) := by
  have m := mk a
  refine ⟨Nat.min_le_right _ _, Nat.min_le_right _ _, m.1, trivial, fun x hx => (m.2.2.1 x hx).1, m.2.2.2, by simp [initDirect], fun x hx _ _ => ?_, fun x hx z => ?_, fun x y hx _ z => ?_, by simp only [initDirect, m.2.1]⟩
  · have := (m.2.2.1 x hx).2; simp [initDirect, this]
  · have := (m.2.2.1 x hx).2; rw [this] at z; cases z
  · have := (m.2.2.1 x hx).2; rw [this] at z; cases z
--nohint mn
--nohint ff
--nohint fg
--nohint rm
--nohint fs
--nohint uo
--nohint cu
--nohint al
--nohint mk
--nohint iv

set_option maxHeartbeats 0 in
theorem step_ok (s : DirectTableState) (op : DirectOp) (h : ValidDirectTable s) : ValidDirectTable (stepDirect s op) := by
  have hv0 := h
  simp only [ValidDirectTable] at h
  cases op <;> (try simp only [stepDirect]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidDirectTable]); (repeat' apply And.intro)))
  · omega
  · omega
  · grind [updateSlot, noDupSlots, findFirstFreeAux, findFirstFree, updateSlot_length, noDupSlots_ap_id, noDupSlots_updateSlot_id, updateSlot_yw, updateSlot_noDupSlots_yk]
  · rename_i i e; have q := fg _ _ _ _ h.1 e; intro y hy z; rw [z] at hy; exact q.2.2 hy
  · grind [noDupNat, findFirstFreeAux, findFirstFree, noDupNat_append, noDupNat_app, noDupNat_cat, noDupNat_tail_sq, noDupNat_dropLast_sq]
  · grind [updateSlot, findFirstFreeAux, findFirstFree, updateSlot_length, updateSlot_yw]
  · grind [findSlot, updateSlot, findFirstFreeAux, findFirstFree, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_length, findSlot_gs, findSlot_gn, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, findSlot_pk]
  · rename_i i e; have q := fg _ _ _ _ h.1 e; intro y hy; rcases List.mem_cons.1 hy with z | z
    · rw [z]; exact ⟨q.1, q.2.1⟩
    · exact h.2.2.2.2.2.2.1 y z
  · grind [updateSlot, findFirstFreeAux, findFirstFree, updateSlot_length, updateSlot_yw]
  · grind [updateSlot, findFirstFreeAux, findFirstFree, updateSlot_length, updateSlot_yw]
  · grind [updateSlot, findFirstFreeAux, findFirstFree, updateSlot_length, updateSlot_yw]
  · rw [al s _ h (by assumption)]; have := h.2.2.2.2.2.2.2.2.2.2; omega
  · omega
  · omega
  · grind [findSlot, updateSlot, noDupSlots, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_length, findSlot_gs, findSlot_gn, noDupSlots_ap_id, noDupSlots_updateSlot_id, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, updateSlot_noDupSlots_yk, findSlot_pk]
  · grind [findSlot, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_gs, findSlot_gn, findSlot_pk]
  · grind [findSlot, noDupNat, findSlot_mem, findSlot_none, findSlot_isNone, noDupNat_append, noDupNat_app, noDupNat_cat, findSlot_gs, findSlot_gn, findSlot_pk, noDupNat_tail_sq, noDupNat_dropLast_sq]
  · grind [findSlot, updateSlot, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_length, findSlot_gs, findSlot_gn, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, findSlot_pk]
  · grind [findSlot, updateSlot, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_length, findSlot_gs, findSlot_gn, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, findSlot_pk]
  · grind [findSlot, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_gs, findSlot_gn, findSlot_pk]
  · grind [findSlot, updateSlot, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_length, findSlot_gs, findSlot_gn, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, findSlot_pk]
  · grind [findSlot, updateSlot, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_length, findSlot_gs, findSlot_gn, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, findSlot_pk]
  · grind [findSlot, updateSlot, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_length, findSlot_gs, findSlot_gn, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, findSlot_pk]
  · grind [findSlot, updateSlot, countInUse, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, countInUse_updateSlot, countInUse_findSlot_le, updateSlot_length, countInUse_append, findSlot_gs, findSlot_gn, countInUse_app_add, countInUse_findSlot_fle, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, findSlot_pk]
  · omega
  · omega
  · grind [findSlot, updateSlot, noDupSlots, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_length, findSlot_gs, findSlot_gn, noDupSlots_ap_id, noDupSlots_updateSlot_id, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, updateSlot_noDupSlots_yk, findSlot_pk]
  · grind [findSlot, noDupNat, findSlot_mem, findSlot_none, findSlot_isNone, noDupNat_append, noDupNat_app, noDupNat_cat, findSlot_gs, findSlot_gn, findSlot_pk, noDupNat_tail_sq, noDupNat_dropLast_sq]
  · grind [findSlot, updateSlot, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_length, findSlot_gs, findSlot_gn, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, findSlot_pk]
  · grind [findSlot, updateSlot, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_length, findSlot_gs, findSlot_gn, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, findSlot_pk]
  · grind [findSlot, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_gs, findSlot_gn, findSlot_pk]
  · grind [findSlot, updateSlot, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_length, findSlot_gs, findSlot_gn, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, findSlot_pk]
  · grind [findSlot, updateSlot, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_length, findSlot_gs, findSlot_gn, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, findSlot_pk]
  · grind [findSlot, updateSlot, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_length, findSlot_gs, findSlot_gn, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, findSlot_pk]
  · grind [findSlot, updateSlot, countInUse, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, countInUse_updateSlot, countInUse_findSlot_le, updateSlot_length, countInUse_append, findSlot_gs, findSlot_gn, countInUse_app_add, countInUse_findSlot_fle, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, findSlot_pk]
  · omega
  · omega
  · grind [findSlot, updateSlot, noDupSlots, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_length, findSlot_gs, findSlot_gn, noDupSlots_ap_id, noDupSlots_updateSlot_id, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, updateSlot_noDupSlots_yk, findSlot_pk]
  · grind [findSlot, removeNat, noDupNat, findSlot_mem, findSlot_none, findSlot_isNone, noDupNat_append, removeNat_len_le, noDupNat_app, noDupNat_cat, findSlot_gs, findSlot_gn, findSlot_pk, noDupNat_tail_sq, noDupNat_dropLast_sq, noDupNat_removeNat_sq]
  · grind [findSlot, updateSlot, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_length, findSlot_gs, findSlot_gn, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, findSlot_pk]
  · grind [findSlot, updateSlot, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_length, findSlot_gs, findSlot_gn, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, findSlot_pk]
  · intro y hy; exact h.2.2.2.2.2.2.1 y ((rm _ _ _).1 hy).1
  · intro x hx a b
    rename_i i _ c e k
    rcases uo _ _ _ h.2.2.1 _ e x hx with g | g
    · have := (fs _ _ _ e).2; subst g; simp only [rm]; simp [this]
    · rw [rm]; have := h.2.2.2.2.2.2.2.1 x g.1 a b; rw [this]; exact ⟨fun z => ⟨z, g.2⟩, fun z => z.1⟩
  · grind [findSlot, updateSlot, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_length, findSlot_gs, findSlot_gn, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, findSlot_pk]
  · grind [findSlot, updateSlot, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_length, findSlot_gs, findSlot_gn, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, findSlot_pk]
  · grind [findSlot, updateSlot, countInUse, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, countInUse_updateSlot, countInUse_findSlot_le, updateSlot_length, countInUse_append, findSlot_gs, findSlot_gn, countInUse_app_add, countInUse_findSlot_fle, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, findSlot_pk]
theorem run_ok (ops : List DirectOp) : ∀ s, ValidDirectTable s → ValidDirectTable (runDirect s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ (iv _ _ _)
  · rename_i s i v e; exact (fg _ _ _ _ v.1 e).1
  · rename_i s i v e; exact (fg _ _ _ _ v.1 e).2.1
  · rename_i s i v e m; exact (fg _ _ _ _ v.1 e).2.2 m
  · (simp_all [mkFileSlots, findSlot, updateSlot, memNat, removeNat, noDupNat, noDupSlots, countInUse, findFirstFreeAux, findFirstFree, initDirect, stepDirect, runDirect, ValidDirectTable, directWitnessTrace, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, countInUse_updateSlot, countInUse_findSlot_le, updateSlot_length, countInUse_append, noDupNat_append, removeNat_len_le, noDupNat_app, noDupNat_cat, memNat_iff, findSlot_gs, findSlot_gn, memNat_app_or, countInUse_app_add, noDupSlots_ap_id, noDupSlots_updateSlot_id, countInUse_findSlot_fle, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, updateSlot_noDupNat_yk, updateSlot_noDupSlots_yk, findSlot_pk, noDupNat_tail_sq, noDupNat_dropLast_sq, noDupNat_removeNat_sq]; done)
  · (simp_all [mkFileSlots, findSlot, updateSlot, memNat, removeNat, noDupNat, noDupSlots, countInUse, findFirstFreeAux, findFirstFree, initDirect, stepDirect, runDirect, ValidDirectTable, directWitnessTrace, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, countInUse_updateSlot, countInUse_findSlot_le, updateSlot_length, countInUse_append, noDupNat_append, removeNat_len_le, noDupNat_app, noDupNat_cat, memNat_iff, findSlot_gs, findSlot_gn, memNat_app_or, countInUse_app_add, noDupSlots_ap_id, noDupSlots_updateSlot_id, countInUse_findSlot_fle, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, updateSlot_noDupNat_yk, updateSlot_noDupSlots_yk, findSlot_pk, noDupNat_tail_sq, noDupNat_dropLast_sq, noDupNat_removeNat_sq]; done)
  · (simp_all [mkFileSlots, findSlot, updateSlot, memNat, removeNat, noDupNat, noDupSlots, countInUse, findFirstFreeAux, findFirstFree, initDirect, stepDirect, runDirect, ValidDirectTable, directWitnessTrace, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, countInUse_updateSlot, countInUse_findSlot_le, updateSlot_length, countInUse_append, noDupNat_append, removeNat_len_le, noDupNat_app, noDupNat_cat, memNat_iff, findSlot_gs, findSlot_gn, memNat_app_or, countInUse_app_add, noDupSlots_ap_id, noDupSlots_updateSlot_id, countInUse_findSlot_fle, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, updateSlot_noDupNat_yk, updateSlot_noDupSlots_yk, findSlot_pk, noDupNat_tail_sq, noDupNat_dropLast_sq, noDupNat_removeNat_sq]; done)
  · rename_i s i c v e k m; simp only [stepDirect, e, k, if_true] at m; exact ((rm _ _ _).1 m).2 rfl
  · (simp_all [mkFileSlots, findSlot, updateSlot, memNat, removeNat, noDupNat, noDupSlots, countInUse, findFirstFreeAux, findFirstFree, initDirect, stepDirect, runDirect, ValidDirectTable, directWitnessTrace, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, countInUse_updateSlot, countInUse_findSlot_le, updateSlot_length, countInUse_append, noDupNat_append, removeNat_len_le, noDupNat_app, noDupNat_cat, memNat_iff, findSlot_gs, findSlot_gn, memNat_app_or, countInUse_app_add, noDupSlots_ap_id, noDupSlots_updateSlot_id, countInUse_findSlot_fle, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, updateSlot_noDupNat_yk, updateSlot_noDupSlots_yk, findSlot_pk, noDupNat_tail_sq, noDupNat_dropLast_sq, noDupNat_removeNat_sq]; done)
  · grind [ValidDirectTable, stepDirect, mkFileSlots, findSlot, updateSlot, memNat, removeNat, noDupNat, noDupSlots, countInUse, findFirstFreeAux, findFirstFree, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, countInUse_updateSlot, countInUse_findSlot_le, updateSlot_length, countInUse_append, noDupNat_append, removeNat_len_le, noDupNat_app, noDupNat_cat, memNat_iff, findSlot_gs, findSlot_gn, memNat_app_or, countInUse_app_add, noDupSlots_ap_id, noDupSlots_updateSlot_id, countInUse_findSlot_fle, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, updateSlot_noDupNat_yk, updateSlot_noDupSlots_yk, findSlot_pk, noDupNat_tail_sq, noDupNat_dropLast_sq, noDupNat_removeNat_sq]
  · grind [ValidDirectTable, stepDirect, mkFileSlots, findSlot, updateSlot, memNat, removeNat, noDupNat, noDupSlots, countInUse, findFirstFreeAux, findFirstFree, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, countInUse_updateSlot, countInUse_findSlot_le, updateSlot_length, countInUse_append, noDupNat_append, removeNat_len_le, noDupNat_app, noDupNat_cat, memNat_iff, findSlot_gs, findSlot_gn, memNat_app_or, countInUse_app_add, noDupSlots_ap_id, noDupSlots_updateSlot_id, countInUse_findSlot_fle, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, updateSlot_noDupNat_yk, updateSlot_noDupSlots_yk, findSlot_pk, noDupNat_tail_sq, noDupNat_dropLast_sq, noDupNat_removeNat_sq]
  · grind [ValidDirectTable, stepDirect, mkFileSlots, findSlot, updateSlot, memNat, removeNat, noDupNat, noDupSlots, countInUse, findFirstFreeAux, findFirstFree, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, countInUse_updateSlot, countInUse_findSlot_le, updateSlot_length, countInUse_append, noDupNat_append, removeNat_len_le, noDupNat_app, noDupNat_cat, memNat_iff, findSlot_gs, findSlot_gn, memNat_app_or, countInUse_app_add, noDupSlots_ap_id, noDupSlots_updateSlot_id, countInUse_findSlot_fle, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, updateSlot_noDupNat_yk, updateSlot_noDupSlots_yk, findSlot_pk, noDupNat_tail_sq, noDupNat_dropLast_sq, noDupNat_removeNat_sq]
  · grind [ValidDirectTable, stepDirect, mkFileSlots, findSlot, updateSlot, memNat, removeNat, noDupNat, noDupSlots, countInUse, findFirstFreeAux, findFirstFree, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, countInUse_updateSlot, countInUse_findSlot_le, updateSlot_length, countInUse_append, noDupNat_append, removeNat_len_le, noDupNat_app, noDupNat_cat, memNat_iff, findSlot_gs, findSlot_gn, memNat_app_or, countInUse_app_add, noDupSlots_ap_id, noDupSlots_updateSlot_id, countInUse_findSlot_fle, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, updateSlot_noDupNat_yk, updateSlot_noDupSlots_yk, findSlot_pk, noDupNat_tail_sq, noDupNat_dropLast_sq, noDupNat_removeNat_sq]
  · grind [ValidDirectTable, stepDirect, mkFileSlots, findSlot, updateSlot, memNat, removeNat, noDupNat, noDupSlots, countInUse, findFirstFreeAux, findFirstFree, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, countInUse_updateSlot, countInUse_findSlot_le, updateSlot_length, countInUse_append, noDupNat_append, removeNat_len_le, noDupNat_app, noDupNat_cat, memNat_iff, findSlot_gs, findSlot_gn, memNat_app_or, countInUse_app_add, noDupSlots_ap_id, noDupSlots_updateSlot_id, countInUse_findSlot_fle, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, updateSlot_noDupNat_yk, updateSlot_noDupSlots_yk, findSlot_pk, noDupNat_tail_sq, noDupNat_dropLast_sq, noDupNat_removeNat_sq]
  · grind [ValidDirectTable, stepDirect, mkFileSlots, findSlot, updateSlot, memNat, removeNat, noDupNat, noDupSlots, countInUse, findFirstFreeAux, findFirstFree, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, countInUse_updateSlot, countInUse_findSlot_le, updateSlot_length, countInUse_append, noDupNat_append, removeNat_len_le, noDupNat_app, noDupNat_cat, memNat_iff, findSlot_gs, findSlot_gn, memNat_app_or, countInUse_app_add, noDupSlots_ap_id, noDupSlots_updateSlot_id, countInUse_findSlot_fle, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, updateSlot_noDupNat_yk, updateSlot_noDupSlots_yk, findSlot_pk, noDupNat_tail_sq, noDupNat_dropLast_sq, noDupNat_removeNat_sq]
  · grind [ValidDirectTable, stepDirect, mkFileSlots, findSlot, updateSlot, memNat, removeNat, noDupNat, noDupSlots, countInUse, findFirstFreeAux, findFirstFree, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, countInUse_updateSlot, countInUse_findSlot_le, updateSlot_length, countInUse_append, noDupNat_append, removeNat_len_le, noDupNat_app, noDupNat_cat, memNat_iff, findSlot_gs, findSlot_gn, memNat_app_or, countInUse_app_add, noDupSlots_ap_id, noDupSlots_updateSlot_id, countInUse_findSlot_fle, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, updateSlot_noDupNat_yk, updateSlot_noDupSlots_yk, findSlot_pk, noDupNat_tail_sq, noDupNat_dropLast_sq, noDupNat_removeNat_sq]
  · grind [ValidDirectTable, stepDirect, mkFileSlots, findSlot, updateSlot, memNat, removeNat, noDupNat, noDupSlots, countInUse, findFirstFreeAux, findFirstFree, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, countInUse_updateSlot, countInUse_findSlot_le, updateSlot_length, countInUse_append, noDupNat_append, removeNat_len_le, noDupNat_app, noDupNat_cat, memNat_iff, findSlot_gs, findSlot_gn, memNat_app_or, countInUse_app_add, noDupSlots_ap_id, noDupSlots_updateSlot_id, countInUse_findSlot_fle, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, updateSlot_noDupNat_yk, updateSlot_noDupSlots_yk, findSlot_pk, noDupNat_tail_sq, noDupNat_dropLast_sq, noDupNat_removeNat_sq]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
