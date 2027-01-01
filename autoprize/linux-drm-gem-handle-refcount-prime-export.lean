/-
  AutoPrize (autoprize.org), problem linux-drm-gem-handle-refcount-prime-export
  Accepted 2026-12-31, proof id 61213, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getObj_mem (k : Nat) (l : List GemObj) (e : GemObj) (h : getObj k l = some e) : e ∈ l ∧ e.objId = k := by
  induction l <;> first | grind [getObj] | grind (splits := 20) [getObj, Option.isSome]
theorem getObj_none (k : Nat) (l : List GemObj) (h : getObj k l = none) : ∀ e ∈ l, e.objId ≠ k := by
  induction l <;> first | grind [getObj] | grind (splits := 20) [getObj, Option.isSome]
theorem getObj_isNone (k : Nat) (l : List GemObj) (h : (getObj k l).isSome = false) : getObj k l = none := by
  induction l <;> first | grind [getObj, Option.isSome] | grind (splits := 20) [getObj, Option.isSome, Option.isSome]
theorem updateObj_mem (k : Nat) (fn : GemObj → GemObj) (l : List GemObj) (x : GemObj) (h : x ∈ updateObj k fn l) : x ∈ l ∨ ∃ e, getObj k l = some e ∧ x = fn e := by
  induction l <;> first | grind [getObj, updateObj] | grind (splits := 20) [getObj, updateObj, Option.isSome]
theorem updateObj_same (k : Nat) (fn : GemObj → GemObj) (l : List GemObj) (hf : ∀ e, (fn e).objId = e.objId) : getObj k (updateObj k fn l) = (getObj k l).map fn := by
  induction l <;> first | grind [getObj, updateObj] | grind (splits := 20) [getObj, updateObj, Option.isSome]
theorem updateObj_other (k j : Nat) (fn : GemObj → GemObj) (l : List GemObj) (hf : ∀ e, (fn e).objId = e.objId) (h : j ≠ k) : getObj j (updateObj k fn l) = getObj j l := by
  induction l <;> first | grind [getObj, updateObj] | grind (splits := 20) [getObj, updateObj, Option.isSome]
theorem countFreed_updateObj (k : Nat) (fn : GemObj → GemObj) (l : List GemObj) (e : GemObj) (h : getObj k l = some e) : countFreed (updateObj k fn l) + ((if e.freed then 1 else 0)) = countFreed l + ((if (fn e).freed then 1 else 0)) := by
  induction l <;> first | grind [getObj, updateObj, countFreed] | grind (splits := 20) [getObj, updateObj, countFreed, Option.isSome]
theorem countLive_updateObj (k : Nat) (fn : GemObj → GemObj) (l : List GemObj) (e : GemObj) (h : getObj k l = some e) : countLive (updateObj k fn l) + ((if !e.freed then 1 else 0)) = countLive l + ((if !(fn e).freed then 1 else 0)) := by
  induction l <;> first | grind [getObj, updateObj, countLive] | grind (splits := 20) [getObj, updateObj, countLive, Option.isSome]
theorem countFreed_getObj_le (k : Nat) (l : List GemObj) (e : GemObj) (h : getObj k l = some e) : ((if e.freed then 1 else 0)) ≤ countFreed l := by
  induction l <;> first | grind [getObj, countFreed] | grind (splits := 20) [getObj, countFreed, Option.isSome]
theorem countLive_getObj_le (k : Nat) (l : List GemObj) (e : GemObj) (h : getObj k l = some e) : ((if !e.freed then 1 else 0)) ≤ countLive l := by
  induction l <;> first | grind [getObj, countLive] | grind (splits := 20) [getObj, countLive, Option.isSome]
theorem updateObj_length (k : Nat) (fn : GemObj → GemObj) (l : List GemObj) : (updateObj k fn l).length = l.length := by
  induction l <;> first | grind [updateObj] | grind (splits := 20) [updateObj, Option.isSome]
theorem countFreed_append (l m : List GemObj) : countFreed (l ++ m) = countFreed l + countFreed m := by
  induction l <;> first | grind [countFreed] | grind (splits := 20) [countFreed, Option.isSome]
theorem countLive_append (l m : List GemObj) : countLive (l ++ m) = countLive l + countLive m := by
  induction l <;> first | grind [countLive] | grind (splits := 20) [countLive, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getObj_gs (oid : Nat) (l : List GemObj) (x : GemObj) (h : getObj oid l = some x) : x ∈ l ∧ (x.objId == oid) := by
  induction l <;> first | grind [getObj] | grind (splits := 20) [getObj, Option.isSome]
theorem getObj_gn (oid : Nat) (l : List GemObj) (h : getObj oid l = none) : ∀ x ∈ l, ¬(x.objId == oid) := by
  induction l <;> first | grind [getObj] | grind (splits := 20) [getObj, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem countFreed_app_add  (l m : List GemObj) : countFreed  (l ++ m) = countFreed  l + countFreed  m := by
  induction l <;> first | grind [countFreed] | grind (splits := 20) [countFreed, Option.isSome]
theorem countLive_app_add  (l m : List GemObj) : countLive  (l ++ m) = countLive  l + countLive  m := by
  induction l <;> first | grind [countLive] | grind (splits := 20) [countLive, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_objId_ap_id (a : GemObj) (l : List GemObj) (h : NoDupNat (l.map (·.objId))) (h2 : ∀ x ∈ l, x.objId ≠ a.objId) : NoDupNat ((l ++ [a]).map (·.objId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateObj_objId_s_hh (oid : Nat) (f : GemObj → GemObj) (l : List GemObj) (hf_f : ∀ x, (f x).objId = x.objId) : ((updateObj oid f l).map (·.objId)).Sublist (l.map (·.objId)) := by
  induction l with
  | nil => simp [updateObj]
  | cons a0 t ih =>
    simp only [updateObj, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_objId_updateObj_id (oid : Nat) (f : GemObj → GemObj) (l : List GemObj) (hf_f : ∀ x, (f x).objId = x.objId) (h : NoDupNat (l.map (·.objId))) : NoDupNat ((updateObj oid f l).map (·.objId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateObj_objId_s_hh oid f l hf_f)
theorem countFreed_getObj_fle  (k0 : Nat) (l0 : List GemObj) (e0 : GemObj) (h : getObj k0 l0 = some e0) : (if e0.freed then 1 else 0) ≤ countFreed l0 := by
  induction l0 with
  | nil => simp [getObj] at h
  | cons a0 t0 ih =>
    simp only [getObj] at h; split at h
    · cases h; simp only [countFreed]; omega
    · have := ih h; simp only [countFreed]; omega
theorem countLive_getObj_fle  (k0 : Nat) (l0 : List GemObj) (e0 : GemObj) (h : getObj k0 l0 = some e0) : (if !e0.freed then 1 else 0) ≤ countLive l0 := by
  induction l0 with
  | nil => simp [getObj] at h
  | cons a0 t0 ih =>
    simp only [getObj] at h; split at h
    · cases h; simp only [countLive]; omega
    · have := ih h; simp only [countLive]; omega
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
theorem NoDupNat_GemObj_objId_uq_hh (l : List GemObj) (hn : NoDupNat (l.map (·.objId))) (x y : GemObj) (hx : x ∈ l) (hy : y ∈ l) (e : x.objId = y.objId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_GemObj_objId_ax_hh (l : List GemObj) (a : GemObj) (hn : NoDupNat (l.map (·.objId))) (h : ∀ y ∈ l, y.objId ≠ a.objId) : NoDupNat ((l ++ [a]).map (·.objId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updateObj_yw (oid0 : Nat) (f0 : GemObj → GemObj) (l : List GemObj) (x : GemObj) (h : x ∈ updateObj oid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.objId = oid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateObj] at h
  | cons a0 t ih => simp only [updateObj] at h; grind
theorem updateObj_yz_hh (oid0 : Nat) (f0 : GemObj → GemObj) (l : List GemObj) (h : ∀ y ∈ l, y.objId ≠ oid0) : updateObj oid0 f0 l = l := by
  induction l with
  | nil => simp [updateObj]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateObj, *]
theorem updateObj_objId_yk_hh (oid0 : Nat) (f0 : GemObj → GemObj) (l : List GemObj) (hf : ∀ y, (f0 y).objId = y.objId) (hn : (l.map (·.objId)).Nodup) (x : GemObj) (h : x ∈ updateObj oid0 f0 l) : (x ∈ l ∧ x.objId ≠ oid0) ∨ ∃ y ∈ l, y.objId = oid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateObj] at h
  | cons a0 t ih => have hz := updateObj_yz_hh oid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateObj] at h; grind
theorem countFreed_updateObj_ym_hh  (oid0 : Nat) (f0 : GemObj → GemObj) (l : List GemObj) (e : GemObj) (hn : (l.map (·.objId)).Nodup) (hm : e ∈ l) (hk : e.objId = oid0) : countFreed  (updateObj oid0 f0 l) + countFreed  [e] = countFreed  l + countFreed  [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateObj_yz_hh oid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateObj, countFreed, w, hk]; try omega
    · have := i g; have c : ¬ (a0.objId = oid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateObj, countFreed, c] at *; omega
theorem countFreed_updateObj_NoDupNat_yp_hh  (oid0 : Nat) (f0 : GemObj → GemObj) (l : List GemObj) (e : GemObj) (hn : NoDupNat (l.map (·.objId))) (hm : e ∈ l) (hk : e.objId = oid0) : countFreed  (updateObj oid0 f0 l) + countFreed  [e] = countFreed  l + countFreed  [f0 e] := by
  rw [NoDupNat_n_hh] at hn; exact countFreed_updateObj_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countFreed_updateObj_NoDupNat_yp_hh => countFreed  (updateObj oid0 f0 l), e ∈ l
theorem countLive_updateObj_ym_hh  (oid0 : Nat) (f0 : GemObj → GemObj) (l : List GemObj) (e : GemObj) (hn : (l.map (·.objId)).Nodup) (hm : e ∈ l) (hk : e.objId = oid0) : countLive  (updateObj oid0 f0 l) + countLive  [e] = countLive  l + countLive  [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateObj_yz_hh oid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateObj, countLive, w, hk]; try omega
    · have := i g; have c : ¬ (a0.objId = oid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateObj, countLive, c] at *; omega
theorem countLive_updateObj_NoDupNat_yp_hh  (oid0 : Nat) (f0 : GemObj → GemObj) (l : List GemObj) (e : GemObj) (hn : NoDupNat (l.map (·.objId))) (hm : e ∈ l) (hk : e.objId = oid0) : countLive  (updateObj oid0 f0 l) + countLive  [e] = countLive  l + countLive  [f0 e] := by
  rw [NoDupNat_n_hh] at hn; exact countLive_updateObj_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countLive_updateObj_NoDupNat_yp_hh => countLive  (updateObj oid0 f0 l), e ∈ l
theorem updateObj_getObj_fs (oid0 : Nat) (f0 : GemObj → GemObj) (l : List GemObj) (hf : ∀ y, (f0 y).objId = y.objId) : getObj oid0 (updateObj oid0 f0 l) = (getObj oid0 l).map f0 := by
  induction l with
  | nil => simp [updateObj, getObj]
  | cons a0 t ih => by_cases c : a0.objId = oid0 <;> simp [updateObj, getObj, c, hf, ih]
theorem updateObj_getObj_fo (oid0 : Nat) (f0 : GemObj → GemObj) (l : List GemObj) (j : Nat) (hf : ∀ y, (f0 y).objId = y.objId) (hj : j ≠ oid0) : getObj j (updateObj oid0 f0 l) = getObj j l := by
  induction l with
  | nil => simp [updateObj, getObj]
  | cons a0 t ih => by_cases c : a0.objId = oid0 <;> by_cases c2 : a0.objId = j <;> first | (simp [updateObj, getObj, c, c2, hf, ih]; done) | (simp [updateObj, getObj, c, c2, hf, ih] <;> simp_all; done) | grind [updateObj, getObj]
theorem updateObj_NoDupNat_yi_hh (oid0 : Nat) (f0 : GemObj → GemObj) (l : List GemObj) (y : GemObj) (hn : NoDupNat (l.map (·.objId))) (h : y ∈ l) : (y ∈ updateObj oid0 f0 l ∧ y.objId ≠ oid0) ∨ (f0 y ∈ updateObj oid0 f0 l ∧ y.objId = oid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateObj_yz_hh oid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.objId = oid0
      · exact Or.inr ⟨by simp [updateObj, c], c⟩
      · exact Or.inl ⟨by simp [updateObj, c], c⟩
    · by_cases c : a0.objId = oid0
      · have e : y.objId ≠ oid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateObj, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateObj, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateObj, c, q.1], q.2⟩
grind_pattern updateObj_NoDupNat_yi_hh => updateObj oid0 f0 l, y ∈ l
theorem updateObj_NoDupNat_ye_hh (oid0 : Nat) (f0 : GemObj → GemObj) (l : List GemObj) (e x : GemObj) (hf : ∀ y, (f0 y).objId = y.objId) (hn : NoDupNat (l.map (·.objId))) (hm : e ∈ l) (hk : e.objId = oid0) (h : x ∈ updateObj oid0 f0 l) : (x ∈ l ∧ x.objId ≠ oid0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateObj_objId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_GemObj_objId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateObj_NoDupNat_ye_hh => x ∈ updateObj oid0 f0 l, e ∈ l
theorem updateObj_NoDupNat_yk (oid0 : Nat) (f0 : GemObj → GemObj) (l : List GemObj) (hf : ∀ y, (f0 y).objId = y.objId) (hn : NoDupNat (l.map (·.objId))) (x : GemObj) (h : x ∈ updateObj oid0 f0 l) : (x ∈ l ∧ x.objId ≠ oid0) ∨ ∃ y ∈ l, y.objId = oid0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateObj_objId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getObj_pk_hh (oid0 : Nat) (l : List GemObj) (e : GemObj) (h : getObj oid0 l = some e) : e ∈ l ∧ (e.objId == oid0) := by
  induction l generalizing e with
  | nil => simp [getObj] at h
  | cons a0 t ih => first | grind [getObj] | (simp only [getObj] at h; (repeat' split at h) <;> grind)
grind_pattern getObj_pk_hh => getObj oid0 l, some e
theorem getObj_pk (oid0 : Nat) (l : List GemObj) (e : GemObj) (h : getObj oid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getObj] at h
  | cons a0 t ih => first | grind [getObj] | (simp only [getObj] at h; (repeat' split at h) <;> grind)
theorem countFreed_ml_hh  (l : List GemObj) (e : GemObj) (h : e ∈ l) : countFreed  [e] ≤ countFreed  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countFreed]; omega
                    · have := ih g; simp only [countFreed] at *; omega
grind_pattern countFreed_ml_hh => countFreed  l, e ∈ l
theorem countLive_ml_hh  (l : List GemObj) (e : GemObj) (h : e ∈ l) : countLive  [e] ≤ countLive  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countLive]; omega
                    · have := ih g; simp only [countLive] at *; omega
grind_pattern countLive_ml_hh => countLive  l, e ∈ l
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
def cn (g : GemObj → Nat) : List GemObj → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : GemObj → Nat) (l : List GemObj) (x : GemObj) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem ku (i : Nat) (f : GemObj → GemObj) (l : List GemObj) (p : GemObj) (h : getObj i l = some p) (n : NoDupNat (l.map (·.objId))) (hk : (f p).objId = p.objId) : (p ∈ l ∧ p.objId = i) ∧ (updateObj i f l).map (·.objId) = l.map (·.objId) ∧ (∀ x ∈ updateObj i f l, x = f p ∨ (x ∈ l ∧ x.objId ≠ i)) ∧ (∀ g : GemObj → Nat, cn g (updateObj i f l) + g p = cn g l + g (f p)) ∧ getObj i (updateObj i f l) = some (f p) ∧ f p ∈ updateObj i f l ∧ ∀ y ∈ l, y.objId ≠ i → y ∈ updateObj i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getObj] at h; simp only [updateObj]; split at h
    · rename_i z; cases h; have z' : p.objId = i := by simpa using z
      rw [if_pos z]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [getObj]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.objId ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [getObj]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem gn (i : Nat) (l : List GemObj) (h : getObj i l = none) : ∀ r ∈ l, r.objId ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getObj] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List GemObj) (h : getObj i l = none) : i ∉ l.map (·.objId) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem mf (l : List GemObj) (h : NoDupNat (l.map (·.objId))) (d : GemObj) (m : d ∈ l) : getObj d.objId l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [getObj]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
def fr (o : GemObj) : Nat := if o.freed then 1 else 0
theorem s1 (l : List GemObj) : countFreed l = cn fr l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [countFreed, cn, ih, fr]
theorem ll (l : List GemObj) : countLive l + countFreed l = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [countLive, countFreed, List.length_cons]; cases a.freed <;> simp <;> omega
def B (o : GemObj) : Prop := o.refcount = o.handleCount + o.kernRefs + (if o.dmaBufExported then 1 else 0) ∧ o.handleCount ≤ o.refcount ∧ (o.freed = true ↔ o.refcount = 0) ∧ (o.freed = true → o.freeCount = 1 ∧ o.handleCount = 0 ∧ o.kernRefs = 0 ∧ o.dmaBufExported = false) ∧ (o.freed = false → o.freeCount = 0 ∧ o.refcount ≥ 1)
theorem dr (o : GemObj) (a : o.freed = false) (b : o.freeCount = 0) (c : o.refcount = o.handleCount + o.kernRefs + (if o.dmaBufExported then 1 else 0) + 1) : B (decRefObj o) ∧ (decRefObj o).objId = o.objId := by
  obtain ⟨id, h, k, r, d, f, n⟩ := o; (try dsimp only at a b c); subst a; subst b; simp only [decRefObj]; split
  · rename_i z; simp only [beq_iff_eq] at z; refine ⟨⟨?_, ?_, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => ⟨rfl, ?_, ?_, ?_⟩, fun k => (by cases k)⟩, rfl⟩ <;> (try dsimp only) <;> cases d <;> simp at c ⊢ <;> omega
  · rename_i z; simp only [beq_iff_eq] at z; refine ⟨⟨?_, ?_, ⟨fun k => (by cases k), fun k => absurd k z⟩, fun k => (by cases k), fun _ => ⟨rfl, Nat.pos_of_ne_zero z⟩⟩, rfl⟩ <;> (try dsimp only) <;> cases d <;> simp at c ⊢ <;> omega
theorem up (s : GemState) (h : ValidGem s) (i : Nat) (p : GemObj) (e : getObj i s.objs = some p) (f : GemObj → GemObj) (hk : (f p).objId = p.objId) (v : B p → B (f p)) (T : Nat) (E : T + fr p = s.freedObjCount + fr (f p)) (a b c : Nat) : ValidGem ⟨updateObj i f s.objs, T, a, b, c⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := h; obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku i f _ p e h1 hk; have c1 := a4 fr; rw [s1] at h2
  have t : countFreed (updateObj i f s.objs) = T := by rw [s1]; omega
  exact ⟨by (try dsimp only); rw [a2]; exact h1, t, by (try dsimp only); rw [← t]; exact ll _, fun x m => (a3 x m).elim (fun q => by rw [q]; exact v (h4 p a1)) fun q => h4 x q.1⟩
theorem step_ok (s : GemState) (o : GemOp) (h : ValidGem s) : ValidGem (stepGem s o) := by
  have ⟨h1, h2, h3, h4⟩ := h
  have M : ∀ a m, getObj a s.objs = some m → m ∈ s.objs := fun a m e => (ku a id _ m e h1 rfl).1.1
  cases o with
  | createObj i =>
    simp only [stepGem]; split
    · exact h
    · rename_i z
      have t : countFreed (s.objs ++ [⟨i, 0, 1, 1, false, false, 0⟩]) = s.freedObjCount := by rw [s1, ca, ← s1]; exact h2
      refine ⟨by (try dsimp only); rw [List.map_append]; exact na _ _ h1 (gk _ _ (oi _ (Bool.eq_false_iff.2 z))), t, by (try dsimp only); rw [← t]; exact ll _, fun x m => ?_⟩
      rcases List.mem_append.1 m with m | m
      · exact h4 x m
      · rw [List.mem_singleton.1 m]; exact ⟨rfl, Nat.zero_le _, ⟨fun k => (by cases k), fun k => (by cases k)⟩, fun k => (by cases k), fun _ => ⟨rfl, Nat.le_refl _⟩⟩
  | createHandle i =>
    simp only [stepGem]; split
    · rename_i o e; split
      · exact h
      · rename_i z; exact up s h i o e _ (by rfl) (fun w => ⟨by have := w.1; (try dsimp only); omega, by have := w.2.1; (try dsimp only); omega, ⟨fun k => absurd k z, fun k => absurd k (Nat.succ_ne_zero _)⟩, fun k => absurd k z, fun k => ⟨(w.2.2.2.2 k).1, Nat.succ_le_succ (Nat.zero_le _)⟩⟩) _ (by rfl) _ _ _
    · exact h
  | kernGet i =>
    simp only [stepGem]; split
    · rename_i o e; split
      · exact h
      · rename_i z; exact up s h i o e _ (by rfl) (fun w => ⟨by have := w.1; (try dsimp only); omega, by have := w.2.1; (try dsimp only); omega, ⟨fun k => absurd k z, fun k => absurd k (Nat.succ_ne_zero _)⟩, fun k => absurd k z, fun k => ⟨(w.2.2.2.2 k).1, Nat.succ_le_succ (Nat.zero_le _)⟩⟩) _ (by rfl) _ _ _
    · exact h
  | deleteHandle i =>
    simp only [stepGem]; split
    · rename_i o e; have w := h4 o (M _ _ e); split
      · exact h
      · rename_i z; simp only [Bool.or_eq_true, not_or, beq_iff_eq] at z; have q := dr { o with handleCount := o.handleCount - 1 } (by simpa using z.1) (w.2.2.2.2 (by simpa using z.1)).1 (by have := w.1; have := z.2; (try dsimp only); omega)
        refine up s h i o e _ q.2 (fun _ => q.1) _ ?_ _ _ _
        rw [show fr o = 0 from if_neg z.1]; rfl
    · exact h
  | kernPut i =>
    simp only [stepGem]; split
    · rename_i o e; have w := h4 o (M _ _ e); split
      · exact h
      · rename_i z; simp only [Bool.or_eq_true, not_or, beq_iff_eq] at z; have q := dr { o with kernRefs := o.kernRefs - 1 } (by simpa using z.1) (w.2.2.2.2 (by simpa using z.1)).1 (by have := w.1; have := z.2; (try dsimp only); omega)
        refine up s h i o e _ q.2 (fun _ => q.1) _ ?_ _ _ _
        rw [show fr o = 0 from if_neg z.1]; rfl
    · exact h
  | primeRelease i =>
    simp only [stepGem]; split
    · rename_i o e; have w := h4 o (M _ _ e); split
      · exact h
      · rename_i z; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at z; have q := dr { o with dmaBufExported := false } (by simpa using z.1) (w.2.2.2.2 (by simpa using z.1)).1 (by have := w.1; have := z.2; have t := w.1; rw [z.2] at t; simp only [if_true] at t; simp only [Bool.false_eq_true, if_false]; omega)
        refine up s h i o e _ q.2 (fun _ => q.1) _ ?_ _ _ _
        rw [show fr o = 0 from if_neg z.1]; rfl
    · exact h
  | primeExport i =>
    simp only [stepGem]; split
    · rename_i o e; split
      · exact h
      · rename_i z; simp only [Bool.or_eq_true, not_or] at z; split
        · exact h
        · rename_i y; exact up s h i o e _ (by rfl) (fun w => ⟨by have := w.1; rw [if_neg y] at this; simp only [if_true]; omega, by have := w.2.1; (try dsimp only); omega, ⟨fun k => absurd k z.1, fun k => absurd k (Nat.succ_ne_zero _)⟩, fun k => absurd k z.1, fun k => ⟨(w.2.2.2.2 k).1, Nat.succ_le_succ (Nat.zero_le _)⟩⟩) _ (by rfl) _ _ _
    · exact h
theorem cA (s : GemState) (o : GemObj) (h : ValidGem s) (m : o ∈ s.objs) (a : o.freed = false) (b : o.handleCount = 1) (c : o.kernRefs = 0) (d : o.dmaBufExported = true) : (stepGem s (.deleteHandle o.objId)).freedObjCount = s.freedObjCount ∧ ∃ x ∈ (stepGem s (.deleteHandle o.objId)).objs, x.objId = o.objId ∧ x.handleCount = 0 ∧ x.refcount = 1 ∧ x.freed = false := by
  have r := (h.2.2.2 o m).1; rw [b, c, d] at r; simp only [if_true] at r
  have q : decRefObj { o with handleCount := o.handleCount - 1 } = { o with handleCount := o.handleCount - 1, refcount := 1 } := by simp [decRefObj, r]
  simp only [stepGem, mf _ h.1 o m]; rw [if_neg (by simp [a, b]), q]
  exact ⟨by simp [a], _, (ku _ (fun _ => { o with handleCount := o.handleCount - 1, refcount := 1 }) _ o (mf _ h.1 o m) h.1 rfl).2.2.2.2.2.1, rfl, by simp [b], rfl, a⟩
theorem cB (s : GemState) (o : GemObj) (h : ValidGem s) (m : o ∈ s.objs) (a : o.freed = false) (b : o.handleCount = 0) (c : o.kernRefs = 0) (d : o.dmaBufExported = true) : (stepGem s (.primeRelease o.objId)).freedObjCount = s.freedObjCount + 1 ∧ ∃ x ∈ (stepGem s (.primeRelease o.objId)).objs, x.objId = o.objId ∧ x.refcount = 0 ∧ x.freed = true ∧ x.freeCount = 1 := by
  have r := (h.2.2.2 o m).1; rw [b, c, d] at r; simp only [if_true] at r; have f := ((h.2.2.2 o m).2.2.2.2 a).1
  have q : decRefObj { o with dmaBufExported := false } = { o with dmaBufExported := false, refcount := 0, freed := true, freeCount := o.freeCount + 1 } := by simp [decRefObj, r]
  simp only [stepGem, mf _ h.1 o m]; rw [if_neg (by simp [a, d]), q]
  exact ⟨by simp, _, (ku _ (fun _ => { o with dmaBufExported := false, refcount := 0, freed := true, freeCount := o.freeCount + 1 }) _ o (mf _ h.1 o m) h.1 rfl).2.2.2.2.2.1, rfl, rfl, rfl, by simp [f]⟩
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint cn
--nohint ca
--nohint ku
--nohint gn
--nohint gk
--nohint mf
--nohint fr
--nohint s1
--nohint ll
--nohint B
--nohint dr
--nohint up
--nohint cA
--nohint cB



theorem run_ok (ops : List GemOp) : ∀ s, ValidGem s → ValidGem (runGem s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidGem (initGem ) := by
  first | (simp [ValidGem, initGem, NoDupNat, getObj, updateObj, countFreed, countLive, decRefObj, getObj_mem, getObj_none, getObj_isNone, updateObj_mem, updateObj_same, updateObj_other, countFreed_updateObj, countLive_updateObj, countFreed_getObj_le, countLive_getObj_le, updateObj_length, countFreed_append, countLive_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getObj_gs, getObj_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countFreed_app_add, countLive_app_add, NoDupNat_objId_ap_id, NoDupNat_objId_updateObj_id, countFreed_getObj_fle, countLive_getObj_fle, updateObj_yw, updateObj_getObj_fs, updateObj_getObj_fo, updateObj_NoDupNat_yk, getObj_pk]; done) | grind [ValidGem, initGem, NoDupNat, getObj, updateObj, countFreed, countLive, decRefObj, getObj_mem, getObj_none, getObj_isNone, updateObj_mem, updateObj_same, updateObj_other, countFreed_updateObj, countLive_updateObj, countFreed_getObj_le, countLive_getObj_le, updateObj_length, countFreed_append, countLive_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getObj_gs, getObj_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countFreed_app_add, countLive_app_add, NoDupNat_objId_ap_id, NoDupNat_objId_updateObj_id, countFreed_getObj_fle, countLive_getObj_fle, updateObj_yw, updateObj_getObj_fs, updateObj_getObj_fo, updateObj_NoDupNat_yk, getObj_pk] | (simp [ValidGem, initGem, NoDupNat, getObj, updateObj, countFreed, countLive, decRefObj, getObj_mem, getObj_none, getObj_isNone, updateObj_mem, updateObj_same, updateObj_other, countFreed_updateObj, countLive_updateObj, countFreed_getObj_le, countLive_getObj_le, updateObj_length, countFreed_append, countLive_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getObj_gs, getObj_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countFreed_app_add, countLive_app_add, NoDupNat_objId_ap_id, NoDupNat_objId_updateObj_id, countFreed_getObj_fle, countLive_getObj_fle, updateObj_yw, updateObj_getObj_fs, updateObj_getObj_fo, updateObj_NoDupNat_yk, getObj_pk]; omega)
theorem reach_ok  (ops : List GemOp) : ValidGem (runGem (initGem ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runGem (initGem ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidGem, initGem, NoDupNat, getObj, updateObj, countFreed, countLive, decRefObj, getObj_mem, getObj_none, getObj_isNone, updateObj_mem, updateObj_same, updateObj_other, countFreed_updateObj, countLive_updateObj, countFreed_getObj_le, countLive_getObj_le, updateObj_length, countFreed_append, countLive_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getObj_gs, getObj_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countFreed_app_add, countLive_app_add, NoDupNat_objId_ap_id, NoDupNat_objId_updateObj_id, countFreed_getObj_fle, countLive_getObj_fle, updateObj_yw, updateObj_getObj_fs, updateObj_getObj_fo, updateObj_NoDupNat_yk, getObj_pk]; done) | grind [ValidGem, initGem, NoDupNat, getObj, updateObj, countFreed, countLive, decRefObj, getObj_mem, getObj_none, getObj_isNone, updateObj_mem, updateObj_same, updateObj_other, countFreed_updateObj, countLive_updateObj, countFreed_getObj_le, countLive_getObj_le, updateObj_length, countFreed_append, countLive_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getObj_gs, getObj_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countFreed_app_add, countLive_app_add, NoDupNat_objId_ap_id, NoDupNat_objId_updateObj_id, countFreed_getObj_fle, countLive_getObj_fle, updateObj_yw, updateObj_getObj_fs, updateObj_getObj_fo, updateObj_NoDupNat_yk, getObj_pk] | (simp [ValidGem, initGem, NoDupNat, getObj, updateObj, countFreed, countLive, decRefObj, getObj_mem, getObj_none, getObj_isNone, updateObj_mem, updateObj_same, updateObj_other, countFreed_updateObj, countLive_updateObj, countFreed_getObj_le, countLive_getObj_le, updateObj_length, countFreed_append, countLive_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getObj_gs, getObj_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countFreed_app_add, countLive_app_add, NoDupNat_objId_ap_id, NoDupNat_objId_updateObj_id, countFreed_getObj_fle, countLive_getObj_fle, updateObj_yw, updateObj_getObj_fs, updateObj_getObj_fo, updateObj_NoDupNat_yk, getObj_pk]; omega))
  · rename_i h m a b c d; exact (cA _ _ h m a b c d).1
  · rename_i h m a b c d; exact (cA _ _ h m a b c d).2
  · rename_i h m a b c d; exact (cB _ _ h m a b c d).1
  · rename_i h m a b c d; exact (cB _ _ h m a b c d).2
  · grind [ValidGem, stepGem, NoDupNat, getObj, updateObj, countFreed, countLive, decRefObj, getObj_mem, getObj_none, getObj_isNone, updateObj_mem, updateObj_same, updateObj_other, countFreed_updateObj, countLive_updateObj, countFreed_getObj_le, countLive_getObj_le, updateObj_length, countFreed_append, countLive_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getObj_gs, getObj_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countFreed_app_add, countLive_app_add, NoDupNat_objId_ap_id, NoDupNat_objId_updateObj_id, countFreed_getObj_fle, countLive_getObj_fle, updateObj_yw, updateObj_getObj_fs, updateObj_getObj_fo, updateObj_NoDupNat_yk, getObj_pk]
  · grind [ValidGem, stepGem, NoDupNat, getObj, updateObj, countFreed, countLive, decRefObj, getObj_mem, getObj_none, getObj_isNone, updateObj_mem, updateObj_same, updateObj_other, countFreed_updateObj, countLive_updateObj, countFreed_getObj_le, countLive_getObj_le, updateObj_length, countFreed_append, countLive_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getObj_gs, getObj_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countFreed_app_add, countLive_app_add, NoDupNat_objId_ap_id, NoDupNat_objId_updateObj_id, countFreed_getObj_fle, countLive_getObj_fle, updateObj_yw, updateObj_getObj_fs, updateObj_getObj_fo, updateObj_NoDupNat_yk, getObj_pk]
  · grind [ValidGem, stepGem, NoDupNat, getObj, updateObj, countFreed, countLive, decRefObj, getObj_mem, getObj_none, getObj_isNone, updateObj_mem, updateObj_same, updateObj_other, countFreed_updateObj, countLive_updateObj, countFreed_getObj_le, countLive_getObj_le, updateObj_length, countFreed_append, countLive_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getObj_gs, getObj_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countFreed_app_add, countLive_app_add, NoDupNat_objId_ap_id, NoDupNat_objId_updateObj_id, countFreed_getObj_fle, countLive_getObj_fle, updateObj_yw, updateObj_getObj_fs, updateObj_getObj_fo, updateObj_NoDupNat_yk, getObj_pk]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
