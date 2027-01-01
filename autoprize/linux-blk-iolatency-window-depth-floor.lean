/-
  AutoPrize (autoprize.org), problem linux-blk-iolatency-window-depth-floor
  Accepted 2026-12-31, proof id 61214, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getGrp_mem (k : Nat) (l : List IoLatGrp) (e : IoLatGrp) (h : getGrp k l = some e) : e ∈ l ∧ e.grpId = k := by
  induction l <;> first | grind [getGrp] | grind (splits := 20) [getGrp, Option.isSome]
theorem getGrp_none (k : Nat) (l : List IoLatGrp) (h : getGrp k l = none) : ∀ e ∈ l, e.grpId ≠ k := by
  induction l <;> first | grind [getGrp] | grind (splits := 20) [getGrp, Option.isSome]
theorem getGrp_isNone (k : Nat) (l : List IoLatGrp) (h : (getGrp k l).isSome = false) : getGrp k l = none := by
  induction l <;> first | grind [getGrp, Option.isSome] | grind (splits := 20) [getGrp, Option.isSome, Option.isSome]
theorem updateGrp_mem (k : Nat) (fn : IoLatGrp → IoLatGrp) (l : List IoLatGrp) (x : IoLatGrp) (h : x ∈ updateGrp k fn l) : x ∈ l ∨ ∃ e, getGrp k l = some e ∧ x = fn e := by
  induction l <;> first | grind [getGrp, updateGrp] | grind (splits := 20) [getGrp, updateGrp, Option.isSome]
theorem updateGrp_same (k : Nat) (fn : IoLatGrp → IoLatGrp) (l : List IoLatGrp) (hf : ∀ e, (fn e).grpId = e.grpId) : getGrp k (updateGrp k fn l) = (getGrp k l).map fn := by
  induction l <;> first | grind [getGrp, updateGrp] | grind (splits := 20) [getGrp, updateGrp, Option.isSome]
theorem updateGrp_other (k j : Nat) (fn : IoLatGrp → IoLatGrp) (l : List IoLatGrp) (hf : ∀ e, (fn e).grpId = e.grpId) (h : j ≠ k) : getGrp j (updateGrp k fn l) = getGrp j l := by
  induction l <;> first | grind [getGrp, updateGrp] | grind (splits := 20) [getGrp, updateGrp, Option.isSome]
theorem sumIssued_updateGrp (k : Nat) (fn : IoLatGrp → IoLatGrp) (l : List IoLatGrp) (e : IoLatGrp) (h : getGrp k l = some e) : sumIssued (updateGrp k fn l) + (e.issuedCount) = sumIssued l + ((fn e).issuedCount) := by
  induction l <;> first | grind [getGrp, updateGrp, sumIssued] | grind (splits := 20) [getGrp, updateGrp, sumIssued, Option.isSome]
theorem sumCompleted_updateGrp (k : Nat) (fn : IoLatGrp → IoLatGrp) (l : List IoLatGrp) (e : IoLatGrp) (h : getGrp k l = some e) : sumCompleted (updateGrp k fn l) + (e.completedCount) = sumCompleted l + ((fn e).completedCount) := by
  induction l <;> first | grind [getGrp, updateGrp, sumCompleted] | grind (splits := 20) [getGrp, updateGrp, sumCompleted, Option.isSome]
theorem sumIssued_getGrp_le (k : Nat) (l : List IoLatGrp) (e : IoLatGrp) (h : getGrp k l = some e) : (e.issuedCount) ≤ sumIssued l := by
  induction l <;> first | grind [getGrp, sumIssued] | grind (splits := 20) [getGrp, sumIssued, Option.isSome]
theorem sumCompleted_getGrp_le (k : Nat) (l : List IoLatGrp) (e : IoLatGrp) (h : getGrp k l = some e) : (e.completedCount) ≤ sumCompleted l := by
  induction l <;> first | grind [getGrp, sumCompleted] | grind (splits := 20) [getGrp, sumCompleted, Option.isSome]
theorem updateGrp_length (k : Nat) (fn : IoLatGrp → IoLatGrp) (l : List IoLatGrp) : (updateGrp k fn l).length = l.length := by
  induction l <;> first | grind [updateGrp] | grind (splits := 20) [updateGrp, Option.isSome]
theorem sumIssued_append (l m : List IoLatGrp) : sumIssued (l ++ m) = sumIssued l + sumIssued m := by
  induction l <;> first | grind [sumIssued] | grind (splits := 20) [sumIssued, Option.isSome]
theorem sumCompleted_append (l m : List IoLatGrp) : sumCompleted (l ++ m) = sumCompleted l + sumCompleted m := by
  induction l <;> first | grind [sumCompleted] | grind (splits := 20) [sumCompleted, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getGrp_gs (gid : Nat) (l : List IoLatGrp) (x : IoLatGrp) (h : getGrp gid l = some x) : x ∈ l ∧ (x.grpId == gid) := by
  induction l <;> first | grind [getGrp] | grind (splits := 20) [getGrp, Option.isSome]
theorem getGrp_gn (gid : Nat) (l : List IoLatGrp) (h : getGrp gid l = none) : ∀ x ∈ l, ¬(x.grpId == gid) := by
  induction l <;> first | grind [getGrp] | grind (splits := 20) [getGrp, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem sumIssued_app_add  (l m : List IoLatGrp) : sumIssued  (l ++ m) = sumIssued  l + sumIssued  m := by
  induction l <;> first | grind [sumIssued] | grind (splits := 20) [sumIssued, Option.isSome]
theorem sumCompleted_app_add  (l m : List IoLatGrp) : sumCompleted  (l ++ m) = sumCompleted  l + sumCompleted  m := by
  induction l <;> first | grind [sumCompleted] | grind (splits := 20) [sumCompleted, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_grpId_ap_id (a : IoLatGrp) (l : List IoLatGrp) (h : NoDupNat (l.map (·.grpId))) (h2 : ∀ x ∈ l, x.grpId ≠ a.grpId) : NoDupNat ((l ++ [a]).map (·.grpId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateGrp_grpId_s_hh (gid : Nat) (f : IoLatGrp → IoLatGrp) (l : List IoLatGrp) (hf_f : ∀ x, (f x).grpId = x.grpId) : ((updateGrp gid f l).map (·.grpId)).Sublist (l.map (·.grpId)) := by
  induction l with
  | nil => simp [updateGrp]
  | cons a0 t ih =>
    simp only [updateGrp, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_grpId_updateGrp_id (gid : Nat) (f : IoLatGrp → IoLatGrp) (l : List IoLatGrp) (hf_f : ∀ x, (f x).grpId = x.grpId) (h : NoDupNat (l.map (·.grpId))) : NoDupNat ((updateGrp gid f l).map (·.grpId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateGrp_grpId_s_hh gid f l hf_f)
theorem sumIssued_getGrp_fle  (k0 : Nat) (l0 : List IoLatGrp) (e0 : IoLatGrp) (h : getGrp k0 l0 = some e0) : e0.issuedCount ≤ sumIssued l0 := by
  induction l0 with
  | nil => simp [getGrp] at h
  | cons a0 t0 ih =>
    simp only [getGrp] at h; split at h
    · cases h; simp only [sumIssued]; omega
    · have := ih h; simp only [sumIssued]; omega
theorem sumCompleted_getGrp_fle  (k0 : Nat) (l0 : List IoLatGrp) (e0 : IoLatGrp) (h : getGrp k0 l0 = some e0) : e0.completedCount ≤ sumCompleted l0 := by
  induction l0 with
  | nil => simp [getGrp] at h
  | cons a0 t0 ih =>
    simp only [getGrp] at h; split at h
    · cases h; simp only [sumCompleted]; omega
    · have := ih h; simp only [sumCompleted]; omega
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
theorem NoDupNat_IoLatGrp_grpId_uq_hh (l : List IoLatGrp) (hn : NoDupNat (l.map (·.grpId))) (x y : IoLatGrp) (hx : x ∈ l) (hy : y ∈ l) (e : x.grpId = y.grpId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_IoLatGrp_grpId_ax_hh (l : List IoLatGrp) (a : IoLatGrp) (hn : NoDupNat (l.map (·.grpId))) (h : ∀ y ∈ l, y.grpId ≠ a.grpId) : NoDupNat ((l ++ [a]).map (·.grpId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updateGrp_yw (gid0 : Nat) (f0 : IoLatGrp → IoLatGrp) (l : List IoLatGrp) (x : IoLatGrp) (h : x ∈ updateGrp gid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.grpId = gid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateGrp] at h
  | cons a0 t ih => simp only [updateGrp] at h; grind
theorem updateGrp_yz_hh (gid0 : Nat) (f0 : IoLatGrp → IoLatGrp) (l : List IoLatGrp) (h : ∀ y ∈ l, y.grpId ≠ gid0) : updateGrp gid0 f0 l = l := by
  induction l with
  | nil => simp [updateGrp]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateGrp, *]
theorem updateGrp_grpId_yk_hh (gid0 : Nat) (f0 : IoLatGrp → IoLatGrp) (l : List IoLatGrp) (hf : ∀ y, (f0 y).grpId = y.grpId) (hn : (l.map (·.grpId)).Nodup) (x : IoLatGrp) (h : x ∈ updateGrp gid0 f0 l) : (x ∈ l ∧ x.grpId ≠ gid0) ∨ ∃ y ∈ l, y.grpId = gid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateGrp] at h
  | cons a0 t ih => have hz := updateGrp_yz_hh gid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateGrp] at h; grind
theorem sumIssued_updateGrp_ym_hh  (gid0 : Nat) (f0 : IoLatGrp → IoLatGrp) (l : List IoLatGrp) (e : IoLatGrp) (hn : (l.map (·.grpId)).Nodup) (hm : e ∈ l) (hk : e.grpId = gid0) : sumIssued  (updateGrp gid0 f0 l) + sumIssued  [e] = sumIssued  l + sumIssued  [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateGrp_yz_hh gid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateGrp, sumIssued, w, hk]; try omega
    · have := i g; have c : ¬ (a0.grpId = gid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateGrp, sumIssued, c] at *; omega
theorem sumIssued_updateGrp_NoDupNat_yp_hh  (gid0 : Nat) (f0 : IoLatGrp → IoLatGrp) (l : List IoLatGrp) (e : IoLatGrp) (hn : NoDupNat (l.map (·.grpId))) (hm : e ∈ l) (hk : e.grpId = gid0) : sumIssued  (updateGrp gid0 f0 l) + sumIssued  [e] = sumIssued  l + sumIssued  [f0 e] := by
  rw [NoDupNat_n_hh] at hn; exact sumIssued_updateGrp_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumIssued_updateGrp_NoDupNat_yp_hh => sumIssued  (updateGrp gid0 f0 l), e ∈ l
theorem sumCompleted_updateGrp_ym_hh  (gid0 : Nat) (f0 : IoLatGrp → IoLatGrp) (l : List IoLatGrp) (e : IoLatGrp) (hn : (l.map (·.grpId)).Nodup) (hm : e ∈ l) (hk : e.grpId = gid0) : sumCompleted  (updateGrp gid0 f0 l) + sumCompleted  [e] = sumCompleted  l + sumCompleted  [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateGrp_yz_hh gid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateGrp, sumCompleted, w, hk]; try omega
    · have := i g; have c : ¬ (a0.grpId = gid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateGrp, sumCompleted, c] at *; omega
theorem sumCompleted_updateGrp_NoDupNat_yp_hh  (gid0 : Nat) (f0 : IoLatGrp → IoLatGrp) (l : List IoLatGrp) (e : IoLatGrp) (hn : NoDupNat (l.map (·.grpId))) (hm : e ∈ l) (hk : e.grpId = gid0) : sumCompleted  (updateGrp gid0 f0 l) + sumCompleted  [e] = sumCompleted  l + sumCompleted  [f0 e] := by
  rw [NoDupNat_n_hh] at hn; exact sumCompleted_updateGrp_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumCompleted_updateGrp_NoDupNat_yp_hh => sumCompleted  (updateGrp gid0 f0 l), e ∈ l
theorem updateGrp_getGrp_fs (gid0 : Nat) (f0 : IoLatGrp → IoLatGrp) (l : List IoLatGrp) (hf : ∀ y, (f0 y).grpId = y.grpId) : getGrp gid0 (updateGrp gid0 f0 l) = (getGrp gid0 l).map f0 := by
  induction l with
  | nil => simp [updateGrp, getGrp]
  | cons a0 t ih => by_cases c : a0.grpId = gid0 <;> simp [updateGrp, getGrp, c, hf, ih]
theorem updateGrp_getGrp_fo (gid0 : Nat) (f0 : IoLatGrp → IoLatGrp) (l : List IoLatGrp) (j : Nat) (hf : ∀ y, (f0 y).grpId = y.grpId) (hj : j ≠ gid0) : getGrp j (updateGrp gid0 f0 l) = getGrp j l := by
  induction l with
  | nil => simp [updateGrp, getGrp]
  | cons a0 t ih => by_cases c : a0.grpId = gid0 <;> by_cases c2 : a0.grpId = j <;> first | (simp [updateGrp, getGrp, c, c2, hf, ih]; done) | (simp [updateGrp, getGrp, c, c2, hf, ih] <;> simp_all; done) | grind [updateGrp, getGrp]
theorem updateGrp_NoDupNat_yi_hh (gid0 : Nat) (f0 : IoLatGrp → IoLatGrp) (l : List IoLatGrp) (y : IoLatGrp) (hn : NoDupNat (l.map (·.grpId))) (h : y ∈ l) : (y ∈ updateGrp gid0 f0 l ∧ y.grpId ≠ gid0) ∨ (f0 y ∈ updateGrp gid0 f0 l ∧ y.grpId = gid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateGrp_yz_hh gid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.grpId = gid0
      · exact Or.inr ⟨by simp [updateGrp, c], c⟩
      · exact Or.inl ⟨by simp [updateGrp, c], c⟩
    · by_cases c : a0.grpId = gid0
      · have e : y.grpId ≠ gid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateGrp, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateGrp, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateGrp, c, q.1], q.2⟩
grind_pattern updateGrp_NoDupNat_yi_hh => updateGrp gid0 f0 l, y ∈ l
theorem updateGrp_NoDupNat_ye_hh (gid0 : Nat) (f0 : IoLatGrp → IoLatGrp) (l : List IoLatGrp) (e x : IoLatGrp) (hf : ∀ y, (f0 y).grpId = y.grpId) (hn : NoDupNat (l.map (·.grpId))) (hm : e ∈ l) (hk : e.grpId = gid0) (h : x ∈ updateGrp gid0 f0 l) : (x ∈ l ∧ x.grpId ≠ gid0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateGrp_grpId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_IoLatGrp_grpId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateGrp_NoDupNat_ye_hh => x ∈ updateGrp gid0 f0 l, e ∈ l
theorem updateGrp_NoDupNat_yk (gid0 : Nat) (f0 : IoLatGrp → IoLatGrp) (l : List IoLatGrp) (hf : ∀ y, (f0 y).grpId = y.grpId) (hn : NoDupNat (l.map (·.grpId))) (x : IoLatGrp) (h : x ∈ updateGrp gid0 f0 l) : (x ∈ l ∧ x.grpId ≠ gid0) ∨ ∃ y ∈ l, y.grpId = gid0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateGrp_grpId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getGrp_pk_hh (gid0 : Nat) (l : List IoLatGrp) (e : IoLatGrp) (h : getGrp gid0 l = some e) : e ∈ l ∧ (e.grpId == gid0) := by
  induction l generalizing e with
  | nil => simp [getGrp] at h
  | cons a0 t ih => first | grind [getGrp] | (simp only [getGrp] at h; (repeat' split at h) <;> grind)
grind_pattern getGrp_pk_hh => getGrp gid0 l, some e
theorem getGrp_pk (gid0 : Nat) (l : List IoLatGrp) (e : IoLatGrp) (h : getGrp gid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getGrp] at h
  | cons a0 t ih => first | grind [getGrp] | (simp only [getGrp] at h; (repeat' split at h) <;> grind)
theorem sumIssued_ml_hh  (l : List IoLatGrp) (e : IoLatGrp) (h : e ∈ l) : sumIssued  [e] ≤ sumIssued  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumIssued]; omega
                    · have := ih g; simp only [sumIssued] at *; omega
grind_pattern sumIssued_ml_hh => sumIssued  l, e ∈ l
theorem sumCompleted_ml_hh  (l : List IoLatGrp) (e : IoLatGrp) (h : e ∈ l) : sumCompleted  [e] ≤ sumCompleted  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumCompleted]; omega
                    · have := ih g; simp only [sumCompleted] at *; omega
grind_pattern sumCompleted_ml_hh => sumCompleted  l, e ∈ l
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
def cn (g : IoLatGrp → Nat) : List IoLatGrp → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : IoLatGrp → Nat) (l : List IoLatGrp) (x : IoLatGrp) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem ku (i : Nat) (f : IoLatGrp → IoLatGrp) (l : List IoLatGrp) (p : IoLatGrp) (h : getGrp i l = some p) (n : NoDupNat (l.map (·.grpId))) (hk : (f p).grpId = p.grpId) : (p ∈ l ∧ p.grpId = i) ∧ (updateGrp i f l).map (·.grpId) = l.map (·.grpId) ∧ (∀ x ∈ updateGrp i f l, x = f p ∨ (x ∈ l ∧ x.grpId ≠ i)) ∧ (∀ g : IoLatGrp → Nat, cn g (updateGrp i f l) + g p = cn g l + g (f p)) ∧ getGrp i (updateGrp i f l) = some (f p) ∧ f p ∈ updateGrp i f l ∧ ∀ y ∈ l, y.grpId ≠ i → y ∈ updateGrp i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getGrp] at h; simp only [updateGrp]; split at h
    · rename_i z; cases h; have z' : p.grpId = i := by simpa using z
      rw [if_pos z]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [getGrp]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.grpId ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [getGrp]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem gn (i : Nat) (l : List IoLatGrp) (h : getGrp i l = none) : ∀ r ∈ l, r.grpId ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getGrp] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List IoLatGrp) (h : getGrp i l = none) : i ∉ l.map (·.grpId) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem mf (l : List IoLatGrp) (h : NoDupNat (l.map (·.grpId))) (d : IoLatGrp) (m : d ∈ l) : getGrp d.grpId l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [getGrp]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
theorem s1 (l : List IoLatGrp) : sumIssued l = cn (fun x => x.issuedCount) l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [sumIssued, cn, ih]
theorem s2 (l : List IoLatGrp) : sumCompleted l = cn (fun x => x.completedCount) l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [sumCompleted, cn, ih]
def B (g : IoLatGrp) : Prop := 1 ≤ g.maxDepth ∧ g.maxDepth ≤ g.defaultDepth ∧ g.targetLatNs ≥ 1 ∧ g.winMissed ≤ g.winTotal ∧ g.inflight + g.completedCount = g.issuedCount
theorem sl (l : List IoLatGrp) (h : ∀ g ∈ l, B g) : sumCompleted l ≤ sumIssued l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a t ih => have := ih fun g m => h g (List.mem_cons_of_mem _ m); have := (h a (by simp)).2.2.2.2; simp only [sumCompleted, sumIssued]; omega
theorem sd (c d : Nat) (h : 1 ≤ c) (g : c ≤ d) : 1 ≤ scaleDownDepth c ∧ scaleDownDepth c ≤ c ∧ 1 ≤ scaleUpDepth c d ∧ scaleUpDepth c d ≤ d ∧ c ≤ scaleUpDepth c d := by
  have a : c ≤ scaleUpDepth c d := Nat.le_min.2 ⟨g, Nat.le_add_right _ _⟩
  exact ⟨Nat.le_max_left _ _, Nat.max_le.2 ⟨h, Nat.div_le_self _ _⟩, Nat.le_trans h a, Nat.min_le_left _ _, a⟩
theorem up (s : IoLatState) (h : ValidIoLat s) (i : Nat) (p : IoLatGrp) (e : getGrp i s.groups = some p) (f : IoLatGrp → IoLatGrp) (hk : (f p).grpId = p.grpId) (v : B p → B (f p)) (T C : Nat) (E1 : T + p.issuedCount = s.totalIssued + (f p).issuedCount) (E2 : C + p.completedCount = s.totalCompleted + (f p).completedCount) (a b c d : Nat) : ValidIoLat ⟨updateGrp i f s.groups, T, C, a, b, c, d⟩ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h; obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku i f _ p e h1 hk; rw [s1] at h2; rw [s2] at h3
  have c1 := a4 (fun x => x.issuedCount); have c2 := a4 (fun x => x.completedCount); (try dsimp only at c1 c2)
  have N : ∀ g ∈ updateGrp i f s.groups, B g := fun x m => (a3 x m).elim (fun q => by rw [q]; exact v (h5 p a1)) fun q => h5 x q.1
  have L := sl _ N; have t1 : T = sumIssued (updateGrp i f s.groups) := by rw [s1]; omega
  have t2 : C = sumCompleted (updateGrp i f s.groups) := by rw [s2]; omega
  exact ⟨by (try dsimp only); rw [a2]; exact h1, t1, t2, by (try dsimp only); omega, N⟩
theorem step_ok (s : IoLatState) (o : IoLatOp) (h : ValidIoLat s) : ValidIoLat (stepIoLat s o) := by
  have ⟨h1, h2, h3, h4, h5⟩ := h
  cases o with
  | addGroup i t d =>
    simp only [stepIoLat]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, beq_iff_eq] at z
      refine ⟨by (try dsimp only); rw [List.map_append]; exact na _ _ h1 (gk _ _ (oi _ (Bool.eq_false_iff.2 z.2))), by (try dsimp only); rw [s1, ca, ← s1]; exact h2, by (try dsimp only); rw [s2, ca, ← s2]; exact h3, h4, fun x m => ?_⟩
      rcases List.mem_append.1 m with m | m
      · exact h5 x m
      · rw [List.mem_singleton.1 m]; exact ⟨by (try dsimp only); omega, Nat.le_refl _, by (try dsimp only); omega, Nat.le_refl _, rfl⟩
  | issueIo i =>
    simp only [stepIoLat]; split
    · exact h
    · rename_i g e; split
      · exact h
      · exact up s h i g e _ (by rfl) (fun w => ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, by have := w.2.2.2.2; (try dsimp only); omega⟩) _ _ (by (try dsimp only); omega) (by rfl) _ _ _ _
  | completeIo i t =>
    simp only [stepIoLat]; split
    · exact h
    · rename_i g e; split
      · exact h
      · rename_i z; have z : g.inflight ≠ 0 := by simpa using z
        exact up s h i g e _ (by rfl) (fun w => ⟨w.1, w.2.1, w.2.2.1, by have := w.2.2.2.1; (try dsimp only); split <;> omega, by have := w.2.2.2.2; (try dsimp only); omega⟩) _ _ (by rfl) (by (try dsimp only); omega) _ _ _ _
  | evalWindow i =>
    simp only [stepIoLat]; split
    · exact h
    · rename_i g e; split
      · exact h
      · split
        · exact up s h i g e _ (by rfl) (fun w => by have q := sd _ _ w.1 w.2.1; exact ⟨q.1, Nat.le_trans q.2.1 w.2.1, w.2.2.1, Nat.le_refl _, w.2.2.2.2⟩) _ _ (by rfl) (by rfl) _ _ _ _
        · exact up s h i g e _ (by rfl) (fun w => by have q := sd _ _ w.1 w.2.1; exact ⟨q.2.2.1, q.2.2.2.1, w.2.2.1, Nat.le_refl _, w.2.2.2.2⟩) _ _ (by rfl) (by rfl) _ _ _ _
theorem cA (s : IoLatState) (g : IoLatGrp) (h : ValidIoLat s) (a : g ∈ s.groups) (b : g.winMissed > 0) : (stepIoLat s (.evalWindow g.grpId)).scaleDownCount = s.scaleDownCount + 1 ∧ ∃ x ∈ (stepIoLat s (.evalWindow g.grpId)).groups, x.grpId = g.grpId ∧ 1 ≤ x.maxDepth ∧ x.maxDepth ≤ g.maxDepth ∧ x.winTotal = 0 ∧ x.winMissed = 0 := by
  have e := mf _ h.1 g a; have w := h.2.2.2.2 g a; have q := sd _ _ w.1 w.2.1; simp only [stepIoLat, e]; rw [if_neg (by have := w.2.2.2.1; simp only [beq_iff_eq]; omega), if_pos b]
  exact ⟨rfl, _, (ku _ _ _ g e h.1 rfl).2.2.2.2.2.1, rfl, q.1, q.2.1, rfl, rfl⟩
theorem cB (s : IoLatState) (g : IoLatGrp) (h : ValidIoLat s) (a : g ∈ s.groups) (b : g.winTotal > 0) (c : g.winMissed = 0) : (stepIoLat s (.evalWindow g.grpId)).scaleUpCount = s.scaleUpCount + 1 ∧ ∃ x ∈ (stepIoLat s (.evalWindow g.grpId)).groups, x.grpId = g.grpId ∧ g.maxDepth ≤ x.maxDepth ∧ x.maxDepth ≤ g.defaultDepth := by
  have e := mf _ h.1 g a; have w := h.2.2.2.2 g a; have q := sd _ _ w.1 w.2.1; simp only [stepIoLat, e]; rw [if_neg (by simp only [beq_iff_eq]; omega), if_neg (by omega)]
  exact ⟨rfl, _, (ku _ _ _ g e h.1 rfl).2.2.2.2.2.1, rfl, q.2.2.2.2, q.2.2.2.1⟩
theorem cC (s : IoLatState) (g : IoLatGrp) (h : ValidIoLat s) (a : g ∈ s.groups) (b : g.inflight ≥ g.maxDepth) : (stepIoLat s (.issueIo g.grpId)).throttledCount = s.throttledCount + 1 ∧ (stepIoLat s (.issueIo g.grpId)).groups = s.groups := by
  have e := mf _ h.1 g a; simp only [stepIoLat, e]; rw [if_pos b]; exact ⟨rfl, rfl⟩
theorem cD (s : IoLatState) (g : IoLatGrp) (h : ValidIoLat s) (a : g ∈ s.groups) (b : g.inflight = 0) : (stepIoLat s (.issueIo g.grpId)).totalIssued = s.totalIssued + 1 ∧ ∃ x ∈ (stepIoLat s (.issueIo g.grpId)).groups, x.grpId = g.grpId ∧ x.inflight = 1 := by
  have e := mf _ h.1 g a; have w := h.2.2.2.2 g a; simp only [stepIoLat, e]; rw [if_neg (by have := w.1; omega)]
  exact ⟨rfl, _, (ku _ _ _ g e h.1 rfl).2.2.2.2.2.1, rfl, by (try dsimp only); omega⟩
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
--nohint s1
--nohint s2
--nohint B
--nohint sl
--nohint sd
--nohint up
--nohint cA
--nohint cB
--nohint cC
--nohint cD



theorem run_ok (ops : List IoLatOp) : ∀ s, ValidIoLat s → ValidIoLat (runIoLat s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidIoLat (initIoLat ) := by
  first | (simp [ValidIoLat, initIoLat, NoDupNat, getGrp, updateGrp, sumIssued, sumCompleted, scaleDownDepth, scaleUpDepth, getGrp_mem, getGrp_none, getGrp_isNone, updateGrp_mem, updateGrp_same, updateGrp_other, sumIssued_updateGrp, sumCompleted_updateGrp, sumIssued_getGrp_le, sumCompleted_getGrp_le, updateGrp_length, sumIssued_append, sumCompleted_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getGrp_gs, getGrp_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumIssued_app_add, sumCompleted_app_add, NoDupNat_grpId_ap_id, NoDupNat_grpId_updateGrp_id, sumIssued_getGrp_fle, sumCompleted_getGrp_fle, updateGrp_yw, updateGrp_getGrp_fs, updateGrp_getGrp_fo, updateGrp_NoDupNat_yk, getGrp_pk]; done) | grind [ValidIoLat, initIoLat, NoDupNat, getGrp, updateGrp, sumIssued, sumCompleted, scaleDownDepth, scaleUpDepth, getGrp_mem, getGrp_none, getGrp_isNone, updateGrp_mem, updateGrp_same, updateGrp_other, sumIssued_updateGrp, sumCompleted_updateGrp, sumIssued_getGrp_le, sumCompleted_getGrp_le, updateGrp_length, sumIssued_append, sumCompleted_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getGrp_gs, getGrp_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumIssued_app_add, sumCompleted_app_add, NoDupNat_grpId_ap_id, NoDupNat_grpId_updateGrp_id, sumIssued_getGrp_fle, sumCompleted_getGrp_fle, updateGrp_yw, updateGrp_getGrp_fs, updateGrp_getGrp_fo, updateGrp_NoDupNat_yk, getGrp_pk] | (simp [ValidIoLat, initIoLat, NoDupNat, getGrp, updateGrp, sumIssued, sumCompleted, scaleDownDepth, scaleUpDepth, getGrp_mem, getGrp_none, getGrp_isNone, updateGrp_mem, updateGrp_same, updateGrp_other, sumIssued_updateGrp, sumCompleted_updateGrp, sumIssued_getGrp_le, sumCompleted_getGrp_le, updateGrp_length, sumIssued_append, sumCompleted_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getGrp_gs, getGrp_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumIssued_app_add, sumCompleted_app_add, NoDupNat_grpId_ap_id, NoDupNat_grpId_updateGrp_id, sumIssued_getGrp_fle, sumCompleted_getGrp_fle, updateGrp_yw, updateGrp_getGrp_fs, updateGrp_getGrp_fo, updateGrp_NoDupNat_yk, getGrp_pk]; omega)
theorem reach_ok  (ops : List IoLatOp) : ValidIoLat (runIoLat (initIoLat ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runIoLat (initIoLat ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidIoLat, initIoLat, NoDupNat, getGrp, updateGrp, sumIssued, sumCompleted, scaleDownDepth, scaleUpDepth, getGrp_mem, getGrp_none, getGrp_isNone, updateGrp_mem, updateGrp_same, updateGrp_other, sumIssued_updateGrp, sumCompleted_updateGrp, sumIssued_getGrp_le, sumCompleted_getGrp_le, updateGrp_length, sumIssued_append, sumCompleted_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getGrp_gs, getGrp_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumIssued_app_add, sumCompleted_app_add, NoDupNat_grpId_ap_id, NoDupNat_grpId_updateGrp_id, sumIssued_getGrp_fle, sumCompleted_getGrp_fle, updateGrp_yw, updateGrp_getGrp_fs, updateGrp_getGrp_fo, updateGrp_NoDupNat_yk, getGrp_pk]; done) | grind [ValidIoLat, initIoLat, NoDupNat, getGrp, updateGrp, sumIssued, sumCompleted, scaleDownDepth, scaleUpDepth, getGrp_mem, getGrp_none, getGrp_isNone, updateGrp_mem, updateGrp_same, updateGrp_other, sumIssued_updateGrp, sumCompleted_updateGrp, sumIssued_getGrp_le, sumCompleted_getGrp_le, updateGrp_length, sumIssued_append, sumCompleted_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getGrp_gs, getGrp_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumIssued_app_add, sumCompleted_app_add, NoDupNat_grpId_ap_id, NoDupNat_grpId_updateGrp_id, sumIssued_getGrp_fle, sumCompleted_getGrp_fle, updateGrp_yw, updateGrp_getGrp_fs, updateGrp_getGrp_fo, updateGrp_NoDupNat_yk, getGrp_pk] | (simp [ValidIoLat, initIoLat, NoDupNat, getGrp, updateGrp, sumIssued, sumCompleted, scaleDownDepth, scaleUpDepth, getGrp_mem, getGrp_none, getGrp_isNone, updateGrp_mem, updateGrp_same, updateGrp_other, sumIssued_updateGrp, sumCompleted_updateGrp, sumIssued_getGrp_le, sumCompleted_getGrp_le, updateGrp_length, sumIssued_append, sumCompleted_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getGrp_gs, getGrp_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumIssued_app_add, sumCompleted_app_add, NoDupNat_grpId_ap_id, NoDupNat_grpId_updateGrp_id, sumIssued_getGrp_fle, sumCompleted_getGrp_fle, updateGrp_yw, updateGrp_getGrp_fs, updateGrp_getGrp_fo, updateGrp_NoDupNat_yk, getGrp_pk]; omega))
  · rename_i h a b; exact (cA _ _ h a b).1
  · rename_i h a b; exact (cA _ _ h a b).2
  · rename_i h a b c; exact (cB _ _ h a b c).1
  · rename_i h a b c; exact (cB _ _ h a b c).2
  · grind [ValidIoLat, stepIoLat, NoDupNat, getGrp, updateGrp, sumIssued, sumCompleted, scaleDownDepth, scaleUpDepth, getGrp_mem, getGrp_none, getGrp_isNone, updateGrp_mem, updateGrp_same, updateGrp_other, sumIssued_updateGrp, sumCompleted_updateGrp, sumIssued_getGrp_le, sumCompleted_getGrp_le, updateGrp_length, sumIssued_append, sumCompleted_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getGrp_gs, getGrp_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumIssued_app_add, sumCompleted_app_add, NoDupNat_grpId_ap_id, NoDupNat_grpId_updateGrp_id, sumIssued_getGrp_fle, sumCompleted_getGrp_fle, updateGrp_yw, updateGrp_getGrp_fs, updateGrp_getGrp_fo, updateGrp_NoDupNat_yk, getGrp_pk]
  · grind [ValidIoLat, stepIoLat, NoDupNat, getGrp, updateGrp, sumIssued, sumCompleted, scaleDownDepth, scaleUpDepth, getGrp_mem, getGrp_none, getGrp_isNone, updateGrp_mem, updateGrp_same, updateGrp_other, sumIssued_updateGrp, sumCompleted_updateGrp, sumIssued_getGrp_le, sumCompleted_getGrp_le, updateGrp_length, sumIssued_append, sumCompleted_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getGrp_gs, getGrp_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumIssued_app_add, sumCompleted_app_add, NoDupNat_grpId_ap_id, NoDupNat_grpId_updateGrp_id, sumIssued_getGrp_fle, sumCompleted_getGrp_fle, updateGrp_yw, updateGrp_getGrp_fs, updateGrp_getGrp_fo, updateGrp_NoDupNat_yk, getGrp_pk]
  · rename_i h a b; exact (cD _ _ h a b).1
  · rename_i h a b; exact (cD _ _ h a b).2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
