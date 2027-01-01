/-
  AutoPrize (autoprize.org), problem linux-kvm-virt-vfio-group-dma-fsm
  Accepted 2026-12-31, proof id 60133, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findGroup_mem (k : Nat) (l : List VfioGroup) (e : VfioGroup) (h : findGroup k l = some e) : e ∈ l ∧ e.groupId = k := by
  induction l <;> first | grind [findGroup] | grind (splits := 20) [findGroup, Option.isSome]
theorem findGroup_none (k : Nat) (l : List VfioGroup) (h : findGroup k l = none) : ∀ e ∈ l, e.groupId ≠ k := by
  induction l <;> first | grind [findGroup] | grind (splits := 20) [findGroup, Option.isSome]
theorem findGroup_isNone (k : Nat) (l : List VfioGroup) (h : (findGroup k l).isSome = false) : findGroup k l = none := by
  induction l <;> first | grind [findGroup, Option.isSome] | grind (splits := 20) [findGroup, Option.isSome, Option.isSome]
theorem countNonCoherent_findGroup_le (k : Nat) (l : List VfioGroup) (e : VfioGroup) (h : findGroup k l = some e) : ((if e.nonCoherent then 1 else 0)) ≤ countNonCoherent l := by
  induction l <;> first | grind [findGroup, countNonCoherent] | grind (splits := 20) [findGroup, countNonCoherent, Option.isSome]
theorem countNonCoherent_removeGroup (k : Nat) (l : List VfioGroup) (e : VfioGroup) (h : findGroup k l = some e) : countNonCoherent (removeGroup k l) + ((if e.nonCoherent then 1 else 0)) = countNonCoherent l := by
  induction l <;> first | grind [findGroup, removeGroup, countNonCoherent] | grind (splits := 20) [findGroup, removeGroup, countNonCoherent, Option.isSome]
theorem removeGroup_len (k : Nat) (l : List VfioGroup) (e : VfioGroup) (h : findGroup k l = some e) : (removeGroup k l).length + 1 = l.length := by
  induction l <;> first | grind [findGroup, removeGroup] | grind (splits := 20) [findGroup, removeGroup, Option.isSome]
theorem removeGroup_mem (k : Nat) (l : List VfioGroup) (x : VfioGroup) (h : x ∈ removeGroup k l) : x ∈ l := by
  induction l <;> first | grind [removeGroup] | grind (splits := 20) [removeGroup, Option.isSome]
theorem countNonCoherent_append (l m : List VfioGroup) : countNonCoherent (l ++ m) = countNonCoherent l + countNonCoherent m := by
  induction l <;> first | grind [countNonCoherent] | grind (splits := 20) [countNonCoherent, Option.isSome]
theorem setGroupCoherency_len_le (gid : Nat) (nc : Bool) (l : List VfioGroup) : (setGroupCoherency gid nc l).length ≤ l.length := by
  induction l <;> first | grind [setGroupCoherency] | grind (splits := 20) [setGroupCoherency, Option.isSome]
theorem setGroupCoherency_len_eq (gid : Nat) (nc : Bool) (l : List VfioGroup) : (setGroupCoherency gid nc l).length = l.length := by
  induction l <;> first | grind [setGroupCoherency] | grind (splits := 20) [setGroupCoherency, Option.isSome]
theorem hasGroup_ex_groupId (k : Nat) (l : List VfioGroup) : hasGroup k l = true ↔ ∃ e ∈ l, e.groupId = k := by
  induction l <;> first | grind [hasGroup] | grind (splits := 20) [hasGroup, Option.isSome]
theorem AllGroupsValid_cat (k : Nat) (l m : List VfioGroup) : AllGroupsValid k (l ++ m) ↔ AllGroupsValid k l ∧ AllGroupsValid k m := by
  induction l <;> first | grind [AllGroupsValid] | grind (splits := 20) [AllGroupsValid, Option.isSome]
theorem AllGroupsValid_removeGroup_p (k : Nat) (q : Nat) (l : List VfioGroup) (h : AllGroupsValid k l) : AllGroupsValid k (removeGroup q l) := by
  induction l <;> first | grind [AllGroupsValid, removeGroup] | grind (splits := 20) [AllGroupsValid, removeGroup, Option.isSome]
theorem AllGroupsValid_mono (k j : Nat) (l : List VfioGroup) (h : AllGroupsValid k l) (hj : k ≤ j) : AllGroupsValid j l := by
  induction l <;> first | grind [AllGroupsValid] | grind (splits := 20) [AllGroupsValid, Option.isSome]
theorem AllGroupsValid_lt_groupId (k : Nat) (l : List VfioGroup) (e : VfioGroup) (h : AllGroupsValid k l) (hm : e ∈ l) : e.groupId < k := by
  induction l <;> first | grind [AllGroupsValid] | grind (splits := 20) [AllGroupsValid, Option.isSome]
theorem hasGroup_gx (gid : Nat) (l : List VfioGroup) : hasGroup gid l = true ↔ ∃ x ∈ l, (x.groupId == gid) := by
  induction l <;> first | grind [hasGroup] | grind (splits := 20) [hasGroup, Option.isSome]
theorem findGroup_gs (gid : Nat) (l : List VfioGroup) (x : VfioGroup) (h : findGroup gid l = some x) : x ∈ l ∧ (x.groupId == gid) := by
  induction l <;> first | grind [findGroup] | grind (splits := 20) [findGroup, Option.isSome]
theorem findGroup_gn (gid : Nat) (l : List VfioGroup) (h : findGroup gid l = none) : ∀ x ∈ l, ¬(x.groupId == gid) := by
  induction l <;> first | grind [findGroup] | grind (splits := 20) [findGroup, Option.isSome]
theorem removeGroup_gm (gid : Nat) (l : List VfioGroup) (x : VfioGroup) (h : x ∈ removeGroup gid l) : x ∈ l := by
  induction l <;> first | grind [removeGroup] | grind (splits := 20) [removeGroup, Option.isSome]
theorem removeGroup_gk (gid : Nat) (l : List VfioGroup) (x : VfioGroup) (h : x ∈ l) (hc : ¬(x.groupId == gid)) : x ∈ removeGroup gid l := by
  induction l <;> first | grind [removeGroup] | grind (splits := 20) [removeGroup, Option.isSome]
theorem removeGroup_hasGroup_gl (gid : Nat) (l : List VfioGroup) (h : hasGroup gid l = true) : (removeGroup gid l).length + 1 = l.length := by
  induction l <;> first | grind [removeGroup, hasGroup] | grind (splits := 20) [removeGroup, hasGroup, Option.isSome]
theorem removeGroup_findGroup_gl (gid : Nat) (l : List VfioGroup) (h : (findGroup gid l).isSome = true) : (removeGroup gid l).length + 1 = l.length := by
  induction l <;> first | grind [removeGroup, findGroup, Option.isSome] | grind (splits := 20) [removeGroup, findGroup, Option.isSome, Option.isSome]
theorem AllGroupsValid_gp (maxG : Nat) (l : List VfioGroup) : AllGroupsValid maxG l ↔ ∀ x ∈ l, (x.groupId < maxG) := by
  induction l <;> first | grind [AllGroupsValid] | grind (splits := 20) [AllGroupsValid, Option.isSome]
theorem hasGroup_app_or (gid : Nat) (l m : List VfioGroup) : hasGroup gid (l ++ m) = (hasGroup gid l || hasGroup gid m) := by
  induction l <;> first | grind [hasGroup] | grind (splits := 20) [hasGroup, Option.isSome]
theorem countNonCoherent_app_add  (l m : List VfioGroup) : countNonCoherent  (l ++ m) = countNonCoherent  l + countNonCoherent  m := by
  induction l <;> first | grind [countNonCoherent] | grind (splits := 20) [countNonCoherent, Option.isSome]
theorem UniqueGroupIds_n_hh (l : List VfioGroup) : (UniqueGroupIds l) ↔ (l.map (·.groupId)).Nodup := by
  induction l with
  | nil => simp [UniqueGroupIds]
  | cons a0 t ih => simp only [UniqueGroupIds, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem UniqueGroupIds_ap_id (a : VfioGroup) (l : List VfioGroup) (h : UniqueGroupIds l) (h2 : ∀ x ∈ l, x.groupId ≠ a.groupId) : UniqueGroupIds (l ++ [a]) := by
  rw [UniqueGroupIds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeGroup_groupId_s_hh (gid : Nat) (l : List VfioGroup) : ((removeGroup gid l).map (·.groupId)).Sublist (l.map (·.groupId)) := by
  induction l with
  | nil => simp [removeGroup]
  | cons a0 t ih =>
    simp only [removeGroup, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem UniqueGroupIds_removeGroup_id (gid : Nat) (l : List VfioGroup) (h : UniqueGroupIds l) : UniqueGroupIds (removeGroup gid l) := by
  rw [UniqueGroupIds_n_hh] at h ⊢; exact h.sublist (removeGroup_groupId_s_hh gid l)
theorem setGroupCoherency_groupId_s_hh (gid : Nat) (nc : Bool) (l : List VfioGroup) : ((setGroupCoherency gid nc l).map (·.groupId)).Sublist (l.map (·.groupId)) := by
  induction l with
  | nil => simp [setGroupCoherency]
  | cons a0 t ih =>
    simp only [setGroupCoherency, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem UniqueGroupIds_setGroupCoherency_id (gid : Nat) (nc : Bool) (l : List VfioGroup) (h : UniqueGroupIds l) : UniqueGroupIds (setGroupCoherency gid nc l) := by
  rw [UniqueGroupIds_n_hh] at h ⊢; exact h.sublist (setGroupCoherency_groupId_s_hh gid nc l)
theorem countNonCoherent_findGroup_fle  (k0 : Nat) (l0 : List VfioGroup) (e0 : VfioGroup) (h : findGroup k0 l0 = some e0) : (if e0.nonCoherent then 1 else 0) ≤ countNonCoherent l0 := by
  induction l0 with
  | nil => simp [findGroup] at h
  | cons a0 t0 ih =>
    simp only [findGroup] at h; split at h
    · cases h; simp only [countNonCoherent]; omega
    · have := ih h; simp only [countNonCoherent]; omega
theorem countNonCoherent_removeGroup_frm  (k0 : Nat) (l0 : List VfioGroup) (e0 : VfioGroup) (h : findGroup k0 l0 = some e0) : countNonCoherent (removeGroup k0 l0) + (if e0.nonCoherent then 1 else 0) = countNonCoherent l0 := by
  induction l0 with
  | nil => simp [findGroup] at h
  | cons a0 t0 ih =>
    simp only [findGroup] at h; simp only [removeGroup]; split at h
    · rename_i c; cases h; simp only [c, if_true, countNonCoherent]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, countNonCoherent]; omega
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
theorem UniqueGroupIds_VfioGroup_groupId_uq_hh (l : List VfioGroup) (hn : UniqueGroupIds l) (x y : VfioGroup) (hx : x ∈ l) (hy : y ∈ l) (e : x.groupId = y.groupId) : x = y := by
  rw [UniqueGroupIds_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem setGroupCoherency_yw (gid0 : Nat) (nc0 : Bool) (l : List VfioGroup) (x : VfioGroup) (h : x ∈ setGroupCoherency gid0 nc0 l) : x ∈ l ∨ ∃ y ∈ l, y.groupId = gid0 ∧ x = (fun w1 : VfioGroup => { w1 with nonCoherent := nc0 }) y := by
  induction l with
  | nil => simp [setGroupCoherency] at h
  | cons a0 t ih => simp only [setGroupCoherency] at h; grind
theorem setGroupCoherency_yz_hh (gid0 : Nat) (nc0 : Bool) (l : List VfioGroup) (h : ∀ y ∈ l, y.groupId ≠ gid0) : setGroupCoherency gid0 nc0 l = l := by
  induction l with
  | nil => simp [setGroupCoherency]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [setGroupCoherency, *]
theorem setGroupCoherency_groupId_yk_hh (gid0 : Nat) (nc0 : Bool) (l : List VfioGroup) (hf : ∀ y, ((fun w1 : VfioGroup => { w1 with nonCoherent := nc0 }) y).groupId = y.groupId) (hn : (l.map (·.groupId)).Nodup) (x : VfioGroup) (h : x ∈ setGroupCoherency gid0 nc0 l) : (x ∈ l ∧ x.groupId ≠ gid0) ∨ ∃ y ∈ l, y.groupId = gid0 ∧ x = (fun w1 : VfioGroup => { w1 with nonCoherent := nc0 }) y := by
  induction l with
  | nil => simp [setGroupCoherency] at h
  | cons a0 t ih => have hz := setGroupCoherency_yz_hh gid0 nc0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [setGroupCoherency] at h; grind
theorem countNonCoherent_setGroupCoherency_ym_hh  (gid0 : Nat) (nc0 : Bool) (l : List VfioGroup) (e : VfioGroup) (hn : (l.map (·.groupId)).Nodup) (hm : e ∈ l) (hk : e.groupId = gid0) : countNonCoherent  (setGroupCoherency gid0 nc0 l) + countNonCoherent  [e] = countNonCoherent  l + countNonCoherent  [(fun w1 : VfioGroup => { w1 with nonCoherent := nc0 }) e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := setGroupCoherency_yz_hh gid0 nc0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [setGroupCoherency, countNonCoherent, w, hk]; try omega
    · have := i g; have c : ¬ (a0.groupId = gid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [setGroupCoherency, countNonCoherent, c] at *; omega
theorem countNonCoherent_setGroupCoherency_UniqueGroupIds_yp_hh  (gid0 : Nat) (nc0 : Bool) (l : List VfioGroup) (e : VfioGroup) (hn : UniqueGroupIds l) (hm : e ∈ l) (hk : e.groupId = gid0) : countNonCoherent  (setGroupCoherency gid0 nc0 l) + countNonCoherent  [e] = countNonCoherent  l + countNonCoherent  [(fun w1 : VfioGroup => { w1 with nonCoherent := nc0 }) e] := by
  rw [UniqueGroupIds_n_hh] at hn; exact countNonCoherent_setGroupCoherency_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countNonCoherent_setGroupCoherency_UniqueGroupIds_yp_hh => countNonCoherent  (setGroupCoherency gid0 nc0 l), e ∈ l
theorem setGroupCoherency_findGroup_fs (gid0 : Nat) (nc0 : Bool) (l : List VfioGroup) (hf : ∀ y, ((fun w1 : VfioGroup => { w1 with nonCoherent := nc0 }) y).groupId = y.groupId) : findGroup gid0 (setGroupCoherency gid0 nc0 l) = (findGroup gid0 l).map (fun w1 : VfioGroup => { w1 with nonCoherent := nc0 }) := by
  induction l with
  | nil => simp [setGroupCoherency, findGroup]
  | cons a0 t ih => by_cases c : a0.groupId = gid0 <;> simp [setGroupCoherency, findGroup, c, hf, ih]
theorem setGroupCoherency_findGroup_fo (gid0 : Nat) (nc0 : Bool) (l : List VfioGroup) (j : Nat) (hf : ∀ y, ((fun w1 : VfioGroup => { w1 with nonCoherent := nc0 }) y).groupId = y.groupId) (hj : j ≠ gid0) : findGroup j (setGroupCoherency gid0 nc0 l) = findGroup j l := by
  induction l with
  | nil => simp [setGroupCoherency, findGroup]
  | cons a0 t ih => by_cases c : a0.groupId = gid0 <;> by_cases c2 : a0.groupId = j <;> first | (simp [setGroupCoherency, findGroup, c, c2, hf, ih]; done) | (simp [setGroupCoherency, findGroup, c, c2, hf, ih] <;> simp_all; done) | grind [setGroupCoherency, findGroup]
theorem setGroupCoherency_UniqueGroupIds_yi_hh (gid0 : Nat) (nc0 : Bool) (l : List VfioGroup) (y : VfioGroup) (hn : UniqueGroupIds l) (h : y ∈ l) : (y ∈ setGroupCoherency gid0 nc0 l ∧ y.groupId ≠ gid0) ∨ ((fun w1 : VfioGroup => { w1 with nonCoherent := nc0 }) y ∈ setGroupCoherency gid0 nc0 l ∧ y.groupId = gid0) := by
  rw [UniqueGroupIds_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := setGroupCoherency_yz_hh gid0 nc0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.groupId = gid0
      · exact Or.inr ⟨by simp [setGroupCoherency, c], c⟩
      · exact Or.inl ⟨by simp [setGroupCoherency, c], c⟩
    · by_cases c : a0.groupId = gid0
      · have e : y.groupId ≠ gid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [setGroupCoherency, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [setGroupCoherency, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [setGroupCoherency, c, q.1], q.2⟩
grind_pattern setGroupCoherency_UniqueGroupIds_yi_hh => setGroupCoherency gid0 nc0 l, y ∈ l
theorem setGroupCoherency_UniqueGroupIds_ye_hh (gid0 : Nat) (nc0 : Bool) (l : List VfioGroup) (e x : VfioGroup) (hf : ∀ y, ((fun w1 : VfioGroup => { w1 with nonCoherent := nc0 }) y).groupId = y.groupId) (hn : UniqueGroupIds l) (hm : e ∈ l) (hk : e.groupId = gid0) (h : x ∈ setGroupCoherency gid0 nc0 l) : (x ∈ l ∧ x.groupId ≠ gid0) ∨ x = (fun w1 : VfioGroup => { w1 with nonCoherent := nc0 }) e := by
  have q := hn; rw [UniqueGroupIds_n_hh] at q
  rcases setGroupCoherency_groupId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, UniqueGroupIds_VfioGroup_groupId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern setGroupCoherency_UniqueGroupIds_ye_hh => x ∈ setGroupCoherency gid0 nc0 l, e ∈ l
theorem setGroupCoherency_UniqueGroupIds_yk (gid0 : Nat) (nc0 : Bool) (l : List VfioGroup) (hf : ∀ y, ((fun w1 : VfioGroup => { w1 with nonCoherent := nc0 }) y).groupId = y.groupId) (hn : UniqueGroupIds l) (x : VfioGroup) (h : x ∈ setGroupCoherency gid0 nc0 l) : (x ∈ l ∧ x.groupId ≠ gid0) ∨ ∃ y ∈ l, y.groupId = gid0 ∧ x = (fun w1 : VfioGroup => { w1 with nonCoherent := nc0 }) y := by
  rw [UniqueGroupIds_n_hh] at hn; exact setGroupCoherency_groupId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findGroup_pk_hh (gid0 : Nat) (l : List VfioGroup) (e : VfioGroup) (h : findGroup gid0 l = some e) : e ∈ l ∧ (e.groupId == gid0) := by
  induction l generalizing e with
  | nil => simp [findGroup] at h
  | cons a0 t ih => first | grind [findGroup] | (simp only [findGroup] at h; (repeat' split at h) <;> grind)
grind_pattern findGroup_pk_hh => findGroup gid0 l, some e
theorem findGroup_pk (gid0 : Nat) (l : List VfioGroup) (e : VfioGroup) (h : findGroup gid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findGroup] at h
  | cons a0 t ih => first | grind [findGroup] | (simp only [findGroup] at h; (repeat' split at h) <;> grind)
theorem countNonCoherent_ml_hh  (l : List VfioGroup) (e : VfioGroup) (h : e ∈ l) : countNonCoherent  [e] ≤ countNonCoherent  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countNonCoherent]; omega
                    · have := ih g; simp only [countNonCoherent] at *; omega
grind_pattern countNonCoherent_ml_hh => countNonCoherent  l, e ∈ l
theorem removeGroup_rz_hh (gid0 : Nat) (l : List VfioGroup) (h : ∀ y ∈ l, y.groupId ≠ gid0) : removeGroup gid0 l = l := by
  induction l with
  | nil => simp [removeGroup]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeGroup, *]
theorem removeGroup_rk_hh (gid0 : Nat) (l : List VfioGroup) (hn : (l.map (·.groupId)).Nodup) (x : VfioGroup) : x ∈ removeGroup gid0 l ↔ x ∈ l ∧ x.groupId ≠ gid0 := by
  induction l with
  | nil => simp [removeGroup]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeGroup_rz_hh gid0 t; have hm : ∀ y ∈ t, y.groupId ≠ a0.groupId := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.groupId = gid0
    · have w := hz (by rw [← c]; exact hm); simp [removeGroup, c, w]; grind
    · simp [removeGroup, c, i]; grind
theorem countNonCoherent_removeGroup_rm_hh  (gid0 : Nat) (l : List VfioGroup) (e : VfioGroup) (hn : (l.map (·.groupId)).Nodup) (hm : e ∈ l) (hk : e.groupId = gid0) : countNonCoherent  (removeGroup gid0 l) + countNonCoherent  [e] = countNonCoherent  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeGroup_rz_hh gid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeGroup, countNonCoherent, w, hk]; try omega
    · have := i g; have c : ¬ (a0.groupId = gid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeGroup, countNonCoherent, c] at *; omega
theorem List_length_removeGroup_rm_hh  (gid0 : Nat) (l : List VfioGroup) (e : VfioGroup) (hn : (l.map (·.groupId)).Nodup) (hm : e ∈ l) (hk : e.groupId = gid0) : List.length  (removeGroup gid0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeGroup_rz_hh gid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeGroup, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.groupId = gid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeGroup, List.length_cons, c] at *; omega
theorem removeGroup_UniqueGroupIds_ri (gid0 : Nat) (l : List VfioGroup) (hn : UniqueGroupIds l) (x : VfioGroup) (h : x ∈ removeGroup gid0 l) : x ∈ l ∧ x.groupId ≠ gid0 := by
  rw [UniqueGroupIds_n_hh] at hn; exact (removeGroup_rk_hh _ l hn x).1 h
theorem countNonCoherent_removeGroup_UniqueGroupIds_rp_hh  (gid0 : Nat) (l : List VfioGroup) (e : VfioGroup) (hn : UniqueGroupIds l) (hm : e ∈ l) (hk : e.groupId = gid0) : countNonCoherent  (removeGroup gid0 l) + countNonCoherent  [e] = countNonCoherent  l := by
  rw [UniqueGroupIds_n_hh] at hn; exact countNonCoherent_removeGroup_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countNonCoherent_removeGroup_UniqueGroupIds_rp_hh => countNonCoherent  (removeGroup gid0 l), e ∈ l
theorem List_length_removeGroup_UniqueGroupIds_rp_hh  (gid0 : Nat) (l : List VfioGroup) (e : VfioGroup) (hn : UniqueGroupIds l) (hm : e ∈ l) (hk : e.groupId = gid0) : List.length  (removeGroup gid0 l) + List.length  [e] = List.length  l := by
  rw [UniqueGroupIds_n_hh] at hn; exact List_length_removeGroup_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeGroup_UniqueGroupIds_rp_hh => List.length  (removeGroup gid0 l), e ∈ l
theorem countNonCoherent_removeGroup_lx_hh  (gid0 : Nat) (l : List VfioGroup) : countNonCoherent  (removeGroup gid0 l) ≤ countNonCoherent  l := by
  induction l with
  | nil => simp [removeGroup, countNonCoherent]
  | cons a0 t ih => simp only [removeGroup, countNonCoherent]; (repeat' split) <;> simp_all [countNonCoherent] <;> omega
grind_pattern countNonCoherent_removeGroup_lx_hh => countNonCoherent  (removeGroup gid0 l)
--auto
theorem cl (l : List VfioGroup) : countNonCoherent l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a t ih => simp only [countNonCoherent, List.length_cons]; split <;> omega
theorem cr (k : Nat) (l : List VfioGroup) (g : VfioGroup) (h : findGroup k l = some g) : countNonCoherent (removeGroup k l) + (if g.nonCoherent then 1 else 0) = countNonCoherent l := by
  induction l with
  | nil => simp [findGroup] at h
  | cons a t ih => simp only [findGroup] at h; simp only [removeGroup]; split at h
                   · rename_i d; cases h; rw [if_pos d]; simp only [countNonCoherent]; omega
                   · rename_i d; rw [if_neg d]; simp only [countNonCoherent]; have := ih h; omega
theorem cs (k : Nat) (nc : Bool) (l : List VfioGroup) (g : VfioGroup) (h : findGroup k l = some g) : countNonCoherent (setGroupCoherency k nc l) + (if g.nonCoherent then 1 else 0) = countNonCoherent l + (if nc then 1 else 0) := by
  induction l with
  | nil => simp [findGroup] at h
  | cons a t ih => simp only [findGroup] at h; simp only [setGroupCoherency]; split at h
                   · rename_i d; cases h; rw [if_pos d]; simp only [countNonCoherent]; omega
                   · rename_i d; rw [if_neg d]; simp only [countNonCoherent]; have := ih h; omega
theorem vs (k : Nat) (nc : Bool) (m : Nat) (l : List VfioGroup) (h : AllGroupsValid m l) : AllGroupsValid m (setGroupCoherency k nc l) := by
  induction l with
  | nil => exact h
  | cons a t ih => simp only [setGroupCoherency]; split
                   · exact ⟨h.1, h.2⟩
                   · exact ⟨h.1, ih h.2⟩
--nohint cl
--nohint cr
--nohint cs
--nohint vs

set_option maxHeartbeats 0 in
theorem step_ok (s : KvmVfioState) (op : KvmVfioOp) (h : ValidKvmVfio s) : ValidKvmVfio (stepKvmVfio s op) := by
  simp only [ValidKvmVfio] at h
  cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidKvmVfio]); (repeat' apply And.intro)))
  · omega
  · grind [hasGroup, hasGroup_ex_groupId, hasGroup_gx, hasGroup_app_or]
  · grind [hasGroup, hasGroup_ex_groupId, hasGroup_gx, hasGroup_app_or]
  · grind [hasGroup, AllGroupsValid, hasGroup_ex_groupId, AllGroupsValid_cat, AllGroupsValid_mono, AllGroupsValid_lt_groupId, hasGroup_gx, AllGroupsValid_gp, hasGroup_app_or]
  · grind [hasGroup, hasGroup_ex_groupId, hasGroup_gx, hasGroup_app_or]
  · grind [hasGroup, UniqueGroupIds, hasGroup_ex_groupId, hasGroup_gx, hasGroup_app_or, UniqueGroupIds_ap_id]
  · grind [hasGroup, hasGroup_ex_groupId, hasGroup_gx, hasGroup_app_or]
  · grind [hasGroup, countNonCoherent, countNonCoherent_append, hasGroup_ex_groupId, hasGroup_gx, hasGroup_app_or, countNonCoherent_app_add]
  · grind [hasGroup, hasGroup_ex_groupId, hasGroup_gx, hasGroup_app_or]
  · grind [hasGroup, hasGroup_ex_groupId, hasGroup_gx, hasGroup_app_or]
  · omega
  · grind [hasGroup, hasGroup_ex_groupId, hasGroup_gx, hasGroup_app_or]
  · grind [hasGroup, hasGroup_ex_groupId, hasGroup_gx, hasGroup_app_or]
  · grind [hasGroup, AllGroupsValid, hasGroup_ex_groupId, AllGroupsValid_cat, AllGroupsValid_mono, AllGroupsValid_lt_groupId, hasGroup_gx, AllGroupsValid_gp, hasGroup_app_or]
  · grind [hasGroup, hasGroup_ex_groupId, hasGroup_gx, hasGroup_app_or]
  · grind [hasGroup, UniqueGroupIds, hasGroup_ex_groupId, hasGroup_gx, hasGroup_app_or, UniqueGroupIds_ap_id]
  · grind [hasGroup, hasGroup_ex_groupId, hasGroup_gx, hasGroup_app_or]
  · grind [hasGroup, countNonCoherent, countNonCoherent_append, hasGroup_ex_groupId, hasGroup_gx, hasGroup_app_or, countNonCoherent_app_add]
  · grind [hasGroup, hasGroup_ex_groupId, hasGroup_gx, hasGroup_app_or]
  · grind [hasGroup, hasGroup_ex_groupId, hasGroup_gx, hasGroup_app_or]
  · omega
  · grind [findGroup, removeGroup, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_len, removeGroup_mem, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_findGroup_gl, findGroup_pk]
  · grind [findGroup, removeGroup, AllGroupsValid, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_len, removeGroup_mem, AllGroupsValid_cat, AllGroupsValid_removeGroup_p, AllGroupsValid_mono, AllGroupsValid_lt_groupId, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_findGroup_gl, AllGroupsValid_gp, findGroup_pk]
  · grind [findGroup, removeGroup, UniqueGroupIds, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_len, removeGroup_mem, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_findGroup_gl, UniqueGroupIds_ap_id, UniqueGroupIds_removeGroup_id, findGroup_pk, removeGroup_UniqueGroupIds_ri]
  · grind [findGroup, removeGroup, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_len, removeGroup_mem, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_findGroup_gl, findGroup_pk]
  · grind [findGroup, removeGroup, countNonCoherent, findGroup_mem, findGroup_none, findGroup_isNone, countNonCoherent_findGroup_le, countNonCoherent_removeGroup, removeGroup_len, removeGroup_mem, countNonCoherent_append, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_findGroup_gl, countNonCoherent_app_add, countNonCoherent_findGroup_fle, countNonCoherent_removeGroup_frm, findGroup_pk]
  · grind [findGroup, removeGroup, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_len, removeGroup_mem, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_findGroup_gl, findGroup_pk]
  · grind [findGroup, removeGroup, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_len, removeGroup_mem, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_findGroup_gl, findGroup_pk]
  · omega
  · grind [findGroup, removeGroup, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_len, removeGroup_mem, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_findGroup_gl, findGroup_pk]
  · grind [findGroup, removeGroup, AllGroupsValid, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_len, removeGroup_mem, AllGroupsValid_cat, AllGroupsValid_removeGroup_p, AllGroupsValid_mono, AllGroupsValid_lt_groupId, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_findGroup_gl, AllGroupsValid_gp, findGroup_pk]
  · grind [findGroup, removeGroup, UniqueGroupIds, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_len, removeGroup_mem, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_findGroup_gl, UniqueGroupIds_ap_id, UniqueGroupIds_removeGroup_id, findGroup_pk, removeGroup_UniqueGroupIds_ri]
  · grind [findGroup, removeGroup, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_len, removeGroup_mem, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_findGroup_gl, findGroup_pk]
  · grind [findGroup, removeGroup, countNonCoherent, findGroup_mem, findGroup_none, findGroup_isNone, countNonCoherent_findGroup_le, countNonCoherent_removeGroup, removeGroup_len, removeGroup_mem, countNonCoherent_append, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_findGroup_gl, countNonCoherent_app_add, countNonCoherent_findGroup_fle, countNonCoherent_removeGroup_frm, findGroup_pk]
  · have a := cr _ _ _ ‹findGroup _ s.groups = some _›; rw [if_neg (by assumption)] at a; have b := h.2.2.2.2.2.1; rw [b, ← a]; exact cl _
  · grind [findGroup, removeGroup, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_len, removeGroup_mem, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_findGroup_gl, findGroup_pk]
  · omega
  · grind [findGroup, setGroupCoherency, findGroup_mem, findGroup_none, findGroup_isNone, setGroupCoherency_len_le, setGroupCoherency_len_eq, findGroup_gs, findGroup_gn, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, findGroup_pk]
  · exact vs _ _ _ _ h.2.2.1
  · grind [findGroup, setGroupCoherency, UniqueGroupIds, findGroup_mem, findGroup_none, findGroup_isNone, setGroupCoherency_len_le, setGroupCoherency_len_eq, findGroup_gs, findGroup_gn, UniqueGroupIds_ap_id, UniqueGroupIds_setGroupCoherency_id, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, setGroupCoherency_UniqueGroupIds_yk, findGroup_pk]
  · grind [findGroup, setGroupCoherency, findGroup_mem, findGroup_none, findGroup_isNone, setGroupCoherency_len_le, setGroupCoherency_len_eq, findGroup_gs, findGroup_gn, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, findGroup_pk]
  · rename_i k nc _ _ g _ e c d; subst d; have a := cs k true _ _ e; have b := h.2.2.2.2.2.1; have c' : g.nonCoherent = false := by simpa using c
    rw [c'] at a; simp at a; omega
  · rename_i k nc _ _ g _ e c d; subst d; have a := cs k true _ _ e; have b := h.2.2.2.2.2.1; have c' : g.nonCoherent = false := by simpa using c
    rw [c'] at a; simp at a; have := cl (setGroupCoherency k true s.groups); omega
  · grind [findGroup, setGroupCoherency, findGroup_mem, findGroup_none, findGroup_isNone, setGroupCoherency_len_le, setGroupCoherency_len_eq, findGroup_gs, findGroup_gn, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, findGroup_pk]
  · omega
  · grind [findGroup, setGroupCoherency, findGroup_mem, findGroup_none, findGroup_isNone, setGroupCoherency_len_le, setGroupCoherency_len_eq, findGroup_gs, findGroup_gn, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, findGroup_pk]
  · exact vs _ _ _ _ h.2.2.1
  · grind [findGroup, setGroupCoherency, UniqueGroupIds, findGroup_mem, findGroup_none, findGroup_isNone, setGroupCoherency_len_le, setGroupCoherency_len_eq, findGroup_gs, findGroup_gn, UniqueGroupIds_ap_id, UniqueGroupIds_setGroupCoherency_id, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, setGroupCoherency_UniqueGroupIds_yk, findGroup_pk]
  · grind [findGroup, setGroupCoherency, findGroup_mem, findGroup_none, findGroup_isNone, setGroupCoherency_len_le, setGroupCoherency_len_eq, findGroup_gs, findGroup_gn, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, findGroup_pk]
  · rename_i k nc _ _ g _ e c d; have d' : nc = false := by simpa using d
    subst d'; have a := cs k false _ _ e; have b := h.2.2.2.2.2.1; have c' : g.nonCoherent = true := by simpa using c
    rw [c'] at a; simp at a; omega
  · grind [findGroup, setGroupCoherency, findGroup_mem, findGroup_none, findGroup_isNone, setGroupCoherency_len_le, setGroupCoherency_len_eq, findGroup_gs, findGroup_gn, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, findGroup_pk]
  · grind [findGroup, setGroupCoherency, findGroup_mem, findGroup_none, findGroup_isNone, setGroupCoherency_len_le, setGroupCoherency_len_eq, findGroup_gs, findGroup_gn, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, findGroup_pk]
  · omega
  · grind []
  · grind [AllGroupsValid, AllGroupsValid_cat, AllGroupsValid_mono, AllGroupsValid_lt_groupId, AllGroupsValid_gp]
  · grind [UniqueGroupIds, UniqueGroupIds_ap_id]
  · grind []
  · grind [countNonCoherent, countNonCoherent_append, countNonCoherent_app_add]
  · omega
  · grind []
theorem run_ok (ops : List KvmVfioOp) : ∀ s, ValidKvmVfio s → ValidKvmVfio (runKvmVfio s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (mg : Nat) : ValidKvmVfio (initKvmVfio mg) := by
  first | (simp [ValidKvmVfio, initKvmVfio, hasGroup, findGroup, removeGroup, setGroupCoherency, countNonCoherent, AllGroupsValid, UniqueGroupIds, findGroup_mem, findGroup_none, findGroup_isNone, countNonCoherent_findGroup_le, countNonCoherent_removeGroup, removeGroup_len, removeGroup_mem, countNonCoherent_append, setGroupCoherency_len_le, setGroupCoherency_len_eq, hasGroup_ex_groupId, AllGroupsValid_cat, AllGroupsValid_removeGroup_p, AllGroupsValid_mono, AllGroupsValid_lt_groupId, hasGroup_gx, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_hasGroup_gl, removeGroup_findGroup_gl, AllGroupsValid_gp, hasGroup_app_or, countNonCoherent_app_add, UniqueGroupIds_ap_id, UniqueGroupIds_removeGroup_id, UniqueGroupIds_setGroupCoherency_id, countNonCoherent_findGroup_fle, countNonCoherent_removeGroup_frm, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, setGroupCoherency_UniqueGroupIds_yk, findGroup_pk, removeGroup_UniqueGroupIds_ri]; done) | grind [ValidKvmVfio, initKvmVfio, hasGroup, findGroup, removeGroup, setGroupCoherency, countNonCoherent, AllGroupsValid, UniqueGroupIds, findGroup_mem, findGroup_none, findGroup_isNone, countNonCoherent_findGroup_le, countNonCoherent_removeGroup, removeGroup_len, removeGroup_mem, countNonCoherent_append, setGroupCoherency_len_le, setGroupCoherency_len_eq, hasGroup_ex_groupId, AllGroupsValid_cat, AllGroupsValid_removeGroup_p, AllGroupsValid_mono, AllGroupsValid_lt_groupId, hasGroup_gx, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_hasGroup_gl, removeGroup_findGroup_gl, AllGroupsValid_gp, hasGroup_app_or, countNonCoherent_app_add, UniqueGroupIds_ap_id, UniqueGroupIds_removeGroup_id, UniqueGroupIds_setGroupCoherency_id, countNonCoherent_findGroup_fle, countNonCoherent_removeGroup_frm, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, setGroupCoherency_UniqueGroupIds_yk, findGroup_pk, removeGroup_UniqueGroupIds_ri] | (simp [ValidKvmVfio, initKvmVfio, hasGroup, findGroup, removeGroup, setGroupCoherency, countNonCoherent, AllGroupsValid, UniqueGroupIds, findGroup_mem, findGroup_none, findGroup_isNone, countNonCoherent_findGroup_le, countNonCoherent_removeGroup, removeGroup_len, removeGroup_mem, countNonCoherent_append, setGroupCoherency_len_le, setGroupCoherency_len_eq, hasGroup_ex_groupId, AllGroupsValid_cat, AllGroupsValid_removeGroup_p, AllGroupsValid_mono, AllGroupsValid_lt_groupId, hasGroup_gx, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_hasGroup_gl, removeGroup_findGroup_gl, AllGroupsValid_gp, hasGroup_app_or, countNonCoherent_app_add, UniqueGroupIds_ap_id, UniqueGroupIds_removeGroup_id, UniqueGroupIds_setGroupCoherency_id, countNonCoherent_findGroup_fle, countNonCoherent_removeGroup_frm, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, setGroupCoherency_UniqueGroupIds_yk, findGroup_pk, removeGroup_UniqueGroupIds_ri]; omega)
theorem reach_ok (mg : Nat) (ops : List KvmVfioOp) : ValidKvmVfio (runKvmVfio (initKvmVfio mg) ops) := run_ok ops _ (init_ok mg)
grind_pattern reach_ok => runKvmVfio (initKvmVfio mg) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidKvmVfio, initKvmVfio, hasGroup, findGroup, removeGroup, setGroupCoherency, countNonCoherent, AllGroupsValid, UniqueGroupIds, findGroup_mem, findGroup_none, findGroup_isNone, countNonCoherent_findGroup_le, countNonCoherent_removeGroup, removeGroup_len, removeGroup_mem, countNonCoherent_append, setGroupCoherency_len_le, setGroupCoherency_len_eq, hasGroup_ex_groupId, AllGroupsValid_cat, AllGroupsValid_removeGroup_p, AllGroupsValid_mono, AllGroupsValid_lt_groupId, hasGroup_gx, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_hasGroup_gl, removeGroup_findGroup_gl, AllGroupsValid_gp, hasGroup_app_or, countNonCoherent_app_add, UniqueGroupIds_ap_id, UniqueGroupIds_removeGroup_id, UniqueGroupIds_setGroupCoherency_id, countNonCoherent_findGroup_fle, countNonCoherent_removeGroup_frm, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, setGroupCoherency_UniqueGroupIds_yk, findGroup_pk, removeGroup_UniqueGroupIds_ri]; done) | grind [ValidKvmVfio, initKvmVfio, hasGroup, findGroup, removeGroup, setGroupCoherency, countNonCoherent, AllGroupsValid, UniqueGroupIds, findGroup_mem, findGroup_none, findGroup_isNone, countNonCoherent_findGroup_le, countNonCoherent_removeGroup, removeGroup_len, removeGroup_mem, countNonCoherent_append, setGroupCoherency_len_le, setGroupCoherency_len_eq, hasGroup_ex_groupId, AllGroupsValid_cat, AllGroupsValid_removeGroup_p, AllGroupsValid_mono, AllGroupsValid_lt_groupId, hasGroup_gx, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_hasGroup_gl, removeGroup_findGroup_gl, AllGroupsValid_gp, hasGroup_app_or, countNonCoherent_app_add, UniqueGroupIds_ap_id, UniqueGroupIds_removeGroup_id, UniqueGroupIds_setGroupCoherency_id, countNonCoherent_findGroup_fle, countNonCoherent_removeGroup_frm, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, setGroupCoherency_UniqueGroupIds_yk, findGroup_pk, removeGroup_UniqueGroupIds_ri] | (simp [ValidKvmVfio, initKvmVfio, hasGroup, findGroup, removeGroup, setGroupCoherency, countNonCoherent, AllGroupsValid, UniqueGroupIds, findGroup_mem, findGroup_none, findGroup_isNone, countNonCoherent_findGroup_le, countNonCoherent_removeGroup, removeGroup_len, removeGroup_mem, countNonCoherent_append, setGroupCoherency_len_le, setGroupCoherency_len_eq, hasGroup_ex_groupId, AllGroupsValid_cat, AllGroupsValid_removeGroup_p, AllGroupsValid_mono, AllGroupsValid_lt_groupId, hasGroup_gx, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_hasGroup_gl, removeGroup_findGroup_gl, AllGroupsValid_gp, hasGroup_app_or, countNonCoherent_app_add, UniqueGroupIds_ap_id, UniqueGroupIds_removeGroup_id, UniqueGroupIds_setGroupCoherency_id, countNonCoherent_findGroup_fle, countNonCoherent_removeGroup_frm, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, setGroupCoherency_UniqueGroupIds_yk, findGroup_pk, removeGroup_UniqueGroupIds_ri]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasGroup, findGroup, removeGroup, setGroupCoherency, countNonCoherent, AllGroupsValid, UniqueGroupIds, findGroup_mem, findGroup_none, findGroup_isNone, countNonCoherent_findGroup_le, countNonCoherent_removeGroup, removeGroup_len, removeGroup_mem, countNonCoherent_append, setGroupCoherency_len_le, setGroupCoherency_len_eq, hasGroup_ex_groupId, AllGroupsValid_cat, AllGroupsValid_removeGroup_p, AllGroupsValid_mono, AllGroupsValid_lt_groupId, hasGroup_gx, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_hasGroup_gl, removeGroup_findGroup_gl, AllGroupsValid_gp, hasGroup_app_or, countNonCoherent_app_add, UniqueGroupIds_ap_id, UniqueGroupIds_removeGroup_id, UniqueGroupIds_setGroupCoherency_id, countNonCoherent_findGroup_fle, countNonCoherent_removeGroup_frm, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, setGroupCoherency_UniqueGroupIds_yk, findGroup_pk, removeGroup_UniqueGroupIds_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | rfl | grind [hasGroup, findGroup, removeGroup, setGroupCoherency, countNonCoherent, AllGroupsValid, UniqueGroupIds, findGroup_mem, findGroup_none, findGroup_isNone, countNonCoherent_findGroup_le, countNonCoherent_removeGroup, removeGroup_len, removeGroup_mem, countNonCoherent_append, setGroupCoherency_len_le, setGroupCoherency_len_eq, hasGroup_ex_groupId, AllGroupsValid_cat, AllGroupsValid_removeGroup_p, AllGroupsValid_mono, AllGroupsValid_lt_groupId, hasGroup_gx, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_hasGroup_gl, removeGroup_findGroup_gl, AllGroupsValid_gp, hasGroup_app_or, countNonCoherent_app_add, UniqueGroupIds_ap_id, UniqueGroupIds_removeGroup_id, UniqueGroupIds_setGroupCoherency_id, countNonCoherent_findGroup_fle, countNonCoherent_removeGroup_frm, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, setGroupCoherency_UniqueGroupIds_yk, findGroup_pk, removeGroup_UniqueGroupIds_ri]))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | (simp_all [runKvmVfio]; done)
       | cons op t ih =>
         simp only [runKvmVfio] at *
         apply ih <;> (cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | assumption | omega | (simp_all; done) | grind [ValidKvmVfio, Option.isSome, hasGroup, findGroup, removeGroup, setGroupCoherency, countNonCoherent, AllGroupsValid, UniqueGroupIds, findGroup_mem, findGroup_none, findGroup_isNone, countNonCoherent_findGroup_le, countNonCoherent_removeGroup, removeGroup_len, removeGroup_mem, countNonCoherent_append, setGroupCoherency_len_le, setGroupCoherency_len_eq, hasGroup_ex_groupId, AllGroupsValid_cat, AllGroupsValid_removeGroup_p, AllGroupsValid_mono, AllGroupsValid_lt_groupId, hasGroup_gx, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_hasGroup_gl, removeGroup_findGroup_gl, AllGroupsValid_gp, hasGroup_app_or, countNonCoherent_app_add, UniqueGroupIds_ap_id, UniqueGroupIds_removeGroup_id, UniqueGroupIds_setGroupCoherency_id, countNonCoherent_findGroup_fle, countNonCoherent_removeGroup_frm, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, setGroupCoherency_UniqueGroupIds_yk, findGroup_pk, removeGroup_UniqueGroupIds_ri]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasGroup, findGroup, removeGroup, setGroupCoherency, countNonCoherent, AllGroupsValid, UniqueGroupIds, findGroup_mem, findGroup_none, findGroup_isNone, countNonCoherent_findGroup_le, countNonCoherent_removeGroup, removeGroup_len, removeGroup_mem, countNonCoherent_append, setGroupCoherency_len_le, setGroupCoherency_len_eq, hasGroup_ex_groupId, AllGroupsValid_cat, AllGroupsValid_removeGroup_p, AllGroupsValid_mono, AllGroupsValid_lt_groupId, hasGroup_gx, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_hasGroup_gl, removeGroup_findGroup_gl, AllGroupsValid_gp, hasGroup_app_or, countNonCoherent_app_add, UniqueGroupIds_ap_id, UniqueGroupIds_removeGroup_id, UniqueGroupIds_setGroupCoherency_id, countNonCoherent_findGroup_fle, countNonCoherent_removeGroup_frm, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, setGroupCoherency_UniqueGroupIds_yk, findGroup_pk, removeGroup_UniqueGroupIds_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | rfl | grind [hasGroup, findGroup, removeGroup, setGroupCoherency, countNonCoherent, AllGroupsValid, UniqueGroupIds, findGroup_mem, findGroup_none, findGroup_isNone, countNonCoherent_findGroup_le, countNonCoherent_removeGroup, removeGroup_len, removeGroup_mem, countNonCoherent_append, setGroupCoherency_len_le, setGroupCoherency_len_eq, hasGroup_ex_groupId, AllGroupsValid_cat, AllGroupsValid_removeGroup_p, AllGroupsValid_mono, AllGroupsValid_lt_groupId, hasGroup_gx, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_hasGroup_gl, removeGroup_findGroup_gl, AllGroupsValid_gp, hasGroup_app_or, countNonCoherent_app_add, UniqueGroupIds_ap_id, UniqueGroupIds_removeGroup_id, UniqueGroupIds_setGroupCoherency_id, countNonCoherent_findGroup_fle, countNonCoherent_removeGroup_frm, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, setGroupCoherency_UniqueGroupIds_yk, findGroup_pk, removeGroup_UniqueGroupIds_ri]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasGroup, findGroup, removeGroup, setGroupCoherency, countNonCoherent, AllGroupsValid, UniqueGroupIds, findGroup_mem, findGroup_none, findGroup_isNone, countNonCoherent_findGroup_le, countNonCoherent_removeGroup, removeGroup_len, removeGroup_mem, countNonCoherent_append, setGroupCoherency_len_le, setGroupCoherency_len_eq, hasGroup_ex_groupId, AllGroupsValid_cat, AllGroupsValid_removeGroup_p, AllGroupsValid_mono, AllGroupsValid_lt_groupId, hasGroup_gx, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_hasGroup_gl, removeGroup_findGroup_gl, AllGroupsValid_gp, hasGroup_app_or, countNonCoherent_app_add, UniqueGroupIds_ap_id, UniqueGroupIds_removeGroup_id, UniqueGroupIds_setGroupCoherency_id, countNonCoherent_findGroup_fle, countNonCoherent_removeGroup_frm, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, setGroupCoherency_UniqueGroupIds_yk, findGroup_pk, removeGroup_UniqueGroupIds_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | rfl | grind [hasGroup, findGroup, removeGroup, setGroupCoherency, countNonCoherent, AllGroupsValid, UniqueGroupIds, findGroup_mem, findGroup_none, findGroup_isNone, countNonCoherent_findGroup_le, countNonCoherent_removeGroup, removeGroup_len, removeGroup_mem, countNonCoherent_append, setGroupCoherency_len_le, setGroupCoherency_len_eq, hasGroup_ex_groupId, AllGroupsValid_cat, AllGroupsValid_removeGroup_p, AllGroupsValid_mono, AllGroupsValid_lt_groupId, hasGroup_gx, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_hasGroup_gl, removeGroup_findGroup_gl, AllGroupsValid_gp, hasGroup_app_or, countNonCoherent_app_add, UniqueGroupIds_ap_id, UniqueGroupIds_removeGroup_id, UniqueGroupIds_setGroupCoherency_id, countNonCoherent_findGroup_fle, countNonCoherent_removeGroup_frm, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, setGroupCoherency_UniqueGroupIds_yk, findGroup_pk, removeGroup_UniqueGroupIds_ri]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasGroup, findGroup, removeGroup, setGroupCoherency, countNonCoherent, AllGroupsValid, UniqueGroupIds, findGroup_mem, findGroup_none, findGroup_isNone, countNonCoherent_findGroup_le, countNonCoherent_removeGroup, removeGroup_len, removeGroup_mem, countNonCoherent_append, setGroupCoherency_len_le, setGroupCoherency_len_eq, hasGroup_ex_groupId, AllGroupsValid_cat, AllGroupsValid_removeGroup_p, AllGroupsValid_mono, AllGroupsValid_lt_groupId, hasGroup_gx, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_hasGroup_gl, removeGroup_findGroup_gl, AllGroupsValid_gp, hasGroup_app_or, countNonCoherent_app_add, UniqueGroupIds_ap_id, UniqueGroupIds_removeGroup_id, UniqueGroupIds_setGroupCoherency_id, countNonCoherent_findGroup_fle, countNonCoherent_removeGroup_frm, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, setGroupCoherency_UniqueGroupIds_yk, findGroup_pk, removeGroup_UniqueGroupIds_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | rfl | grind [hasGroup, findGroup, removeGroup, setGroupCoherency, countNonCoherent, AllGroupsValid, UniqueGroupIds, findGroup_mem, findGroup_none, findGroup_isNone, countNonCoherent_findGroup_le, countNonCoherent_removeGroup, removeGroup_len, removeGroup_mem, countNonCoherent_append, setGroupCoherency_len_le, setGroupCoherency_len_eq, hasGroup_ex_groupId, AllGroupsValid_cat, AllGroupsValid_removeGroup_p, AllGroupsValid_mono, AllGroupsValid_lt_groupId, hasGroup_gx, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_hasGroup_gl, removeGroup_findGroup_gl, AllGroupsValid_gp, hasGroup_app_or, countNonCoherent_app_add, UniqueGroupIds_ap_id, UniqueGroupIds_removeGroup_id, UniqueGroupIds_setGroupCoherency_id, countNonCoherent_findGroup_fle, countNonCoherent_removeGroup_frm, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, setGroupCoherency_UniqueGroupIds_yk, findGroup_pk, removeGroup_UniqueGroupIds_ri]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasGroup, findGroup, removeGroup, setGroupCoherency, countNonCoherent, AllGroupsValid, UniqueGroupIds, findGroup_mem, findGroup_none, findGroup_isNone, countNonCoherent_findGroup_le, countNonCoherent_removeGroup, removeGroup_len, removeGroup_mem, countNonCoherent_append, setGroupCoherency_len_le, setGroupCoherency_len_eq, hasGroup_ex_groupId, AllGroupsValid_cat, AllGroupsValid_removeGroup_p, AllGroupsValid_mono, AllGroupsValid_lt_groupId, hasGroup_gx, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_hasGroup_gl, removeGroup_findGroup_gl, AllGroupsValid_gp, hasGroup_app_or, countNonCoherent_app_add, UniqueGroupIds_ap_id, UniqueGroupIds_removeGroup_id, UniqueGroupIds_setGroupCoherency_id, countNonCoherent_findGroup_fle, countNonCoherent_removeGroup_frm, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, setGroupCoherency_UniqueGroupIds_yk, findGroup_pk, removeGroup_UniqueGroupIds_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | rfl | grind [hasGroup, findGroup, removeGroup, setGroupCoherency, countNonCoherent, AllGroupsValid, UniqueGroupIds, findGroup_mem, findGroup_none, findGroup_isNone, countNonCoherent_findGroup_le, countNonCoherent_removeGroup, removeGroup_len, removeGroup_mem, countNonCoherent_append, setGroupCoherency_len_le, setGroupCoherency_len_eq, hasGroup_ex_groupId, AllGroupsValid_cat, AllGroupsValid_removeGroup_p, AllGroupsValid_mono, AllGroupsValid_lt_groupId, hasGroup_gx, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_hasGroup_gl, removeGroup_findGroup_gl, AllGroupsValid_gp, hasGroup_app_or, countNonCoherent_app_add, UniqueGroupIds_ap_id, UniqueGroupIds_removeGroup_id, UniqueGroupIds_setGroupCoherency_id, countNonCoherent_findGroup_fle, countNonCoherent_removeGroup_frm, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, setGroupCoherency_UniqueGroupIds_yk, findGroup_pk, removeGroup_UniqueGroupIds_ri]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasGroup, findGroup, removeGroup, setGroupCoherency, countNonCoherent, AllGroupsValid, UniqueGroupIds, findGroup_mem, findGroup_none, findGroup_isNone, countNonCoherent_findGroup_le, countNonCoherent_removeGroup, removeGroup_len, removeGroup_mem, countNonCoherent_append, setGroupCoherency_len_le, setGroupCoherency_len_eq, hasGroup_ex_groupId, AllGroupsValid_cat, AllGroupsValid_removeGroup_p, AllGroupsValid_mono, AllGroupsValid_lt_groupId, hasGroup_gx, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_hasGroup_gl, removeGroup_findGroup_gl, AllGroupsValid_gp, hasGroup_app_or, countNonCoherent_app_add, UniqueGroupIds_ap_id, UniqueGroupIds_removeGroup_id, UniqueGroupIds_setGroupCoherency_id, countNonCoherent_findGroup_fle, countNonCoherent_removeGroup_frm, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, setGroupCoherency_UniqueGroupIds_yk, findGroup_pk, removeGroup_UniqueGroupIds_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | rfl | grind [hasGroup, findGroup, removeGroup, setGroupCoherency, countNonCoherent, AllGroupsValid, UniqueGroupIds, findGroup_mem, findGroup_none, findGroup_isNone, countNonCoherent_findGroup_le, countNonCoherent_removeGroup, removeGroup_len, removeGroup_mem, countNonCoherent_append, setGroupCoherency_len_le, setGroupCoherency_len_eq, hasGroup_ex_groupId, AllGroupsValid_cat, AllGroupsValid_removeGroup_p, AllGroupsValid_mono, AllGroupsValid_lt_groupId, hasGroup_gx, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_hasGroup_gl, removeGroup_findGroup_gl, AllGroupsValid_gp, hasGroup_app_or, countNonCoherent_app_add, UniqueGroupIds_ap_id, UniqueGroupIds_removeGroup_id, UniqueGroupIds_setGroupCoherency_id, countNonCoherent_findGroup_fle, countNonCoherent_removeGroup_frm, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, setGroupCoherency_UniqueGroupIds_yk, findGroup_pk, removeGroup_UniqueGroupIds_ri]))
  · (simp_all [hasGroup, findGroup, removeGroup, setGroupCoherency, countNonCoherent, AllGroupsValid, UniqueGroupIds, initKvmVfio, stepKvmVfio, runKvmVfio, ValidKvmVfio, kvmVfioWitnessTrace, findGroup_mem, findGroup_none, findGroup_isNone, countNonCoherent_findGroup_le, countNonCoherent_removeGroup, removeGroup_len, removeGroup_mem, countNonCoherent_append, setGroupCoherency_len_le, setGroupCoherency_len_eq, hasGroup_ex_groupId, AllGroupsValid_cat, AllGroupsValid_removeGroup_p, AllGroupsValid_mono, AllGroupsValid_lt_groupId, hasGroup_gx, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_hasGroup_gl, removeGroup_findGroup_gl, AllGroupsValid_gp, hasGroup_app_or, countNonCoherent_app_add, UniqueGroupIds_ap_id, UniqueGroupIds_removeGroup_id, UniqueGroupIds_setGroupCoherency_id, countNonCoherent_findGroup_fle, countNonCoherent_removeGroup_frm, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, setGroupCoherency_UniqueGroupIds_yk, findGroup_pk, removeGroup_UniqueGroupIds_ri]; done)
  · (simp_all [hasGroup, findGroup, removeGroup, setGroupCoherency, countNonCoherent, AllGroupsValid, UniqueGroupIds, initKvmVfio, stepKvmVfio, runKvmVfio, ValidKvmVfio, kvmVfioWitnessTrace, findGroup_mem, findGroup_none, findGroup_isNone, countNonCoherent_findGroup_le, countNonCoherent_removeGroup, removeGroup_len, removeGroup_mem, countNonCoherent_append, setGroupCoherency_len_le, setGroupCoherency_len_eq, hasGroup_ex_groupId, AllGroupsValid_cat, AllGroupsValid_removeGroup_p, AllGroupsValid_mono, AllGroupsValid_lt_groupId, hasGroup_gx, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_hasGroup_gl, removeGroup_findGroup_gl, AllGroupsValid_gp, hasGroup_app_or, countNonCoherent_app_add, UniqueGroupIds_ap_id, UniqueGroupIds_removeGroup_id, UniqueGroupIds_setGroupCoherency_id, countNonCoherent_findGroup_fle, countNonCoherent_removeGroup_frm, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, setGroupCoherency_UniqueGroupIds_yk, findGroup_pk, removeGroup_UniqueGroupIds_ri]; done)
  · (simp_all [hasGroup, findGroup, removeGroup, setGroupCoherency, countNonCoherent, AllGroupsValid, UniqueGroupIds, initKvmVfio, stepKvmVfio, runKvmVfio, ValidKvmVfio, kvmVfioWitnessTrace, findGroup_mem, findGroup_none, findGroup_isNone, countNonCoherent_findGroup_le, countNonCoherent_removeGroup, removeGroup_len, removeGroup_mem, countNonCoherent_append, setGroupCoherency_len_le, setGroupCoherency_len_eq, hasGroup_ex_groupId, AllGroupsValid_cat, AllGroupsValid_removeGroup_p, AllGroupsValid_mono, AllGroupsValid_lt_groupId, hasGroup_gx, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_hasGroup_gl, removeGroup_findGroup_gl, AllGroupsValid_gp, hasGroup_app_or, countNonCoherent_app_add, UniqueGroupIds_ap_id, UniqueGroupIds_removeGroup_id, UniqueGroupIds_setGroupCoherency_id, countNonCoherent_findGroup_fle, countNonCoherent_removeGroup_frm, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, setGroupCoherency_UniqueGroupIds_yk, findGroup_pk, removeGroup_UniqueGroupIds_ri]; done)
  · (simp_all [hasGroup, findGroup, removeGroup, setGroupCoherency, countNonCoherent, AllGroupsValid, UniqueGroupIds, initKvmVfio, stepKvmVfio, runKvmVfio, ValidKvmVfio, kvmVfioWitnessTrace, findGroup_mem, findGroup_none, findGroup_isNone, countNonCoherent_findGroup_le, countNonCoherent_removeGroup, removeGroup_len, removeGroup_mem, countNonCoherent_append, setGroupCoherency_len_le, setGroupCoherency_len_eq, hasGroup_ex_groupId, AllGroupsValid_cat, AllGroupsValid_removeGroup_p, AllGroupsValid_mono, AllGroupsValid_lt_groupId, hasGroup_gx, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_hasGroup_gl, removeGroup_findGroup_gl, AllGroupsValid_gp, hasGroup_app_or, countNonCoherent_app_add, UniqueGroupIds_ap_id, UniqueGroupIds_removeGroup_id, UniqueGroupIds_setGroupCoherency_id, countNonCoherent_findGroup_fle, countNonCoherent_removeGroup_frm, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, setGroupCoherency_UniqueGroupIds_yk, findGroup_pk, removeGroup_UniqueGroupIds_ri]; done)
  · grind [ValidKvmVfio, stepKvmVfio, hasGroup, findGroup, removeGroup, setGroupCoherency, countNonCoherent, AllGroupsValid, UniqueGroupIds, findGroup_mem, findGroup_none, findGroup_isNone, countNonCoherent_findGroup_le, countNonCoherent_removeGroup, removeGroup_len, removeGroup_mem, countNonCoherent_append, setGroupCoherency_len_le, setGroupCoherency_len_eq, hasGroup_ex_groupId, AllGroupsValid_cat, AllGroupsValid_removeGroup_p, AllGroupsValid_mono, AllGroupsValid_lt_groupId, hasGroup_gx, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_hasGroup_gl, removeGroup_findGroup_gl, AllGroupsValid_gp, hasGroup_app_or, countNonCoherent_app_add, UniqueGroupIds_ap_id, UniqueGroupIds_removeGroup_id, UniqueGroupIds_setGroupCoherency_id, countNonCoherent_findGroup_fle, countNonCoherent_removeGroup_frm, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, setGroupCoherency_UniqueGroupIds_yk, findGroup_pk, removeGroup_UniqueGroupIds_ri]
  · grind [ValidKvmVfio, stepKvmVfio, hasGroup, findGroup, removeGroup, setGroupCoherency, countNonCoherent, AllGroupsValid, UniqueGroupIds, findGroup_mem, findGroup_none, findGroup_isNone, countNonCoherent_findGroup_le, countNonCoherent_removeGroup, removeGroup_len, removeGroup_mem, countNonCoherent_append, setGroupCoherency_len_le, setGroupCoherency_len_eq, hasGroup_ex_groupId, AllGroupsValid_cat, AllGroupsValid_removeGroup_p, AllGroupsValid_mono, AllGroupsValid_lt_groupId, hasGroup_gx, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_hasGroup_gl, removeGroup_findGroup_gl, AllGroupsValid_gp, hasGroup_app_or, countNonCoherent_app_add, UniqueGroupIds_ap_id, UniqueGroupIds_removeGroup_id, UniqueGroupIds_setGroupCoherency_id, countNonCoherent_findGroup_fle, countNonCoherent_removeGroup_frm, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, setGroupCoherency_UniqueGroupIds_yk, findGroup_pk, removeGroup_UniqueGroupIds_ri]
  · grind [ValidKvmVfio, stepKvmVfio, hasGroup, findGroup, removeGroup, setGroupCoherency, countNonCoherent, AllGroupsValid, UniqueGroupIds, findGroup_mem, findGroup_none, findGroup_isNone, countNonCoherent_findGroup_le, countNonCoherent_removeGroup, removeGroup_len, removeGroup_mem, countNonCoherent_append, setGroupCoherency_len_le, setGroupCoherency_len_eq, hasGroup_ex_groupId, AllGroupsValid_cat, AllGroupsValid_removeGroup_p, AllGroupsValid_mono, AllGroupsValid_lt_groupId, hasGroup_gx, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_hasGroup_gl, removeGroup_findGroup_gl, AllGroupsValid_gp, hasGroup_app_or, countNonCoherent_app_add, UniqueGroupIds_ap_id, UniqueGroupIds_removeGroup_id, UniqueGroupIds_setGroupCoherency_id, countNonCoherent_findGroup_fle, countNonCoherent_removeGroup_frm, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, setGroupCoherency_UniqueGroupIds_yk, findGroup_pk, removeGroup_UniqueGroupIds_ri]
  · grind [ValidKvmVfio, stepKvmVfio, hasGroup, findGroup, removeGroup, setGroupCoherency, countNonCoherent, AllGroupsValid, UniqueGroupIds, findGroup_mem, findGroup_none, findGroup_isNone, countNonCoherent_findGroup_le, countNonCoherent_removeGroup, removeGroup_len, removeGroup_mem, countNonCoherent_append, setGroupCoherency_len_le, setGroupCoherency_len_eq, hasGroup_ex_groupId, AllGroupsValid_cat, AllGroupsValid_removeGroup_p, AllGroupsValid_mono, AllGroupsValid_lt_groupId, hasGroup_gx, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_hasGroup_gl, removeGroup_findGroup_gl, AllGroupsValid_gp, hasGroup_app_or, countNonCoherent_app_add, UniqueGroupIds_ap_id, UniqueGroupIds_removeGroup_id, UniqueGroupIds_setGroupCoherency_id, countNonCoherent_findGroup_fle, countNonCoherent_removeGroup_frm, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, setGroupCoherency_UniqueGroupIds_yk, findGroup_pk, removeGroup_UniqueGroupIds_ri]
  · grind [ValidKvmVfio, stepKvmVfio, hasGroup, findGroup, removeGroup, setGroupCoherency, countNonCoherent, AllGroupsValid, UniqueGroupIds, findGroup_mem, findGroup_none, findGroup_isNone, countNonCoherent_findGroup_le, countNonCoherent_removeGroup, removeGroup_len, removeGroup_mem, countNonCoherent_append, setGroupCoherency_len_le, setGroupCoherency_len_eq, hasGroup_ex_groupId, AllGroupsValid_cat, AllGroupsValid_removeGroup_p, AllGroupsValid_mono, AllGroupsValid_lt_groupId, hasGroup_gx, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gk, removeGroup_hasGroup_gl, removeGroup_findGroup_gl, AllGroupsValid_gp, hasGroup_app_or, countNonCoherent_app_add, UniqueGroupIds_ap_id, UniqueGroupIds_removeGroup_id, UniqueGroupIds_setGroupCoherency_id, countNonCoherent_findGroup_fle, countNonCoherent_removeGroup_frm, setGroupCoherency_yw, setGroupCoherency_findGroup_fs, setGroupCoherency_findGroup_fo, setGroupCoherency_UniqueGroupIds_yk, findGroup_pk, removeGroup_UniqueGroupIds_ri]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
