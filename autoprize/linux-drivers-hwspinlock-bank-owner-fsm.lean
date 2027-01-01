/-
  AutoPrize (autoprize.org), problem linux-drivers-hwspinlock-bank-owner-fsm
  Accepted 2026-12-31, proof id 60155, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findHwSlot_mem (k : Nat) (l : List HwSpinSlot) (e : HwSpinSlot) (h : findHwSlot k l = some e) : e ∈ l ∧ e.lockId = k := by
  induction l <;> first | grind [findHwSlot] | grind (splits := 20) [findHwSlot, Option.isSome]
theorem findHwSlot_none (k : Nat) (l : List HwSpinSlot) (h : findHwSlot k l = none) : ∀ e ∈ l, e.lockId ≠ k := by
  induction l <;> first | grind [findHwSlot] | grind (splits := 20) [findHwSlot, Option.isSome]
theorem findHwSlot_isNone (k : Nat) (l : List HwSpinSlot) (h : (findHwSlot k l).isSome = false) : findHwSlot k l = none := by
  induction l <;> first | grind [findHwSlot, Option.isSome] | grind (splits := 20) [findHwSlot, Option.isSome, Option.isSome]
theorem countLocked_findHwSlot_le (k : Nat) (l : List HwSpinSlot) (e : HwSpinSlot) (h : findHwSlot k l = some e) : ((if e.locked then 1 else 0)) ≤ countLocked l := by
  induction l <;> first | grind [findHwSlot, countLocked] | grind (splits := 20) [findHwSlot, countLocked, Option.isSome]
theorem removeHwSlot_mem (k : Nat) (l : List HwSpinSlot) (x : HwSpinSlot) (h : x ∈ removeHwSlot k l) : x ∈ l := by
  induction l <;> first | grind [removeHwSlot] | grind (splits := 20) [removeHwSlot, Option.isSome]
theorem countLocked_append (l m : List HwSpinSlot) : countLocked (l ++ m) = countLocked l + countLocked m := by
  induction l <;> first | grind [countLocked] | grind (splits := 20) [countLocked, Option.isSome]
theorem setSlotLocked_len_le (lid : Nat) (lk : Bool) (l : List HwSpinSlot) : (setSlotLocked lid lk l).length ≤ l.length := by
  induction l <;> first | grind [setSlotLocked] | grind (splits := 20) [setSlotLocked, Option.isSome]
theorem setSlotLocked_len_eq (lid : Nat) (lk : Bool) (l : List HwSpinSlot) : (setSlotLocked lid lk l).length = l.length := by
  induction l <;> first | grind [setSlotLocked] | grind (splits := 20) [setSlotLocked, Option.isSome]
theorem AllSlotsValid_cat (k : Nat) (l m : List HwSpinSlot) : AllSlotsValid k (l ++ m) ↔ AllSlotsValid k l ∧ AllSlotsValid k m := by
  induction l <;> first | grind [AllSlotsValid] | grind (splits := 20) [AllSlotsValid, Option.isSome]
theorem AllSlotsValid_removeHwSlot_p (k : Nat) (q : Nat) (l : List HwSpinSlot) (h : AllSlotsValid k l) : AllSlotsValid k (removeHwSlot q l) := by
  induction l <;> first | grind [AllSlotsValid, removeHwSlot] | grind (splits := 20) [AllSlotsValid, removeHwSlot, Option.isSome]
theorem AllSlotsValid_mono (k j : Nat) (l : List HwSpinSlot) (h : AllSlotsValid k l) (hj : k ≤ j) : AllSlotsValid j l := by
  induction l <;> first | grind [AllSlotsValid] | grind (splits := 20) [AllSlotsValid, Option.isSome]
theorem AllSlotsValid_lt_lockId (k : Nat) (l : List HwSpinSlot) (e : HwSpinSlot) (h : AllSlotsValid k l) (hm : e ∈ l) : e.lockId < k := by
  induction l <;> first | grind [AllSlotsValid] | grind (splits := 20) [AllSlotsValid, Option.isSome]
theorem findHwSlot_gs (lid : Nat) (l : List HwSpinSlot) (x : HwSpinSlot) (h : findHwSlot lid l = some x) : x ∈ l ∧ (x.lockId == lid) := by
  induction l <;> first | grind [findHwSlot] | grind (splits := 20) [findHwSlot, Option.isSome]
theorem findHwSlot_gn (lid : Nat) (l : List HwSpinSlot) (h : findHwSlot lid l = none) : ∀ x ∈ l, ¬(x.lockId == lid) := by
  induction l <;> first | grind [findHwSlot] | grind (splits := 20) [findHwSlot, Option.isSome]
theorem removeHwSlot_gm (lid : Nat) (l : List HwSpinSlot) (x : HwSpinSlot) (h : x ∈ removeHwSlot lid l) : x ∈ l := by
  induction l <;> first | grind [removeHwSlot] | grind (splits := 20) [removeHwSlot, Option.isSome]
theorem removeHwSlot_gi (lid : Nat) (l : List HwSpinSlot) (x : HwSpinSlot) : x ∈ removeHwSlot lid l ↔ x ∈ l ∧ ¬(x.lockId == lid) := by
  induction l <;> first | grind [removeHwSlot] | grind (splits := 20) [removeHwSlot, Option.isSome]
theorem AllSlotsValid_gp (n : Nat) (l : List HwSpinSlot) : AllSlotsValid n l ↔ ∀ x ∈ l, (x.lockId < n ∧ 0 < x.ownerId) := by
  induction l <;> first | grind [AllSlotsValid] | grind (splits := 20) [AllSlotsValid, Option.isSome]
theorem countLocked_app_add  (l m : List HwSpinSlot) : countLocked  (l ++ m) = countLocked  l + countLocked  m := by
  induction l <;> first | grind [countLocked] | grind (splits := 20) [countLocked, Option.isSome]
theorem UniqueLockIds_n_hh (l : List HwSpinSlot) : (UniqueLockIds l) ↔ (l.map (·.lockId)).Nodup := by
  induction l with
  | nil => simp [UniqueLockIds]
  | cons a0 t ih => simp only [UniqueLockIds, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem UniqueLockIds_ap_id (a : HwSpinSlot) (l : List HwSpinSlot) (h : UniqueLockIds l) (h2 : ∀ x ∈ l, x.lockId ≠ a.lockId) : UniqueLockIds (l ++ [a]) := by
  rw [UniqueLockIds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem setSlotLocked_lockId_s_hh (lid : Nat) (lk : Bool) (l : List HwSpinSlot) : ((setSlotLocked lid lk l).map (·.lockId)).Sublist (l.map (·.lockId)) := by
  induction l with
  | nil => simp [setSlotLocked]
  | cons a0 t ih =>
    simp only [setSlotLocked, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem UniqueLockIds_setSlotLocked_id (lid : Nat) (lk : Bool) (l : List HwSpinSlot) (h : UniqueLockIds l) : UniqueLockIds (setSlotLocked lid lk l) := by
  rw [UniqueLockIds_n_hh] at h ⊢; exact h.sublist (setSlotLocked_lockId_s_hh lid lk l)
theorem removeHwSlot_lockId_s_hh (lid : Nat) (l : List HwSpinSlot) : ((removeHwSlot lid l).map (·.lockId)).Sublist (l.map (·.lockId)) := by
  induction l with
  | nil => simp [removeHwSlot]
  | cons a0 t ih =>
    simp only [removeHwSlot, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem UniqueLockIds_removeHwSlot_id (lid : Nat) (l : List HwSpinSlot) (h : UniqueLockIds l) : UniqueLockIds (removeHwSlot lid l) := by
  rw [UniqueLockIds_n_hh] at h ⊢; exact h.sublist (removeHwSlot_lockId_s_hh lid l)
theorem countLocked_findHwSlot_fle  (k0 : Nat) (l0 : List HwSpinSlot) (e0 : HwSpinSlot) (h : findHwSlot k0 l0 = some e0) : (if e0.locked then 1 else 0) ≤ countLocked l0 := by
  induction l0 with
  | nil => simp [findHwSlot] at h
  | cons a0 t0 ih =>
    simp only [findHwSlot] at h; split at h
    · cases h; simp only [countLocked]; omega
    · have := ih h; simp only [countLocked]; omega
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
theorem UniqueLockIds_HwSpinSlot_lockId_uq_hh (l : List HwSpinSlot) (hn : UniqueLockIds l) (x y : HwSpinSlot) (hx : x ∈ l) (hy : y ∈ l) (e : x.lockId = y.lockId) : x = y := by
  rw [UniqueLockIds_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem setSlotLocked_yw (lid0 : Nat) (lk0 : Bool) (l : List HwSpinSlot) (x : HwSpinSlot) (h : x ∈ setSlotLocked lid0 lk0 l) : x ∈ l ∨ ∃ y ∈ l, y.lockId = lid0 ∧ x = (fun w1 : HwSpinSlot => { w1 with locked := lk0 }) y := by
  induction l with
  | nil => simp [setSlotLocked] at h
  | cons a0 t ih => simp only [setSlotLocked] at h; grind
theorem setSlotLocked_yz_hh (lid0 : Nat) (lk0 : Bool) (l : List HwSpinSlot) (h : ∀ y ∈ l, y.lockId ≠ lid0) : setSlotLocked lid0 lk0 l = l := by
  induction l with
  | nil => simp [setSlotLocked]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [setSlotLocked, *]
theorem setSlotLocked_lockId_yk_hh (lid0 : Nat) (lk0 : Bool) (l : List HwSpinSlot) (hf : ∀ y, ((fun w1 : HwSpinSlot => { w1 with locked := lk0 }) y).lockId = y.lockId) (hn : (l.map (·.lockId)).Nodup) (x : HwSpinSlot) (h : x ∈ setSlotLocked lid0 lk0 l) : (x ∈ l ∧ x.lockId ≠ lid0) ∨ ∃ y ∈ l, y.lockId = lid0 ∧ x = (fun w1 : HwSpinSlot => { w1 with locked := lk0 }) y := by
  induction l with
  | nil => simp [setSlotLocked] at h
  | cons a0 t ih => have hz := setSlotLocked_yz_hh lid0 lk0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [setSlotLocked] at h; grind
theorem countLocked_setSlotLocked_ym_hh  (lid0 : Nat) (lk0 : Bool) (l : List HwSpinSlot) (e : HwSpinSlot) (hn : (l.map (·.lockId)).Nodup) (hm : e ∈ l) (hk : e.lockId = lid0) : countLocked  (setSlotLocked lid0 lk0 l) + countLocked  [e] = countLocked  l + countLocked  [(fun w1 : HwSpinSlot => { w1 with locked := lk0 }) e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := setSlotLocked_yz_hh lid0 lk0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [setSlotLocked, countLocked, w, hk]; try omega
    · have := i g; have c : ¬ (a0.lockId = lid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [setSlotLocked, countLocked, c] at *; omega
theorem countLocked_setSlotLocked_UniqueLockIds_yp_hh  (lid0 : Nat) (lk0 : Bool) (l : List HwSpinSlot) (e : HwSpinSlot) (hn : UniqueLockIds l) (hm : e ∈ l) (hk : e.lockId = lid0) : countLocked  (setSlotLocked lid0 lk0 l) + countLocked  [e] = countLocked  l + countLocked  [(fun w1 : HwSpinSlot => { w1 with locked := lk0 }) e] := by
  rw [UniqueLockIds_n_hh] at hn; exact countLocked_setSlotLocked_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countLocked_setSlotLocked_UniqueLockIds_yp_hh => countLocked  (setSlotLocked lid0 lk0 l), e ∈ l
theorem setSlotLocked_findHwSlot_fs (lid0 : Nat) (lk0 : Bool) (l : List HwSpinSlot) (hf : ∀ y, ((fun w1 : HwSpinSlot => { w1 with locked := lk0 }) y).lockId = y.lockId) : findHwSlot lid0 (setSlotLocked lid0 lk0 l) = (findHwSlot lid0 l).map (fun w1 : HwSpinSlot => { w1 with locked := lk0 }) := by
  induction l with
  | nil => simp [setSlotLocked, findHwSlot]
  | cons a0 t ih => by_cases c : a0.lockId = lid0 <;> simp [setSlotLocked, findHwSlot, c, hf, ih]
theorem setSlotLocked_findHwSlot_fo (lid0 : Nat) (lk0 : Bool) (l : List HwSpinSlot) (j : Nat) (hf : ∀ y, ((fun w1 : HwSpinSlot => { w1 with locked := lk0 }) y).lockId = y.lockId) (hj : j ≠ lid0) : findHwSlot j (setSlotLocked lid0 lk0 l) = findHwSlot j l := by
  induction l with
  | nil => simp [setSlotLocked, findHwSlot]
  | cons a0 t ih => by_cases c : a0.lockId = lid0 <;> by_cases c2 : a0.lockId = j <;> first | (simp [setSlotLocked, findHwSlot, c, c2, hf, ih]; done) | (simp [setSlotLocked, findHwSlot, c, c2, hf, ih] <;> simp_all; done) | grind [setSlotLocked, findHwSlot]
theorem setSlotLocked_UniqueLockIds_yi_hh (lid0 : Nat) (lk0 : Bool) (l : List HwSpinSlot) (y : HwSpinSlot) (hn : UniqueLockIds l) (h : y ∈ l) : (y ∈ setSlotLocked lid0 lk0 l ∧ y.lockId ≠ lid0) ∨ ((fun w1 : HwSpinSlot => { w1 with locked := lk0 }) y ∈ setSlotLocked lid0 lk0 l ∧ y.lockId = lid0) := by
  rw [UniqueLockIds_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := setSlotLocked_yz_hh lid0 lk0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.lockId = lid0
      · exact Or.inr ⟨by simp [setSlotLocked, c], c⟩
      · exact Or.inl ⟨by simp [setSlotLocked, c], c⟩
    · by_cases c : a0.lockId = lid0
      · have e : y.lockId ≠ lid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [setSlotLocked, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [setSlotLocked, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [setSlotLocked, c, q.1], q.2⟩
grind_pattern setSlotLocked_UniqueLockIds_yi_hh => setSlotLocked lid0 lk0 l, y ∈ l
theorem setSlotLocked_UniqueLockIds_ye_hh (lid0 : Nat) (lk0 : Bool) (l : List HwSpinSlot) (e x : HwSpinSlot) (hf : ∀ y, ((fun w1 : HwSpinSlot => { w1 with locked := lk0 }) y).lockId = y.lockId) (hn : UniqueLockIds l) (hm : e ∈ l) (hk : e.lockId = lid0) (h : x ∈ setSlotLocked lid0 lk0 l) : (x ∈ l ∧ x.lockId ≠ lid0) ∨ x = (fun w1 : HwSpinSlot => { w1 with locked := lk0 }) e := by
  have q := hn; rw [UniqueLockIds_n_hh] at q
  rcases setSlotLocked_lockId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, UniqueLockIds_HwSpinSlot_lockId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern setSlotLocked_UniqueLockIds_ye_hh => x ∈ setSlotLocked lid0 lk0 l, e ∈ l
theorem setSlotLocked_UniqueLockIds_yk (lid0 : Nat) (lk0 : Bool) (l : List HwSpinSlot) (hf : ∀ y, ((fun w1 : HwSpinSlot => { w1 with locked := lk0 }) y).lockId = y.lockId) (hn : UniqueLockIds l) (x : HwSpinSlot) (h : x ∈ setSlotLocked lid0 lk0 l) : (x ∈ l ∧ x.lockId ≠ lid0) ∨ ∃ y ∈ l, y.lockId = lid0 ∧ x = (fun w1 : HwSpinSlot => { w1 with locked := lk0 }) y := by
  rw [UniqueLockIds_n_hh] at hn; exact setSlotLocked_lockId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findHwSlot_pk_hh (lid0 : Nat) (l : List HwSpinSlot) (e : HwSpinSlot) (h : findHwSlot lid0 l = some e) : e ∈ l ∧ (e.lockId == lid0) := by
  induction l generalizing e with
  | nil => simp [findHwSlot] at h
  | cons a0 t ih => first | grind [findHwSlot] | (simp only [findHwSlot] at h; (repeat' split at h) <;> grind)
grind_pattern findHwSlot_pk_hh => findHwSlot lid0 l, some e
theorem findHwSlot_pk (lid0 : Nat) (l : List HwSpinSlot) (e : HwSpinSlot) (h : findHwSlot lid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findHwSlot] at h
  | cons a0 t ih => first | grind [findHwSlot] | (simp only [findHwSlot] at h; (repeat' split at h) <;> grind)
theorem countLocked_ml_hh  (l : List HwSpinSlot) (e : HwSpinSlot) (h : e ∈ l) : countLocked  [e] ≤ countLocked  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countLocked]; omega
                    · have := ih g; simp only [countLocked] at *; omega
grind_pattern countLocked_ml_hh => countLocked  l, e ∈ l
theorem removeHwSlot_rz_hh (lid0 : Nat) (l : List HwSpinSlot) (h : ∀ y ∈ l, y.lockId ≠ lid0) : removeHwSlot lid0 l = l := by
  induction l with
  | nil => simp [removeHwSlot]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeHwSlot, *]
theorem removeHwSlot_rk_hh (lid0 : Nat) (l : List HwSpinSlot) (hn : (l.map (·.lockId)).Nodup) (x : HwSpinSlot) : x ∈ removeHwSlot lid0 l ↔ x ∈ l ∧ x.lockId ≠ lid0 := by
  induction l with
  | nil => simp [removeHwSlot]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeHwSlot_rz_hh lid0 t; have hm : ∀ y ∈ t, y.lockId ≠ a0.lockId := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.lockId = lid0
    · have w := hz (by rw [← c]; exact hm); simp [removeHwSlot, c, w]; grind
    · simp [removeHwSlot, c, i]; grind
theorem countLocked_removeHwSlot_rm_hh  (lid0 : Nat) (l : List HwSpinSlot) (e : HwSpinSlot) (hn : (l.map (·.lockId)).Nodup) (hm : e ∈ l) (hk : e.lockId = lid0) : countLocked  (removeHwSlot lid0 l) + countLocked  [e] = countLocked  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeHwSlot_rz_hh lid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeHwSlot, countLocked, w, hk]; try omega
    · have := i g; have c : ¬ (a0.lockId = lid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeHwSlot, countLocked, c] at *; omega
theorem List_length_removeHwSlot_rm_hh  (lid0 : Nat) (l : List HwSpinSlot) (e : HwSpinSlot) (hn : (l.map (·.lockId)).Nodup) (hm : e ∈ l) (hk : e.lockId = lid0) : List.length  (removeHwSlot lid0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeHwSlot_rz_hh lid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeHwSlot, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.lockId = lid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeHwSlot, List.length_cons, c] at *; omega
theorem removeHwSlot_UniqueLockIds_ri (lid0 : Nat) (l : List HwSpinSlot) (hn : UniqueLockIds l) (x : HwSpinSlot) (h : x ∈ removeHwSlot lid0 l) : x ∈ l ∧ x.lockId ≠ lid0 := by
  rw [UniqueLockIds_n_hh] at hn; exact (removeHwSlot_rk_hh _ l hn x).1 h
theorem countLocked_removeHwSlot_UniqueLockIds_rp_hh  (lid0 : Nat) (l : List HwSpinSlot) (e : HwSpinSlot) (hn : UniqueLockIds l) (hm : e ∈ l) (hk : e.lockId = lid0) : countLocked  (removeHwSlot lid0 l) + countLocked  [e] = countLocked  l := by
  rw [UniqueLockIds_n_hh] at hn; exact countLocked_removeHwSlot_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countLocked_removeHwSlot_UniqueLockIds_rp_hh => countLocked  (removeHwSlot lid0 l), e ∈ l
theorem List_length_removeHwSlot_UniqueLockIds_rp_hh  (lid0 : Nat) (l : List HwSpinSlot) (e : HwSpinSlot) (hn : UniqueLockIds l) (hm : e ∈ l) (hk : e.lockId = lid0) : List.length  (removeHwSlot lid0 l) + List.length  [e] = List.length  l := by
  rw [UniqueLockIds_n_hh] at hn; exact List_length_removeHwSlot_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeHwSlot_UniqueLockIds_rp_hh => List.length  (removeHwSlot lid0 l), e ∈ l
theorem countLocked_removeHwSlot_lx_hh  (lid0 : Nat) (l : List HwSpinSlot) : countLocked  (removeHwSlot lid0 l) ≤ countLocked  l := by
  induction l with
  | nil => simp [removeHwSlot, countLocked]
  | cons a0 t ih => simp only [removeHwSlot, countLocked]; (repeat' split) <;> simp_all [countLocked] <;> omega
grind_pattern countLocked_removeHwSlot_lx_hh => countLocked  (removeHwSlot lid0 l)
--auto
theorem cl (l : List HwSpinSlot) : countLocked l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a t ih => simp only [countLocked, List.length_cons]; split <;> omega
theorem sa (n k : Nat) (b : Bool) (l : List HwSpinSlot) (h : AllSlotsValid n l) : AllSlotsValid n (setSlotLocked k b l) := by
  induction l with
  | nil => exact h
  | cons a t ih => simp only [setSlotLocked]; split
                   · exact h
                   · exact ⟨h.1, h.2.1, ih h.2.2⟩
theorem ss (k : Nat) (b : Bool) (l : List HwSpinSlot) (v : HwSpinSlot) (h : findHwSlot k l = some v) : countLocked (setSlotLocked k b l) + (if v.locked = true then 1 else 0) = countLocked l + (if b = true then 1 else 0) := by
  induction l with
  | nil => simp [findHwSlot] at h
  | cons a t ih => simp only [findHwSlot] at h; simp only [setSlotLocked]; split at h
                   · rename_i c; cases h; rw [if_pos c]; simp only [countLocked]; omega
                   · rename_i c; rw [if_neg c]; have := ih h; simp only [countLocked]; omega
theorem rn (k : Nat) (l : List HwSpinSlot) (h : ∀ x ∈ l, x.lockId ≠ k) : removeHwSlot k l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.forall_mem_cons] at h; simp only [removeHwSlot]; rw [if_neg (by simpa using h.1), ih h.2]
theorem rl (k : Nat) (l : List HwSpinSlot) (v : HwSpinSlot) (h : findHwSlot k l = some v) (u : UniqueLockIds l) : (removeHwSlot k l).length + 1 = l.length ∧ countLocked (removeHwSlot k l) + (if v.locked = true then 1 else 0) = countLocked l := by
  induction l with
  | nil => simp [findHwSlot] at h
  | cons a t ih => simp only [findHwSlot] at h; simp only [removeHwSlot]; split at h
                   · rename_i c; cases h; rw [if_pos c, rn k t (by simp at c; rw [← c]; exact fun x hx e => u.1 x hx e.symm)]; exact ⟨rfl, Nat.add_comm _ _⟩
                   · rename_i c; rw [if_neg c]; have := ih h u.2; simp only [countLocked, List.length_cons]; omega
--nohint cl
--nohint sa
--nohint ss
--nohint rn
--nohint rl

set_option maxHeartbeats 0 in
theorem step_ok (s : HwSpinBankState) (op : HwSpinOp) (h : ValidHwSpin s) : ValidHwSpin (stepHwSpin s op) := by
  simp only [ValidHwSpin] at h
  cases op <;> (try simp only [stepHwSpin]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidHwSpin]); (repeat' apply And.intro)))
  · omega
  · grind [findHwSlot, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, findHwSlot_gs, findHwSlot_gn, findHwSlot_pk]
  · grind [findHwSlot, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, findHwSlot_gs, findHwSlot_gn, findHwSlot_pk]
  · grind [findHwSlot, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, findHwSlot_gs, findHwSlot_gn, findHwSlot_pk]
  · grind [findHwSlot, AllSlotsValid, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, AllSlotsValid_cat, AllSlotsValid_mono, AllSlotsValid_lt_lockId, findHwSlot_gs, findHwSlot_gn, AllSlotsValid_gp, findHwSlot_pk]
  · (simp_all [Option.isSome] <;> grind [findHwSlot, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, countLocked_findHwSlot_le, findHwSlot_gs, findHwSlot_gn, countLocked_findHwSlot_fle, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, findHwSlot_pk])
  · grind [findHwSlot, UniqueLockIds, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, findHwSlot_gs, findHwSlot_gn, UniqueLockIds_ap_id, findHwSlot_pk]
  · grind [findHwSlot, countLocked, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, countLocked_findHwSlot_le, countLocked_append, findHwSlot_gs, findHwSlot_gn, countLocked_app_add, countLocked_findHwSlot_fle, findHwSlot_pk]
  · grind [findHwSlot, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, findHwSlot_gs, findHwSlot_gn, findHwSlot_pk]
  · grind [findHwSlot, countLocked, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, countLocked_findHwSlot_le, countLocked_append, findHwSlot_gs, findHwSlot_gn, countLocked_app_add, countLocked_findHwSlot_fle, findHwSlot_pk]
  · omega
  · have e := (by assumption : findHwSlot _ _ = some _); have q := (rl _ _ _ e h.2.2.2.1).1; have := h.2.1; omega
  · grind [findHwSlot, removeHwSlot, AllSlotsValid, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, removeHwSlot_mem, AllSlotsValid_cat, AllSlotsValid_removeHwSlot_p, AllSlotsValid_mono, AllSlotsValid_lt_lockId, findHwSlot_gs, findHwSlot_gn, removeHwSlot_gm, removeHwSlot_gi, AllSlotsValid_gp, findHwSlot_pk]
  · grind [findHwSlot, removeHwSlot, UniqueLockIds, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, removeHwSlot_mem, findHwSlot_gs, findHwSlot_gn, removeHwSlot_gm, removeHwSlot_gi, UniqueLockIds_ap_id, UniqueLockIds_removeHwSlot_id, findHwSlot_pk, removeHwSlot_UniqueLockIds_ri]
  · exact cl _
  · have e := (by assumption : findHwSlot _ _ = some _); have q := (rl _ _ _ e h.2.2.2.1).1; have := h.2.2.2.2.2.1; omega
  · have e := (by assumption : findHwSlot _ _ = some _); have w := (by assumption : (_ && _) = true); simp at w; have q := (rl _ _ _ e h.2.2.2.1).2; rw [if_neg (by simp [w.2])] at q; have := h.2.2.2.2.2.2; omega
  · omega
  · grind [findHwSlot, setSlotLocked, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, setSlotLocked_len_le, setSlotLocked_len_eq, findHwSlot_gs, findHwSlot_gn, setSlotLocked_yw, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, findHwSlot_pk]
  · exact sa _ _ _ _ h.2.2.1
  · grind [findHwSlot, setSlotLocked, UniqueLockIds, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, setSlotLocked_len_le, setSlotLocked_len_eq, findHwSlot_gs, findHwSlot_gn, UniqueLockIds_ap_id, UniqueLockIds_setSlotLocked_id, setSlotLocked_yw, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, setSlotLocked_UniqueLockIds_yk, findHwSlot_pk]
  · exact cl _
  · grind [findHwSlot, setSlotLocked, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, setSlotLocked_len_le, setSlotLocked_len_eq, findHwSlot_gs, findHwSlot_gn, setSlotLocked_yw, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, findHwSlot_pk]
  · have e := (by assumption : findHwSlot _ _ = some _); have w := (by assumption : (_ && _) = true); simp at w; have q := (ss _ true _ _ e); rw [if_neg (by simp [w.2]), if_pos rfl] at q; have := h.2.2.2.2.2.2; omega
  · omega
  · grind [findHwSlot, setSlotLocked, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, setSlotLocked_len_le, setSlotLocked_len_eq, findHwSlot_gs, findHwSlot_gn, setSlotLocked_yw, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, findHwSlot_pk]
  · exact sa _ _ _ _ h.2.2.1
  · grind [findHwSlot, setSlotLocked, UniqueLockIds, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, setSlotLocked_len_le, setSlotLocked_len_eq, findHwSlot_gs, findHwSlot_gn, UniqueLockIds_ap_id, UniqueLockIds_setSlotLocked_id, setSlotLocked_yw, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, setSlotLocked_UniqueLockIds_yk, findHwSlot_pk]
  · exact cl _
  · grind [findHwSlot, setSlotLocked, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, setSlotLocked_len_le, setSlotLocked_len_eq, findHwSlot_gs, findHwSlot_gn, setSlotLocked_yw, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, findHwSlot_pk]
  · have e := (by assumption : findHwSlot _ _ = some _); have w := (by assumption : (_ && _) = true); simp at w; have q := (ss _ false _ _ e); rw [if_pos w.2, if_neg (by simp)] at q; have := h.2.2.2.2.2.2; omega
theorem run_ok (ops : List HwSpinOp) : ∀ s, ValidHwSpin s → ValidHwSpin (runHwSpin s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (n : Nat) : ValidHwSpin (initHwSpin n) := by
  first | (simp [ValidHwSpin, initHwSpin, findHwSlot, setSlotLocked, removeHwSlot, countLocked, AllSlotsValid, UniqueLockIds, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, countLocked_findHwSlot_le, removeHwSlot_mem, countLocked_append, setSlotLocked_len_le, setSlotLocked_len_eq, AllSlotsValid_cat, AllSlotsValid_removeHwSlot_p, AllSlotsValid_mono, AllSlotsValid_lt_lockId, findHwSlot_gs, findHwSlot_gn, removeHwSlot_gm, removeHwSlot_gi, AllSlotsValid_gp, countLocked_app_add, UniqueLockIds_ap_id, UniqueLockIds_setSlotLocked_id, UniqueLockIds_removeHwSlot_id, countLocked_findHwSlot_fle, setSlotLocked_yw, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, setSlotLocked_UniqueLockIds_yk, findHwSlot_pk, removeHwSlot_UniqueLockIds_ri]; done) | grind [ValidHwSpin, initHwSpin, findHwSlot, setSlotLocked, removeHwSlot, countLocked, AllSlotsValid, UniqueLockIds, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, countLocked_findHwSlot_le, removeHwSlot_mem, countLocked_append, setSlotLocked_len_le, setSlotLocked_len_eq, AllSlotsValid_cat, AllSlotsValid_removeHwSlot_p, AllSlotsValid_mono, AllSlotsValid_lt_lockId, findHwSlot_gs, findHwSlot_gn, removeHwSlot_gm, removeHwSlot_gi, AllSlotsValid_gp, countLocked_app_add, UniqueLockIds_ap_id, UniqueLockIds_setSlotLocked_id, UniqueLockIds_removeHwSlot_id, countLocked_findHwSlot_fle, setSlotLocked_yw, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, setSlotLocked_UniqueLockIds_yk, findHwSlot_pk, removeHwSlot_UniqueLockIds_ri] | (simp [ValidHwSpin, initHwSpin, findHwSlot, setSlotLocked, removeHwSlot, countLocked, AllSlotsValid, UniqueLockIds, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, countLocked_findHwSlot_le, removeHwSlot_mem, countLocked_append, setSlotLocked_len_le, setSlotLocked_len_eq, AllSlotsValid_cat, AllSlotsValid_removeHwSlot_p, AllSlotsValid_mono, AllSlotsValid_lt_lockId, findHwSlot_gs, findHwSlot_gn, removeHwSlot_gm, removeHwSlot_gi, AllSlotsValid_gp, countLocked_app_add, UniqueLockIds_ap_id, UniqueLockIds_setSlotLocked_id, UniqueLockIds_removeHwSlot_id, countLocked_findHwSlot_fle, setSlotLocked_yw, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, setSlotLocked_UniqueLockIds_yk, findHwSlot_pk, removeHwSlot_UniqueLockIds_ri]; omega)
theorem reach_ok (n : Nat) (ops : List HwSpinOp) : ValidHwSpin (runHwSpin (initHwSpin n) ops) := run_ok ops _ (init_ok n)
grind_pattern reach_ok => runHwSpin (initHwSpin n) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidHwSpin, initHwSpin, findHwSlot, setSlotLocked, removeHwSlot, countLocked, AllSlotsValid, UniqueLockIds, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, countLocked_findHwSlot_le, removeHwSlot_mem, countLocked_append, setSlotLocked_len_le, setSlotLocked_len_eq, AllSlotsValid_cat, AllSlotsValid_removeHwSlot_p, AllSlotsValid_mono, AllSlotsValid_lt_lockId, findHwSlot_gs, findHwSlot_gn, removeHwSlot_gm, removeHwSlot_gi, AllSlotsValid_gp, countLocked_app_add, UniqueLockIds_ap_id, UniqueLockIds_setSlotLocked_id, UniqueLockIds_removeHwSlot_id, countLocked_findHwSlot_fle, setSlotLocked_yw, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, setSlotLocked_UniqueLockIds_yk, findHwSlot_pk, removeHwSlot_UniqueLockIds_ri]; done) | grind [ValidHwSpin, initHwSpin, findHwSlot, setSlotLocked, removeHwSlot, countLocked, AllSlotsValid, UniqueLockIds, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, countLocked_findHwSlot_le, removeHwSlot_mem, countLocked_append, setSlotLocked_len_le, setSlotLocked_len_eq, AllSlotsValid_cat, AllSlotsValid_removeHwSlot_p, AllSlotsValid_mono, AllSlotsValid_lt_lockId, findHwSlot_gs, findHwSlot_gn, removeHwSlot_gm, removeHwSlot_gi, AllSlotsValid_gp, countLocked_app_add, UniqueLockIds_ap_id, UniqueLockIds_setSlotLocked_id, UniqueLockIds_removeHwSlot_id, countLocked_findHwSlot_fle, setSlotLocked_yw, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, setSlotLocked_UniqueLockIds_yk, findHwSlot_pk, removeHwSlot_UniqueLockIds_ri] | (simp [ValidHwSpin, initHwSpin, findHwSlot, setSlotLocked, removeHwSlot, countLocked, AllSlotsValid, UniqueLockIds, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, countLocked_findHwSlot_le, removeHwSlot_mem, countLocked_append, setSlotLocked_len_le, setSlotLocked_len_eq, AllSlotsValid_cat, AllSlotsValid_removeHwSlot_p, AllSlotsValid_mono, AllSlotsValid_lt_lockId, findHwSlot_gs, findHwSlot_gn, removeHwSlot_gm, removeHwSlot_gi, AllSlotsValid_gp, countLocked_app_add, UniqueLockIds_ap_id, UniqueLockIds_setSlotLocked_id, UniqueLockIds_removeHwSlot_id, countLocked_findHwSlot_fle, setSlotLocked_yw, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, setSlotLocked_UniqueLockIds_yk, findHwSlot_pk, removeHwSlot_UniqueLockIds_ri]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHwSpin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findHwSlot, setSlotLocked, removeHwSlot, countLocked, AllSlotsValid, UniqueLockIds, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, countLocked_findHwSlot_le, removeHwSlot_mem, countLocked_append, setSlotLocked_len_le, setSlotLocked_len_eq, AllSlotsValid_cat, AllSlotsValid_removeHwSlot_p, AllSlotsValid_mono, AllSlotsValid_lt_lockId, findHwSlot_gs, findHwSlot_gn, removeHwSlot_gm, removeHwSlot_gi, AllSlotsValid_gp, countLocked_app_add, UniqueLockIds_ap_id, UniqueLockIds_setSlotLocked_id, UniqueLockIds_removeHwSlot_id, countLocked_findHwSlot_fle, setSlotLocked_yw, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, setSlotLocked_UniqueLockIds_yk, findHwSlot_pk, removeHwSlot_UniqueLockIds_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHwSpin]) <;> (repeat' split) <;> first | rfl | grind [findHwSlot, setSlotLocked, removeHwSlot, countLocked, AllSlotsValid, UniqueLockIds, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, countLocked_findHwSlot_le, removeHwSlot_mem, countLocked_append, setSlotLocked_len_le, setSlotLocked_len_eq, AllSlotsValid_cat, AllSlotsValid_removeHwSlot_p, AllSlotsValid_mono, AllSlotsValid_lt_lockId, findHwSlot_gs, findHwSlot_gn, removeHwSlot_gm, removeHwSlot_gi, AllSlotsValid_gp, countLocked_app_add, UniqueLockIds_ap_id, UniqueLockIds_setSlotLocked_id, UniqueLockIds_removeHwSlot_id, countLocked_findHwSlot_fle, setSlotLocked_yw, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, setSlotLocked_UniqueLockIds_yk, findHwSlot_pk, removeHwSlot_UniqueLockIds_ri]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHwSpin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findHwSlot, setSlotLocked, removeHwSlot, countLocked, AllSlotsValid, UniqueLockIds, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, countLocked_findHwSlot_le, removeHwSlot_mem, countLocked_append, setSlotLocked_len_le, setSlotLocked_len_eq, AllSlotsValid_cat, AllSlotsValid_removeHwSlot_p, AllSlotsValid_mono, AllSlotsValid_lt_lockId, findHwSlot_gs, findHwSlot_gn, removeHwSlot_gm, removeHwSlot_gi, AllSlotsValid_gp, countLocked_app_add, UniqueLockIds_ap_id, UniqueLockIds_setSlotLocked_id, UniqueLockIds_removeHwSlot_id, countLocked_findHwSlot_fle, setSlotLocked_yw, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, setSlotLocked_UniqueLockIds_yk, findHwSlot_pk, removeHwSlot_UniqueLockIds_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHwSpin]) <;> (repeat' split) <;> first | rfl | grind [findHwSlot, setSlotLocked, removeHwSlot, countLocked, AllSlotsValid, UniqueLockIds, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, countLocked_findHwSlot_le, removeHwSlot_mem, countLocked_append, setSlotLocked_len_le, setSlotLocked_len_eq, AllSlotsValid_cat, AllSlotsValid_removeHwSlot_p, AllSlotsValid_mono, AllSlotsValid_lt_lockId, findHwSlot_gs, findHwSlot_gn, removeHwSlot_gm, removeHwSlot_gi, AllSlotsValid_gp, countLocked_app_add, UniqueLockIds_ap_id, UniqueLockIds_setSlotLocked_id, UniqueLockIds_removeHwSlot_id, countLocked_findHwSlot_fle, setSlotLocked_yw, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, setSlotLocked_UniqueLockIds_yk, findHwSlot_pk, removeHwSlot_UniqueLockIds_ri]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHwSpin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findHwSlot, setSlotLocked, removeHwSlot, countLocked, AllSlotsValid, UniqueLockIds, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, countLocked_findHwSlot_le, removeHwSlot_mem, countLocked_append, setSlotLocked_len_le, setSlotLocked_len_eq, AllSlotsValid_cat, AllSlotsValid_removeHwSlot_p, AllSlotsValid_mono, AllSlotsValid_lt_lockId, findHwSlot_gs, findHwSlot_gn, removeHwSlot_gm, removeHwSlot_gi, AllSlotsValid_gp, countLocked_app_add, UniqueLockIds_ap_id, UniqueLockIds_setSlotLocked_id, UniqueLockIds_removeHwSlot_id, countLocked_findHwSlot_fle, setSlotLocked_yw, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, setSlotLocked_UniqueLockIds_yk, findHwSlot_pk, removeHwSlot_UniqueLockIds_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHwSpin]) <;> (repeat' split) <;> first | rfl | grind [findHwSlot, setSlotLocked, removeHwSlot, countLocked, AllSlotsValid, UniqueLockIds, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, countLocked_findHwSlot_le, removeHwSlot_mem, countLocked_append, setSlotLocked_len_le, setSlotLocked_len_eq, AllSlotsValid_cat, AllSlotsValid_removeHwSlot_p, AllSlotsValid_mono, AllSlotsValid_lt_lockId, findHwSlot_gs, findHwSlot_gn, removeHwSlot_gm, removeHwSlot_gi, AllSlotsValid_gp, countLocked_app_add, UniqueLockIds_ap_id, UniqueLockIds_setSlotLocked_id, UniqueLockIds_removeHwSlot_id, countLocked_findHwSlot_fle, setSlotLocked_yw, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, setSlotLocked_UniqueLockIds_yk, findHwSlot_pk, removeHwSlot_UniqueLockIds_ri]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHwSpin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findHwSlot, setSlotLocked, removeHwSlot, countLocked, AllSlotsValid, UniqueLockIds, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, countLocked_findHwSlot_le, removeHwSlot_mem, countLocked_append, setSlotLocked_len_le, setSlotLocked_len_eq, AllSlotsValid_cat, AllSlotsValid_removeHwSlot_p, AllSlotsValid_mono, AllSlotsValid_lt_lockId, findHwSlot_gs, findHwSlot_gn, removeHwSlot_gm, removeHwSlot_gi, AllSlotsValid_gp, countLocked_app_add, UniqueLockIds_ap_id, UniqueLockIds_setSlotLocked_id, UniqueLockIds_removeHwSlot_id, countLocked_findHwSlot_fle, setSlotLocked_yw, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, setSlotLocked_UniqueLockIds_yk, findHwSlot_pk, removeHwSlot_UniqueLockIds_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHwSpin]) <;> (repeat' split) <;> first | rfl | grind [findHwSlot, setSlotLocked, removeHwSlot, countLocked, AllSlotsValid, UniqueLockIds, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, countLocked_findHwSlot_le, removeHwSlot_mem, countLocked_append, setSlotLocked_len_le, setSlotLocked_len_eq, AllSlotsValid_cat, AllSlotsValid_removeHwSlot_p, AllSlotsValid_mono, AllSlotsValid_lt_lockId, findHwSlot_gs, findHwSlot_gn, removeHwSlot_gm, removeHwSlot_gi, AllSlotsValid_gp, countLocked_app_add, UniqueLockIds_ap_id, UniqueLockIds_setSlotLocked_id, UniqueLockIds_removeHwSlot_id, countLocked_findHwSlot_fle, setSlotLocked_yw, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, setSlotLocked_UniqueLockIds_yk, findHwSlot_pk, removeHwSlot_UniqueLockIds_ri]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHwSpin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findHwSlot, setSlotLocked, removeHwSlot, countLocked, AllSlotsValid, UniqueLockIds, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, countLocked_findHwSlot_le, removeHwSlot_mem, countLocked_append, setSlotLocked_len_le, setSlotLocked_len_eq, AllSlotsValid_cat, AllSlotsValid_removeHwSlot_p, AllSlotsValid_mono, AllSlotsValid_lt_lockId, findHwSlot_gs, findHwSlot_gn, removeHwSlot_gm, removeHwSlot_gi, AllSlotsValid_gp, countLocked_app_add, UniqueLockIds_ap_id, UniqueLockIds_setSlotLocked_id, UniqueLockIds_removeHwSlot_id, countLocked_findHwSlot_fle, setSlotLocked_yw, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, setSlotLocked_UniqueLockIds_yk, findHwSlot_pk, removeHwSlot_UniqueLockIds_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHwSpin]) <;> (repeat' split) <;> first | rfl | grind [findHwSlot, setSlotLocked, removeHwSlot, countLocked, AllSlotsValid, UniqueLockIds, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, countLocked_findHwSlot_le, removeHwSlot_mem, countLocked_append, setSlotLocked_len_le, setSlotLocked_len_eq, AllSlotsValid_cat, AllSlotsValid_removeHwSlot_p, AllSlotsValid_mono, AllSlotsValid_lt_lockId, findHwSlot_gs, findHwSlot_gn, removeHwSlot_gm, removeHwSlot_gi, AllSlotsValid_gp, countLocked_app_add, UniqueLockIds_ap_id, UniqueLockIds_setSlotLocked_id, UniqueLockIds_removeHwSlot_id, countLocked_findHwSlot_fle, setSlotLocked_yw, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, setSlotLocked_UniqueLockIds_yk, findHwSlot_pk, removeHwSlot_UniqueLockIds_ri]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHwSpin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findHwSlot, setSlotLocked, removeHwSlot, countLocked, AllSlotsValid, UniqueLockIds, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, countLocked_findHwSlot_le, removeHwSlot_mem, countLocked_append, setSlotLocked_len_le, setSlotLocked_len_eq, AllSlotsValid_cat, AllSlotsValid_removeHwSlot_p, AllSlotsValid_mono, AllSlotsValid_lt_lockId, findHwSlot_gs, findHwSlot_gn, removeHwSlot_gm, removeHwSlot_gi, AllSlotsValid_gp, countLocked_app_add, UniqueLockIds_ap_id, UniqueLockIds_setSlotLocked_id, UniqueLockIds_removeHwSlot_id, countLocked_findHwSlot_fle, setSlotLocked_yw, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, setSlotLocked_UniqueLockIds_yk, findHwSlot_pk, removeHwSlot_UniqueLockIds_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHwSpin]) <;> (repeat' split) <;> first | rfl | grind [findHwSlot, setSlotLocked, removeHwSlot, countLocked, AllSlotsValid, UniqueLockIds, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, countLocked_findHwSlot_le, removeHwSlot_mem, countLocked_append, setSlotLocked_len_le, setSlotLocked_len_eq, AllSlotsValid_cat, AllSlotsValid_removeHwSlot_p, AllSlotsValid_mono, AllSlotsValid_lt_lockId, findHwSlot_gs, findHwSlot_gn, removeHwSlot_gm, removeHwSlot_gi, AllSlotsValid_gp, countLocked_app_add, UniqueLockIds_ap_id, UniqueLockIds_setSlotLocked_id, UniqueLockIds_removeHwSlot_id, countLocked_findHwSlot_fle, setSlotLocked_yw, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, setSlotLocked_UniqueLockIds_yk, findHwSlot_pk, removeHwSlot_UniqueLockIds_ri]))
  · grind [ValidHwSpin, stepHwSpin, findHwSlot, setSlotLocked, removeHwSlot, countLocked, AllSlotsValid, UniqueLockIds, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, countLocked_findHwSlot_le, removeHwSlot_mem, countLocked_append, setSlotLocked_len_le, setSlotLocked_len_eq, AllSlotsValid_cat, AllSlotsValid_removeHwSlot_p, AllSlotsValid_mono, AllSlotsValid_lt_lockId, findHwSlot_gs, findHwSlot_gn, removeHwSlot_gm, removeHwSlot_gi, AllSlotsValid_gp, countLocked_app_add, UniqueLockIds_ap_id, UniqueLockIds_setSlotLocked_id, UniqueLockIds_removeHwSlot_id, countLocked_findHwSlot_fle, setSlotLocked_yw, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, setSlotLocked_UniqueLockIds_yk, findHwSlot_pk, removeHwSlot_UniqueLockIds_ri]
  · grind [ValidHwSpin, stepHwSpin, findHwSlot, setSlotLocked, removeHwSlot, countLocked, AllSlotsValid, UniqueLockIds, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, countLocked_findHwSlot_le, removeHwSlot_mem, countLocked_append, setSlotLocked_len_le, setSlotLocked_len_eq, AllSlotsValid_cat, AllSlotsValid_removeHwSlot_p, AllSlotsValid_mono, AllSlotsValid_lt_lockId, findHwSlot_gs, findHwSlot_gn, removeHwSlot_gm, removeHwSlot_gi, AllSlotsValid_gp, countLocked_app_add, UniqueLockIds_ap_id, UniqueLockIds_setSlotLocked_id, UniqueLockIds_removeHwSlot_id, countLocked_findHwSlot_fle, setSlotLocked_yw, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, setSlotLocked_UniqueLockIds_yk, findHwSlot_pk, removeHwSlot_UniqueLockIds_ri]
  · (simp_all [findHwSlot, setSlotLocked, removeHwSlot, countLocked, AllSlotsValid, UniqueLockIds, initHwSpin, stepHwSpin, runHwSpin, ValidHwSpin, hwSpinWitnessTrace, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, countLocked_findHwSlot_le, removeHwSlot_mem, countLocked_append, setSlotLocked_len_le, setSlotLocked_len_eq, AllSlotsValid_cat, AllSlotsValid_removeHwSlot_p, AllSlotsValid_mono, AllSlotsValid_lt_lockId, findHwSlot_gs, findHwSlot_gn, removeHwSlot_gm, removeHwSlot_gi, AllSlotsValid_gp, countLocked_app_add, UniqueLockIds_ap_id, UniqueLockIds_setSlotLocked_id, UniqueLockIds_removeHwSlot_id, countLocked_findHwSlot_fle, setSlotLocked_yw, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, setSlotLocked_UniqueLockIds_yk, findHwSlot_pk, removeHwSlot_UniqueLockIds_ri]; done)
  · (simp_all [findHwSlot, setSlotLocked, removeHwSlot, countLocked, AllSlotsValid, UniqueLockIds, initHwSpin, stepHwSpin, runHwSpin, ValidHwSpin, hwSpinWitnessTrace, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, countLocked_findHwSlot_le, removeHwSlot_mem, countLocked_append, setSlotLocked_len_le, setSlotLocked_len_eq, AllSlotsValid_cat, AllSlotsValid_removeHwSlot_p, AllSlotsValid_mono, AllSlotsValid_lt_lockId, findHwSlot_gs, findHwSlot_gn, removeHwSlot_gm, removeHwSlot_gi, AllSlotsValid_gp, countLocked_app_add, UniqueLockIds_ap_id, UniqueLockIds_setSlotLocked_id, UniqueLockIds_removeHwSlot_id, countLocked_findHwSlot_fle, setSlotLocked_yw, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, setSlotLocked_UniqueLockIds_yk, findHwSlot_pk, removeHwSlot_UniqueLockIds_ri]; done)
  · (simp_all [findHwSlot, setSlotLocked, removeHwSlot, countLocked, AllSlotsValid, UniqueLockIds, initHwSpin, stepHwSpin, runHwSpin, ValidHwSpin, hwSpinWitnessTrace, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, countLocked_findHwSlot_le, removeHwSlot_mem, countLocked_append, setSlotLocked_len_le, setSlotLocked_len_eq, AllSlotsValid_cat, AllSlotsValid_removeHwSlot_p, AllSlotsValid_mono, AllSlotsValid_lt_lockId, findHwSlot_gs, findHwSlot_gn, removeHwSlot_gm, removeHwSlot_gi, AllSlotsValid_gp, countLocked_app_add, UniqueLockIds_ap_id, UniqueLockIds_setSlotLocked_id, UniqueLockIds_removeHwSlot_id, countLocked_findHwSlot_fle, setSlotLocked_yw, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, setSlotLocked_UniqueLockIds_yk, findHwSlot_pk, removeHwSlot_UniqueLockIds_ri]; done)
  · (simp_all [findHwSlot, setSlotLocked, removeHwSlot, countLocked, AllSlotsValid, UniqueLockIds, initHwSpin, stepHwSpin, runHwSpin, ValidHwSpin, hwSpinWitnessTrace, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, countLocked_findHwSlot_le, removeHwSlot_mem, countLocked_append, setSlotLocked_len_le, setSlotLocked_len_eq, AllSlotsValid_cat, AllSlotsValid_removeHwSlot_p, AllSlotsValid_mono, AllSlotsValid_lt_lockId, findHwSlot_gs, findHwSlot_gn, removeHwSlot_gm, removeHwSlot_gi, AllSlotsValid_gp, countLocked_app_add, UniqueLockIds_ap_id, UniqueLockIds_setSlotLocked_id, UniqueLockIds_removeHwSlot_id, countLocked_findHwSlot_fle, setSlotLocked_yw, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, setSlotLocked_UniqueLockIds_yk, findHwSlot_pk, removeHwSlot_UniqueLockIds_ri]; done)
  · (simp_all [findHwSlot, setSlotLocked, removeHwSlot, countLocked, AllSlotsValid, UniqueLockIds, initHwSpin, stepHwSpin, runHwSpin, ValidHwSpin, hwSpinWitnessTrace, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, countLocked_findHwSlot_le, removeHwSlot_mem, countLocked_append, setSlotLocked_len_le, setSlotLocked_len_eq, AllSlotsValid_cat, AllSlotsValid_removeHwSlot_p, AllSlotsValid_mono, AllSlotsValid_lt_lockId, findHwSlot_gs, findHwSlot_gn, removeHwSlot_gm, removeHwSlot_gi, AllSlotsValid_gp, countLocked_app_add, UniqueLockIds_ap_id, UniqueLockIds_setSlotLocked_id, UniqueLockIds_removeHwSlot_id, countLocked_findHwSlot_fle, setSlotLocked_yw, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, setSlotLocked_UniqueLockIds_yk, findHwSlot_pk, removeHwSlot_UniqueLockIds_ri]; done)
  · (simp_all [findHwSlot, setSlotLocked, removeHwSlot, countLocked, AllSlotsValid, UniqueLockIds, initHwSpin, stepHwSpin, runHwSpin, ValidHwSpin, hwSpinWitnessTrace, findHwSlot_mem, findHwSlot_none, findHwSlot_isNone, countLocked_findHwSlot_le, removeHwSlot_mem, countLocked_append, setSlotLocked_len_le, setSlotLocked_len_eq, AllSlotsValid_cat, AllSlotsValid_removeHwSlot_p, AllSlotsValid_mono, AllSlotsValid_lt_lockId, findHwSlot_gs, findHwSlot_gn, removeHwSlot_gm, removeHwSlot_gi, AllSlotsValid_gp, countLocked_app_add, UniqueLockIds_ap_id, UniqueLockIds_setSlotLocked_id, UniqueLockIds_removeHwSlot_id, countLocked_findHwSlot_fle, setSlotLocked_yw, setSlotLocked_findHwSlot_fs, setSlotLocked_findHwSlot_fo, setSlotLocked_UniqueLockIds_yk, findHwSlot_pk, removeHwSlot_UniqueLockIds_ri]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
