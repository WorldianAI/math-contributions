/-
  AutoPrize (autoprize.org), problem linux-pid-idr-refcount-unlink-conserve
  Accepted 2026-12-31, proof id 61190, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getPidObj_mem (k : Nat) (l : List PidStruct) (e : PidStruct) (h : getPidObj k l = some e) : e ∈ l ∧ e.objId = k := by
  induction l <;> first | grind [getPidObj] | grind (splits := 20) [getPidObj, Option.isSome]
theorem getPidObj_none (k : Nat) (l : List PidStruct) (h : getPidObj k l = none) : ∀ e ∈ l, e.objId ≠ k := by
  induction l <;> first | grind [getPidObj] | grind (splits := 20) [getPidObj, Option.isSome]
theorem getPidObj_isNone (k : Nat) (l : List PidStruct) (h : (getPidObj k l).isSome = false) : getPidObj k l = none := by
  induction l <;> first | grind [getPidObj, Option.isSome] | grind (splits := 20) [getPidObj, Option.isSome, Option.isSome]
theorem removePidObj_len (k : Nat) (l : List PidStruct) (e : PidStruct) (h : getPidObj k l = some e) : (removePidObj k l).length + 1 = l.length := by
  induction l <;> first | grind [getPidObj, removePidObj] | grind (splits := 20) [getPidObj, removePidObj, Option.isSome]
theorem removePidObj_mem (k : Nat) (l : List PidStruct) (x : PidStruct) (h : x ∈ removePidObj k l) : x ∈ l := by
  induction l <;> first | grind [removePidObj] | grind (splits := 20) [removePidObj, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem setPidObj_len_le (oid : Nat) (f : PidStruct → PidStruct) (l : List PidStruct) : (setPidObj oid f l).length ≤ l.length := by
  induction l <;> first | grind [setPidObj] | grind (splits := 20) [setPidObj, Option.isSome]
theorem setPidObj_len_eq (oid : Nat) (f : PidStruct → PidStruct) (l : List PidStruct) : (setPidObj oid f l).length = l.length := by
  induction l <;> first | grind [setPidObj] | grind (splits := 20) [setPidObj, Option.isSome]
theorem removeLink_len_le (lnk : PidLink) (l : List PidLink) : (removeLink lnk l).length ≤ l.length := by
  induction l <;> first | grind [removeLink] | grind (splits := 20) [removeLink, Option.isSome]
theorem removeLink_sub (lnk : PidLink) (l : List PidLink) (x : PidLink) (h : x ∈ removeLink lnk l) : x ∈ l := by
  induction l <;> first | grind [removeLink] | grind (splits := 20) [removeLink, Option.isSome]
theorem NoDupLinks_removeLink_p (lnk : PidLink) (l : List PidLink) (h : NoDupLinks l) : NoDupLinks (removeLink lnk l) := by
  induction l <;> first | grind [removeLink, NoDupLinks, removeLink_sub] | grind (splits := 20) [removeLink, NoDupLinks, removeLink_sub, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getPidObj_gs (oid : Nat) (l : List PidStruct) (x : PidStruct) (h : getPidObj oid l = some x) : x ∈ l ∧ (x.objId == oid) := by
  induction l <;> first | grind [getPidObj] | grind (splits := 20) [getPidObj, Option.isSome]
theorem getPidObj_gn (oid : Nat) (l : List PidStruct) (h : getPidObj oid l = none) : ∀ x ∈ l, ¬(x.objId == oid) := by
  induction l <;> first | grind [getPidObj] | grind (splits := 20) [getPidObj, Option.isSome]
theorem removePidObj_gm (oid : Nat) (l : List PidStruct) (x : PidStruct) (h : x ∈ removePidObj oid l) : x ∈ l := by
  induction l <;> first | grind [removePidObj] | grind (splits := 20) [removePidObj, Option.isSome]
theorem removePidObj_gk (oid : Nat) (l : List PidStruct) (x : PidStruct) (h : x ∈ l) (hc : ¬(x.objId == oid)) : x ∈ removePidObj oid l := by
  induction l <;> first | grind [removePidObj] | grind (splits := 20) [removePidObj, Option.isSome]
theorem removePidObj_getPidObj_gl (oid : Nat) (l : List PidStruct) (h : (getPidObj oid l).isSome = true) : (removePidObj oid l).length + 1 = l.length := by
  induction l <;> first | grind [removePidObj, getPidObj, Option.isSome] | grind (splits := 20) [removePidObj, getPidObj, Option.isSome, Option.isSome]
theorem removeLink_gm (lnk : PidLink) (l : List PidLink) (x : PidLink) (h : x ∈ removeLink lnk l) : x ∈ l := by
  induction l <;> first | grind [removeLink] | grind (splits := 20) [removeLink, Option.isSome]
theorem removeLink_gk (lnk : PidLink) (l : List PidLink) (x : PidLink) (h : x ∈ l) (hc : ¬(x == lnk)) : x ∈ removeLink lnk l := by
  induction l <;> first | grind [removeLink] | grind (splits := 20) [removeLink, Option.isSome]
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
theorem NoDupNat_objId_ap_id (a : PidStruct) (l : List PidStruct) (h : NoDupNat (l.map (·.objId))) (h2 : ∀ x ∈ l, x.objId ≠ a.objId) : NoDupNat ((l ++ [a]).map (·.objId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem setPidObj_objId_s_hh (oid : Nat) (f : PidStruct → PidStruct) (l : List PidStruct) (hf_f : ∀ x, (f x).objId = x.objId) : ((setPidObj oid f l).map (·.objId)).Sublist (l.map (·.objId)) := by
  induction l with
  | nil => simp [setPidObj]
  | cons a0 t ih =>
    simp only [setPidObj, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_objId_setPidObj_id (oid : Nat) (f : PidStruct → PidStruct) (l : List PidStruct) (hf_f : ∀ x, (f x).objId = x.objId) (h : NoDupNat (l.map (·.objId))) : NoDupNat ((setPidObj oid f l).map (·.objId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (setPidObj_objId_s_hh oid f l hf_f)
theorem removePidObj_objId_s_hh (oid : Nat) (l : List PidStruct) : ((removePidObj oid l).map (·.objId)).Sublist (l.map (·.objId)) := by
  induction l with
  | nil => simp [removePidObj]
  | cons a0 t ih =>
    simp only [removePidObj, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_objId_removePidObj_id (oid : Nat) (l : List PidStruct) (h : NoDupNat (l.map (·.objId))) : NoDupNat ((removePidObj oid l).map (·.objId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (removePidObj_objId_s_hh oid l)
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
theorem NoDupNat_PidStruct_objId_uq_hh (l : List PidStruct) (hn : NoDupNat (l.map (·.objId))) (x y : PidStruct) (hx : x ∈ l) (hy : y ∈ l) (e : x.objId = y.objId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_PidStruct_objId_ax_hh (l : List PidStruct) (a : PidStruct) (hn : NoDupNat (l.map (·.objId))) (h : ∀ y ∈ l, y.objId ≠ a.objId) : NoDupNat ((l ++ [a]).map (·.objId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_PidStruct_nr_uq_hh (l : List PidStruct) (hn : NoDupNat (l.map (·.nr))) (x y : PidStruct) (hx : x ∈ l) (hy : y ∈ l) (e : x.nr = y.nr) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_PidStruct_nr_ax_hh (l : List PidStruct) (a : PidStruct) (hn : NoDupNat (l.map (·.nr))) (h : ∀ y ∈ l, y.nr ≠ a.nr) : NoDupNat ((l ++ [a]).map (·.nr)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem setPidObj_yw (oid0 : Nat) (f0 : PidStruct → PidStruct) (l : List PidStruct) (x : PidStruct) (h : x ∈ setPidObj oid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.objId = oid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [setPidObj] at h
  | cons a0 t ih => simp only [setPidObj] at h; grind
theorem setPidObj_yz_hh (oid0 : Nat) (f0 : PidStruct → PidStruct) (l : List PidStruct) (h : ∀ y ∈ l, y.objId ≠ oid0) : setPidObj oid0 f0 l = l := by
  induction l with
  | nil => simp [setPidObj]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [setPidObj, *]
theorem setPidObj_objId_yk_hh (oid0 : Nat) (f0 : PidStruct → PidStruct) (l : List PidStruct) (hf : ∀ y, (f0 y).objId = y.objId) (hn : (l.map (·.objId)).Nodup) (x : PidStruct) (h : x ∈ setPidObj oid0 f0 l) : (x ∈ l ∧ x.objId ≠ oid0) ∨ ∃ y ∈ l, y.objId = oid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [setPidObj] at h
  | cons a0 t ih => have hz := setPidObj_yz_hh oid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [setPidObj] at h; grind
theorem setPidObj_getPidObj_fs (oid0 : Nat) (f0 : PidStruct → PidStruct) (l : List PidStruct) (hf : ∀ y, (f0 y).objId = y.objId) : getPidObj oid0 (setPidObj oid0 f0 l) = (getPidObj oid0 l).map f0 := by
  induction l with
  | nil => simp [setPidObj, getPidObj]
  | cons a0 t ih => by_cases c : a0.objId = oid0 <;> simp [setPidObj, getPidObj, c, hf, ih]
theorem setPidObj_getPidObj_fo (oid0 : Nat) (f0 : PidStruct → PidStruct) (l : List PidStruct) (j : Nat) (hf : ∀ y, (f0 y).objId = y.objId) (hj : j ≠ oid0) : getPidObj j (setPidObj oid0 f0 l) = getPidObj j l := by
  induction l with
  | nil => simp [setPidObj, getPidObj]
  | cons a0 t ih => by_cases c : a0.objId = oid0 <;> by_cases c2 : a0.objId = j <;> first | (simp [setPidObj, getPidObj, c, c2, hf, ih]; done) | (simp [setPidObj, getPidObj, c, c2, hf, ih] <;> simp_all; done) | grind [setPidObj, getPidObj]
theorem setPidObj_NoDupNat_yi_hh (oid0 : Nat) (f0 : PidStruct → PidStruct) (l : List PidStruct) (y : PidStruct) (hn : NoDupNat (l.map (·.objId))) (h : y ∈ l) : (y ∈ setPidObj oid0 f0 l ∧ y.objId ≠ oid0) ∨ (f0 y ∈ setPidObj oid0 f0 l ∧ y.objId = oid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := setPidObj_yz_hh oid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.objId = oid0
      · exact Or.inr ⟨by simp [setPidObj, c], c⟩
      · exact Or.inl ⟨by simp [setPidObj, c], c⟩
    · by_cases c : a0.objId = oid0
      · have e : y.objId ≠ oid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [setPidObj, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [setPidObj, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [setPidObj, c, q.1], q.2⟩
grind_pattern setPidObj_NoDupNat_yi_hh => setPidObj oid0 f0 l, y ∈ l
theorem setPidObj_NoDupNat_ye_hh (oid0 : Nat) (f0 : PidStruct → PidStruct) (l : List PidStruct) (e x : PidStruct) (hf : ∀ y, (f0 y).objId = y.objId) (hn : NoDupNat (l.map (·.objId))) (hm : e ∈ l) (hk : e.objId = oid0) (h : x ∈ setPidObj oid0 f0 l) : (x ∈ l ∧ x.objId ≠ oid0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases setPidObj_objId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_PidStruct_objId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern setPidObj_NoDupNat_ye_hh => x ∈ setPidObj oid0 f0 l, e ∈ l
theorem setPidObj_NoDupNat_yk (oid0 : Nat) (f0 : PidStruct → PidStruct) (l : List PidStruct) (hf : ∀ y, (f0 y).objId = y.objId) (hn : NoDupNat (l.map (·.objId))) (x : PidStruct) (h : x ∈ setPidObj oid0 f0 l) : (x ∈ l ∧ x.objId ≠ oid0) ∨ ∃ y ∈ l, y.objId = oid0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact setPidObj_objId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getPidObj_pk_hh (oid0 : Nat) (l : List PidStruct) (e : PidStruct) (h : getPidObj oid0 l = some e) : e ∈ l ∧ (e.objId == oid0) := by
  induction l generalizing e with
  | nil => simp [getPidObj] at h
  | cons a0 t ih => first | grind [getPidObj] | (simp only [getPidObj] at h; (repeat' split at h) <;> grind)
grind_pattern getPidObj_pk_hh => getPidObj oid0 l, some e
theorem getPidObj_pk (oid0 : Nat) (l : List PidStruct) (e : PidStruct) (h : getPidObj oid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getPidObj] at h
  | cons a0 t ih => first | grind [getPidObj] | (simp only [getPidObj] at h; (repeat' split at h) <;> grind)
theorem setPidObj_mp_hh (oid0 : Nat) (f0 : PidStruct → PidStruct) (l : List PidStruct) : setPidObj oid0 f0 l = l.map (fun y => (if y.objId == oid0 then f0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [setPidObj, List.map_cons, ih]
theorem setPidObj_mp_e_hh (oid0 : Nat) (f0 : PidStruct → PidStruct) (l : List PidStruct) (x : PidStruct) (h : x ∈ setPidObj oid0 f0 l) : ∃ y ∈ l, x = (if y.objId == oid0 then f0 y else y) := by
  rw [setPidObj_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern setPidObj_mp_e_hh => x ∈ setPidObj oid0 f0 l
theorem removePidObj_rz_hh (oid0 : Nat) (l : List PidStruct) (h : ∀ y ∈ l, y.objId ≠ oid0) : removePidObj oid0 l = l := by
  induction l with
  | nil => simp [removePidObj]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removePidObj, *]
theorem removePidObj_rk_hh (oid0 : Nat) (l : List PidStruct) (hn : (l.map (·.objId)).Nodup) (x : PidStruct) : x ∈ removePidObj oid0 l ↔ x ∈ l ∧ x.objId ≠ oid0 := by
  induction l with
  | nil => simp [removePidObj]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removePidObj_rz_hh oid0 t; have hm : ∀ y ∈ t, y.objId ≠ a0.objId := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.objId = oid0
    · have w := hz (by rw [← c]; exact hm); simp [removePidObj, c, w]; grind
    · simp [removePidObj, c, i]; grind
theorem List_length_removePidObj_rm_hh  (oid0 : Nat) (l : List PidStruct) (e : PidStruct) (hn : (l.map (·.objId)).Nodup) (hm : e ∈ l) (hk : e.objId = oid0) : List.length  (removePidObj oid0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removePidObj_rz_hh oid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removePidObj, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.objId = oid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removePidObj, List.length_cons, c] at *; omega
theorem removePidObj_NoDupNat_ri (oid0 : Nat) (l : List PidStruct) (hn : NoDupNat (l.map (·.objId))) (x : PidStruct) (h : x ∈ removePidObj oid0 l) : x ∈ l ∧ x.objId ≠ oid0 := by
  rw [NoDupNat_n_hh] at hn; exact (removePidObj_rk_hh _ l hn x).1 h
theorem List_length_removePidObj_NoDupNat_rp_hh  (oid0 : Nat) (l : List PidStruct) (e : PidStruct) (hn : NoDupNat (l.map (·.objId))) (hm : e ∈ l) (hk : e.objId = oid0) : List.length  (removePidObj oid0 l) + List.length  [e] = List.length  l := by
  rw [NoDupNat_n_hh] at hn; exact List_length_removePidObj_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removePidObj_NoDupNat_rp_hh => List.length  (removePidObj oid0 l), e ∈ l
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
theorem gn (i : Nat) (l : List PidStruct) (h : getPidObj i l = none) : ∀ r ∈ l, r.objId ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getPidObj] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List PidStruct) (h : getPidObj i l = none) : i ∉ l.map (·.objId) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem rs (i : Nat) (l : List PidStruct) : (removePidObj i l).Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a t ih => simp only [removePidObj]; split
                   · exact List.sublist_cons_self _ _
                   · exact ih.cons₂ _
def cn (g : PidStruct → Nat) : List PidStruct → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : PidStruct → Nat) (l : List PidStruct) (x : PidStruct) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem uo (i : Nat) (f : PidStruct → PidStruct) (l : List PidStruct) (h : i ∉ l.map (·.objId)) : setPidObj i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [setPidObj]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem ku (i : Nat) (f : PidStruct → PidStruct) (l : List PidStruct) (p : PidStruct) (h : getPidObj i l = some p) (n : NoDupNat (l.map (·.objId))) (hk : (f p).objId = p.objId) : (p ∈ l ∧ p.objId = i) ∧ (setPidObj i f l).map (·.objId) = l.map (·.objId) ∧ (∀ x ∈ setPidObj i f l, x = f p ∨ (x ∈ l ∧ x.objId ≠ i)) ∧ (∀ g : PidStruct → Nat, cn g (setPidObj i f l) + g p = cn g l + g (f p)) ∧ getPidObj i (setPidObj i f l) = some (f p) ∧ f p ∈ setPidObj i f l ∧ ∀ y ∈ l, y.objId ≠ i → y ∈ setPidObj i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getPidObj] at h; simp only [setPidObj]; split at h
    · rename_i z; cases h; have z' : p.objId = i := by simpa using z
      rw [if_pos z, uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [getPidObj]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.objId ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [getPidObj]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem bl (a b : PidLink) : (a == b) = true ↔ a = b := beq_iff_eq
def I (p : PidStruct) : Nat := if p.inIdr = true then 1 else 0
theorem fl (l : List PidStruct) : (l.filter (·.inIdr)).length = cn I l := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.filter_cons]; cases e : a.inIdr <;> simp only [cn, I, e, if_true, Bool.false_eq_true, if_false, List.length_cons, ih] <;> omega
theorem rl (k : PidLink) (l : List PidLink) (h : NoDupLinks l) : NoDupLinks (removeLink k l) ∧ (∀ x ∈ removeLink k l, x ∈ l) ∧ (k ∈ l → (removeLink k l).length + 1 = l.length) := by
  induction l with
  | nil => exact ⟨trivial, fun x m => m, fun m => (by cases m)⟩
  | cons a t ih =>
    simp only [removeLink]; split
    · exact ⟨h.2, fun x m => List.mem_cons_of_mem _ m, fun _ => rfl⟩
    · rename_i z; obtain ⟨a1, a2, a3⟩ := ih h.2; refine ⟨⟨fun m => h.1 (a2 _ m), a1⟩, fun x m => ?_, fun m => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a2 x m)
      · rcases List.mem_cons.1 m with m | m
        · exact absurd ((bl _ _).2 m.symm) z
        · exact congrArg (· + 1) (a3 m)
theorem al (k : PidLink) (l : List PidLink) (h : NoDupLinks l) (g : k ∉ l) : NoDupLinks (l ++ [k]) := by
  induction l with
  | nil => exact ⟨by simp, trivial⟩
  | cons a t ih =>
    simp only [List.mem_cons, not_or] at g; refine ⟨fun m => ?_, ih h.2 g.2⟩; rcases List.mem_append.1 m with m | m
    · exact h.1 m
    · exact g.1 (List.mem_singleton.1 m).symm
theorem rf (i : Nat) (l : List PidStruct) (p : PidStruct) (e : getPidObj i l = some p) (h : NoDupNat (l.map (·.objId))) : (removePidObj i l).length + 1 = l.length ∧ cn I (removePidObj i l) + I p = cn I l ∧ getPidObj i (removePidObj i l) = none := by
  induction l with
  | nil => cases e
  | cons a t ih =>
    simp only [getPidObj] at e; simp only [removePidObj]; split at e
    · rename_i z; cases e; rw [if_pos z]; refine ⟨rfl, by simp only [cn]; omega, ?_⟩; cases q : getPidObj i t with
      | none => rfl
      | some y => obtain ⟨⟨y1, y2⟩, -⟩ := ku i id _ _ q h.2 rfl; exact absurd (List.mem_map.2 ⟨y, y1, y2.trans (by simpa using z : p.objId = i).symm⟩) h.1
    · rename_i z; rw [if_neg z]; obtain ⟨a1, a2, a3⟩ := ih e h.2; exact ⟨congrArg (· + 1) a1, by simp only [cn]; omega, by simp only [getPidObj]; rw [if_neg z]; exact a3⟩
def Q (n m : Nat) (p : PidStruct) : Prop := p.objId < n ∧ 1 ≤ p.nr ∧ p.nr < m ∧ p.refcount = p.extRefs + p.links.length ∧ p.refcount > 0 ∧ (p.inIdr = true → p.extRefs ≥ 1) ∧ (p.inIdr = false → p.links = []) ∧ NoDupLinks p.links
theorem mk (s : PidState) (h : ValidPid s) (i : Nat) (p : PidStruct) (e : getPidObj i s.pids = some p) (f : PidStruct → PidStruct) (hk : (f p).objId = p.objId) (hn : (f p).nr = p.nr) (hi : (f p).inIdr = true → p.inIdr = true) (q : Q s.nextObjId s.pidMax (f p)) (c a t r : Nat) (hc : c + I p = s.idrCount + I (f p)) (hl : s.allocTotal + t = a + s.freeTotal) : ValidPid ⟨s.pidMax, s.nextObjId, setPidObj i f s.pids, c, a, t, r⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h; obtain ⟨⟨b1, b0⟩, b2, b3, b4, -⟩ := ku i f _ _ e h2 hk; have b4 := b4 I; rw [fl] at h4
  have L : (setPidObj i f s.pids).length = s.pids.length := by have := congrArg List.length b2; simpa using this
  refine ⟨h1, by dsimp only; rw [b2]; exact h2, by dsimp only; omega, by dsimp only; rw [fl]; omega, fun x m => ?_, fun x m y n u v d => ?_⟩
  · rcases b3 x m with k | k
    · rw [k]; exact q
    · exact h5 x k.1
  · rcases b3 x m with k | k <;> rcases b3 y n with l | l
    · exact absurd (by rw [k, l]) d
    · rw [k] at u d ⊢; rw [hn]; exact h6 p b1 y l.1 (hi u) v (by rw [← hk]; exact d)
    · rw [l] at v d ⊢; rw [hn]; exact h6 x k.1 p b1 u (hi v) (by rw [← hk]; exact d)
    · exact h6 x k.1 y l.1 u v d
theorem step_ok (s : PidState) (o : PidOp) (h : ValidPid s) : ValidPid (stepPid s o) := by
  have ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have K : ∀ i p, getPidObj i s.pids = some p → Q s.nextObjId s.pidMax p := fun i p e => h5 p (ku i id _ _ e h2 rfl).1.1
  cases o with
  | allocPid n =>
    simp only [stepPid]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, beq_iff_eq, decide_eq_true_eq, List.any_eq_true, not_exists, not_and, Bool.and_eq_true] at z
      refine ⟨h1, by dsimp only; rw [List.map_append]; refine na _ _ h2 fun m => ?_; obtain ⟨x, m, q⟩ := List.mem_map.1 m; have := (h5 x m).1; dsimp only at q; omega, by simp only [List.length_append, List.length_cons, List.length_nil]; omega, by dsimp only; rw [fl, ca, ← fl, h4]; rfl, fun x m => ?_, fun x m y k u v d => ?_⟩
      · rcases List.mem_append.1 m with m | m
        · have := h5 x m; exact ⟨Nat.lt_succ_of_lt this.1, this.2⟩
        · rw [List.mem_singleton.1 m]; exact ⟨Nat.lt_succ_self _, by dsimp only; omega, by dsimp only; omega, rfl, Nat.one_pos, fun _ => Nat.le_refl _, fun k => (by cases k), trivial⟩
      · rcases List.mem_append.1 m with m | m <;> rcases List.mem_append.1 k with k | k
        · exact h6 x m y k u v d
        · rw [List.mem_singleton.1 k]; exact fun e => z.2 x m u e
        · rw [List.mem_singleton.1 m]; exact fun e => z.2 y k v e.symm
        · rw [List.mem_singleton.1 m, List.mem_singleton.1 k] at d; exact absurd rfl d
  | attachTask i t y =>
    simp only [stepPid]; split
    · exact h
    · rename_i p e; split
      · exact h
      · rename_i z; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true, not_exists, not_and, bl] at z
        have ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := K _ _ e
        exact mk s h i p e _ (by rfl) (by rfl) (by exact id) ⟨q1, q2, q3, by simp only [List.length_append, List.length_cons, List.length_nil]; omega, Nat.succ_pos _, q6, fun k => absurd (z.1.symm.trans k) (by decide), al _ _ q8 fun m => z.2 _ m rfl⟩ _ _ _ _ (by rfl) (by rfl)
  | detachTask i t y =>
    simp only [stepPid]; split
    · exact h
    · rename_i p e; split
      · exact h
      · rename_i z; simp only [Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true, bl] at z; obtain ⟨x, x1, x2⟩ := z; rw [x2] at x1
        have ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := K _ _ e; obtain ⟨r1, r2, r3⟩ := rl ⟨t, y⟩ p.links q8; have r3 := r3 x1
        have ii : p.inIdr = true := by
          cases c : p.inIdr with
          | true => rfl
          | false => rw [q7 c] at x1; cases x1
        have := q6 ii
        exact mk s h i p e _ (by rfl) (by rfl) (by exact id) ⟨q1, q2, q3, by dsimp only; omega, by dsimp only; omega, q6, fun k => absurd (ii.symm.trans k) (by decide), r1⟩ _ _ _ _ (by rfl) (by rfl)
  | freePidIdr i =>
    simp only [stepPid]; split
    · exact h
    · rename_i p e; split
      · exact h
      · rename_i z; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false, List.isEmpty_iff] at z
        have ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := K _ _ e; have b := (ku i id _ _ e h2 rfl).2.2.2.1 I
        have g : 1 ≤ s.idrCount := by
          rw [h4, fl]; have : ∀ l : List PidStruct, p ∈ l → I p ≤ cn I l := fun l => by
            induction l with
            | nil => intro m; cases m
            | cons a t ih => intro m; rcases List.mem_cons.1 m with m | m
                             · rw [m]; exact Nat.le_add_right _ _
                             · exact Nat.le_trans (ih m) (Nat.le_add_left _ _)
          have := this _ (ku i id _ _ e h2 rfl).1.1; simp only [I, z.1, if_true] at this; exact this
        exact mk s h i p e _ (by rfl) (by rfl) (by intro k; cases k) ⟨q1, q2, q3, q4, q5, fun k => (by cases k), fun _ => z.2, q8⟩ _ _ _ _ (by simp only [I, z.1, if_true, Bool.false_eq_true, if_false]; omega) (by rfl)
  | getPid i =>
    simp only [stepPid]; split
    · exact h
    · rename_i z; cases e : getPidObj i s.pids with
      | none => rw [e] at z; exact absurd rfl z
      | some p =>
        have ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := K _ _ e
        exact mk s h i p e _ (by rfl) (by rfl) (by exact id) ⟨q1, q2, q3, by dsimp only; omega, Nat.succ_pos _, fun k => Nat.le_succ_of_le (q6 k), q7, q8⟩ _ _ _ _ (by rfl) (by rfl)
  | putPid i =>
    simp only [stepPid]; split
    · exact h
    · rename_i p e; split
      · exact h
      · rename_i z; simp only [Bool.or_eq_true, not_or, beq_iff_eq, Bool.and_eq_true, not_and, decide_eq_true_eq] at z
        have ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := K _ _ e; split
        · rename_i y; have y : p.refcount = 1 := by simpa using y
          have ii : p.inIdr = false := by
            cases c : p.inIdr with
            | false => rfl
            | true => have := z.2 c; omega
          obtain ⟨r1, r2, -⟩ := rf _ _ _ e h2; have r2 : cn I (removePidObj i s.pids) + 0 = cn I s.pids := by rw [← r2]; simp [I, ii]
          have r := rs i s.pids; rw [fl] at h4
          exact ⟨h1, ns _ _ h2 (r.map _), by dsimp only; omega, by dsimp only; rw [fl]; omega, fun x m => h5 x (r.subset m), fun x m y n => h6 x (r.subset m) y (r.subset n)⟩
        · rename_i y; have y : p.refcount ≠ 1 := by simpa using y
          exact mk s h i p e _ (by rfl) (by rfl) (by exact id) ⟨q1, q2, q3, by dsimp only; omega, by dsimp only; omega, fun k => by have := z.2 k; dsimp only; omega, q7, q8⟩ _ _ _ _ (by rfl) (by rfl)
theorem c6 (s : PidState) (i : Nat) (p : PidStruct) (h : ValidPid s) (e : getPidObj i s.pids = some p) (a : p.inIdr = false) (b : p.extRefs = 1) : getPidObj i (stepPid s (.putPid i)).pids = none := by
  have q := h.2.2.2.2.1 p (ku i id _ _ e h.2.1 rfl).1.1; have r : p.refcount = 1 := by rw [q.2.2.2.1, q.2.2.2.2.2.2.1 a, b]; rfl
  simp only [stepPid, e]; rw [if_neg (by simp [a, b]), if_pos (by simp [r])]; exact (rf _ _ _ e h.2.1).2.2
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint gn
--nohint gk
--nohint rs
--nohint cn
--nohint ca
--nohint uo
--nohint ku
--nohint bl
--nohint I
--nohint fl
--nohint rl
--nohint al
--nohint rf
--nohint Q
--nohint mk
--nohint c6



theorem run_ok (ops : List PidOp) : ∀ s, ValidPid s → ValidPid (runPid s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPid, initPid, NoDupNat, NoDupLinks, getPidObj, setPidObj, removePidObj, removeLink, rejPid, getPidObj_mem, getPidObj_none, getPidObj_isNone, removePidObj_len, removePidObj_mem, NoDupNat_append, setPidObj_len_le, setPidObj_len_eq, removeLink_len_le, removeLink_sub, NoDupLinks_removeLink_p, NoDupNat_app, NoDupNat_cat, getPidObj_gs, getPidObj_gn, removePidObj_gm, removePidObj_gk, removePidObj_getPidObj_gl, removeLink_gm, removeLink_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_objId_ap_id, NoDupNat_objId_setPidObj_id, NoDupNat_objId_removePidObj_id, setPidObj_yw, setPidObj_getPidObj_fs, setPidObj_getPidObj_fo, setPidObj_NoDupNat_yk, getPidObj_pk, removePidObj_NoDupNat_ri]; done) | grind [ValidPid, initPid, NoDupNat, NoDupLinks, getPidObj, setPidObj, removePidObj, removeLink, rejPid, getPidObj_mem, getPidObj_none, getPidObj_isNone, removePidObj_len, removePidObj_mem, NoDupNat_append, setPidObj_len_le, setPidObj_len_eq, removeLink_len_le, removeLink_sub, NoDupLinks_removeLink_p, NoDupNat_app, NoDupNat_cat, getPidObj_gs, getPidObj_gn, removePidObj_gm, removePidObj_gk, removePidObj_getPidObj_gl, removeLink_gm, removeLink_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_objId_ap_id, NoDupNat_objId_setPidObj_id, NoDupNat_objId_removePidObj_id, setPidObj_yw, setPidObj_getPidObj_fs, setPidObj_getPidObj_fo, setPidObj_NoDupNat_yk, getPidObj_pk, removePidObj_NoDupNat_ri] | (simp [ValidPid, initPid, NoDupNat, NoDupLinks, getPidObj, setPidObj, removePidObj, removeLink, rejPid, getPidObj_mem, getPidObj_none, getPidObj_isNone, removePidObj_len, removePidObj_mem, NoDupNat_append, setPidObj_len_le, setPidObj_len_eq, removeLink_len_le, removeLink_sub, NoDupLinks_removeLink_p, NoDupNat_app, NoDupNat_cat, getPidObj_gs, getPidObj_gn, removePidObj_gm, removePidObj_gk, removePidObj_getPidObj_gl, removeLink_gm, removeLink_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_objId_ap_id, NoDupNat_objId_setPidObj_id, NoDupNat_objId_removePidObj_id, setPidObj_yw, setPidObj_getPidObj_fs, setPidObj_getPidObj_fo, setPidObj_NoDupNat_yk, getPidObj_pk, removePidObj_NoDupNat_ri]; omega))
  · (simp_all [NoDupNat, NoDupLinks, getPidObj, setPidObj, removePidObj, removeLink, initPid, rejPid, stepPid, runPid, ValidPid, pidWitness, getPidObj_mem, getPidObj_none, getPidObj_isNone, removePidObj_len, removePidObj_mem, NoDupNat_append, setPidObj_len_le, setPidObj_len_eq, removeLink_len_le, removeLink_sub, NoDupLinks_removeLink_p, NoDupNat_app, NoDupNat_cat, getPidObj_gs, getPidObj_gn, removePidObj_gm, removePidObj_gk, removePidObj_getPidObj_gl, removeLink_gm, removeLink_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_objId_ap_id, NoDupNat_objId_setPidObj_id, NoDupNat_objId_removePidObj_id, setPidObj_yw, setPidObj_getPidObj_fs, setPidObj_getPidObj_fo, setPidObj_NoDupNat_yk, getPidObj_pk, removePidObj_NoDupNat_ri]; done)
  · (simp_all [NoDupNat, NoDupLinks, getPidObj, setPidObj, removePidObj, removeLink, initPid, rejPid, stepPid, runPid, ValidPid, pidWitness, getPidObj_mem, getPidObj_none, getPidObj_isNone, removePidObj_len, removePidObj_mem, NoDupNat_append, setPidObj_len_le, setPidObj_len_eq, removeLink_len_le, removeLink_sub, NoDupLinks_removeLink_p, NoDupNat_app, NoDupNat_cat, getPidObj_gs, getPidObj_gn, removePidObj_gm, removePidObj_gk, removePidObj_getPidObj_gl, removeLink_gm, removeLink_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_objId_ap_id, NoDupNat_objId_setPidObj_id, NoDupNat_objId_removePidObj_id, setPidObj_yw, setPidObj_getPidObj_fs, setPidObj_getPidObj_fo, setPidObj_NoDupNat_yk, getPidObj_pk, removePidObj_NoDupNat_ri]; done)
  · (simp_all [NoDupNat, NoDupLinks, getPidObj, setPidObj, removePidObj, removeLink, initPid, rejPid, stepPid, runPid, ValidPid, pidWitness, getPidObj_mem, getPidObj_none, getPidObj_isNone, removePidObj_len, removePidObj_mem, NoDupNat_append, setPidObj_len_le, setPidObj_len_eq, removeLink_len_le, removeLink_sub, NoDupLinks_removeLink_p, NoDupNat_app, NoDupNat_cat, getPidObj_gs, getPidObj_gn, removePidObj_gm, removePidObj_gk, removePidObj_getPidObj_gl, removeLink_gm, removeLink_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_objId_ap_id, NoDupNat_objId_setPidObj_id, NoDupNat_objId_removePidObj_id, setPidObj_yw, setPidObj_getPidObj_fs, setPidObj_getPidObj_fo, setPidObj_NoDupNat_yk, getPidObj_pk, removePidObj_NoDupNat_ri]; done)
  · (simp_all [NoDupNat, NoDupLinks, getPidObj, setPidObj, removePidObj, removeLink, initPid, rejPid, stepPid, runPid, ValidPid, pidWitness, getPidObj_mem, getPidObj_none, getPidObj_isNone, removePidObj_len, removePidObj_mem, NoDupNat_append, setPidObj_len_le, setPidObj_len_eq, removeLink_len_le, removeLink_sub, NoDupLinks_removeLink_p, NoDupNat_app, NoDupNat_cat, getPidObj_gs, getPidObj_gn, removePidObj_gm, removePidObj_gk, removePidObj_getPidObj_gl, removeLink_gm, removeLink_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_objId_ap_id, NoDupNat_objId_setPidObj_id, NoDupNat_objId_removePidObj_id, setPidObj_yw, setPidObj_getPidObj_fs, setPidObj_getPidObj_fo, setPidObj_NoDupNat_yk, getPidObj_pk, removePidObj_NoDupNat_ri]; done)
  · (simp_all [NoDupNat, NoDupLinks, getPidObj, setPidObj, removePidObj, removeLink, initPid, rejPid, stepPid, runPid, ValidPid, pidWitness, getPidObj_mem, getPidObj_none, getPidObj_isNone, removePidObj_len, removePidObj_mem, NoDupNat_append, setPidObj_len_le, setPidObj_len_eq, removeLink_len_le, removeLink_sub, NoDupLinks_removeLink_p, NoDupNat_app, NoDupNat_cat, getPidObj_gs, getPidObj_gn, removePidObj_gm, removePidObj_gk, removePidObj_getPidObj_gl, removeLink_gm, removeLink_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_objId_ap_id, NoDupNat_objId_setPidObj_id, NoDupNat_objId_removePidObj_id, setPidObj_yw, setPidObj_getPidObj_fs, setPidObj_getPidObj_fo, setPidObj_NoDupNat_yk, getPidObj_pk, removePidObj_NoDupNat_ri]; done)
  · rename_i a b c d; exact c6 _ _ _ a b c d
  · grind [ValidPid, stepPid, NoDupNat, NoDupLinks, getPidObj, setPidObj, removePidObj, removeLink, rejPid, getPidObj_mem, getPidObj_none, getPidObj_isNone, removePidObj_len, removePidObj_mem, NoDupNat_append, setPidObj_len_le, setPidObj_len_eq, removeLink_len_le, removeLink_sub, NoDupLinks_removeLink_p, NoDupNat_app, NoDupNat_cat, getPidObj_gs, getPidObj_gn, removePidObj_gm, removePidObj_gk, removePidObj_getPidObj_gl, removeLink_gm, removeLink_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_objId_ap_id, NoDupNat_objId_setPidObj_id, NoDupNat_objId_removePidObj_id, setPidObj_yw, setPidObj_getPidObj_fs, setPidObj_getPidObj_fo, setPidObj_NoDupNat_yk, getPidObj_pk, removePidObj_NoDupNat_ri]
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
