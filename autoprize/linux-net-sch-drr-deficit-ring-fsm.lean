/-
  AutoPrize (autoprize.org), problem linux-net-sch-drr-deficit-ring-fsm
  Accepted 2026-12-31, proof id 60244, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findClass_mem (k : Nat) (l : List DrrClass) (e : DrrClass) (h : findClass k l = some e) : e ∈ l ∧ e.cid = k := by
  induction l <;> first | grind [findClass] | grind (splits := 20) [findClass, Option.isSome]
theorem findClass_none (k : Nat) (l : List DrrClass) (h : findClass k l = none) : ∀ e ∈ l, e.cid ≠ k := by
  induction l <;> first | grind [findClass] | grind (splits := 20) [findClass, Option.isSome]
theorem findClass_isNone (k : Nat) (l : List DrrClass) (h : (findClass k l).isSome = false) : findClass k l = none := by
  induction l <;> first | grind [findClass, Option.isSome] | grind (splits := 20) [findClass, Option.isSome, Option.isSome]
theorem totalQueued_findClass_le (k : Nat) (l : List DrrClass) (e : DrrClass) (h : findClass k l = some e) : (e.pkts.length) ≤ totalQueued l := by
  induction l <;> first | grind [findClass, totalQueued] | grind (splits := 20) [findClass, totalQueued, Option.isSome]
theorem allValidClasses_findClass (k : Nat) (l : List DrrClass) (e : DrrClass) (hl : allValidClasses l) (h : findClass k l = some e) : (1 ≤ e.quantum ∧ allPosNat e.pkts) := by
  induction l <;> first | grind [findClass, allValidClasses] | grind (splits := 20) [findClass, allValidClasses, Option.isSome]
theorem totalQueued_removeClass (k : Nat) (l : List DrrClass) (e : DrrClass) (h : findClass k l = some e) : totalQueued (removeClass k l) + (e.pkts.length) = totalQueued l := by
  induction l <;> first | grind [findClass, removeClass, totalQueued] | grind (splits := 20) [findClass, removeClass, totalQueued, Option.isSome]
theorem removeClass_len (k : Nat) (l : List DrrClass) (e : DrrClass) (h : findClass k l = some e) : (removeClass k l).length + 1 = l.length := by
  induction l <;> first | grind [findClass, removeClass] | grind (splits := 20) [findClass, removeClass, Option.isSome]
theorem removeClass_mem (k : Nat) (l : List DrrClass) (x : DrrClass) (h : x ∈ removeClass k l) : x ∈ l := by
  induction l <;> first | grind [removeClass] | grind (splits := 20) [removeClass, Option.isSome]
theorem allValidClasses_removeClass (k : Nat) (l : List DrrClass) (h : allValidClasses l) : allValidClasses (removeClass k l) := by
  induction l <;> first | grind [removeClass, allValidClasses] | grind (splits := 20) [removeClass, allValidClasses, Option.isSome]
theorem hasNat_iff (k : Nat) (l : List Nat) : hasNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_f (k : Nat) (l : List Nat) (h : hasNat k l = false) : k ∉ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_app (k : Nat) (l m : List Nat) : hasNat k (l ++ m) = (hasNat k l || hasNat k m) := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem allPosNat_mem (l : List Nat) (e : Nat) (h : allPosNat l) (hm : e ∈ l) : 1 ≤ e := by
  induction l <;> first | grind [allPosNat] | grind (splits := 20) [allPosNat, Option.isSome]
theorem allValidClasses_mem (l : List DrrClass) (e : DrrClass) (h : allValidClasses l) (hm : e ∈ l) : (1 ≤ e.quantum ∧ allPosNat e.pkts) := by
  induction l <;> first | grind [allValidClasses] | grind (splits := 20) [allValidClasses, Option.isSome]
theorem totalQueued_append (l m : List DrrClass) : totalQueued (l ++ m) = totalQueued l + totalQueued m := by
  induction l <;> first | grind [totalQueued] | grind (splits := 20) [totalQueued, Option.isSome]
theorem allPosNat_append (l m : List Nat) : allPosNat (l ++ m) ↔ allPosNat l ∧ allPosNat m := by
  induction l <;> first | grind [allPosNat] | grind (splits := 20) [allPosNat, Option.isSome]
theorem allValidClasses_append (l m : List DrrClass) : allValidClasses (l ++ m) ↔ allValidClasses l ∧ allValidClasses m := by
  induction l <;> first | grind [allValidClasses] | grind (splits := 20) [allValidClasses, Option.isSome]
theorem updateClass_len_le (cNew : DrrClass) (l : List DrrClass) : (updateClass cNew l).length ≤ l.length := by
  induction l <;> first | grind [updateClass] | grind (splits := 20) [updateClass, Option.isSome]
theorem updateClass_len_eq (cNew : DrrClass) (l : List DrrClass) : (updateClass cNew l).length = l.length := by
  induction l <;> first | grind [updateClass] | grind (splits := 20) [updateClass, Option.isSome]
theorem allValidClasses_updateClass (cNew : DrrClass) (l : List DrrClass) (h : allValidClasses l) (ha : (1 ≤ cNew.quantum ∧ allPosNat cNew.pkts)) : allValidClasses (updateClass cNew l) := by
  induction l <;> first | grind [updateClass, allValidClasses] | grind (splits := 20) [updateClass, allValidClasses, Option.isSome]
theorem allPosNat_cat (l m : List Nat) : allPosNat (l ++ m) ↔ allPosNat l ∧ allPosNat m := by
  induction l <;> first | grind [allPosNat] | grind (splits := 20) [allPosNat, Option.isSome]
theorem allValidClasses_cat (l m : List DrrClass) : allValidClasses (l ++ m) ↔ allValidClasses l ∧ allValidClasses m := by
  induction l <;> first | grind [allValidClasses] | grind (splits := 20) [allValidClasses, Option.isSome]
theorem noDupNat_cat (l m : List Nat) : noDupNat (l ++ m) ↔ noDupNat l ∧ noDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDupNat, hasNat_iff] | grind (splits := 20) [noDupNat, hasNat_iff, Option.isSome]
theorem findClass_gs (cid : Nat) (l : List DrrClass) (x : DrrClass) (h : findClass cid l = some x) : x ∈ l ∧ (x.cid == cid) := by
  induction l <;> first | grind [findClass] | grind (splits := 20) [findClass, Option.isSome]
theorem findClass_gn (cid : Nat) (l : List DrrClass) (h : findClass cid l = none) : ∀ x ∈ l, ¬(x.cid == cid) := by
  induction l <;> first | grind [findClass] | grind (splits := 20) [findClass, Option.isSome]
theorem removeClass_gm (cid : Nat) (l : List DrrClass) (x : DrrClass) (h : x ∈ removeClass cid l) : x ∈ l := by
  induction l <;> first | grind [removeClass] | grind (splits := 20) [removeClass, Option.isSome]
theorem removeClass_gk (cid : Nat) (l : List DrrClass) (x : DrrClass) (h : x ∈ l) (hc : ¬(x.cid == cid)) : x ∈ removeClass cid l := by
  induction l <;> first | grind [removeClass] | grind (splits := 20) [removeClass, Option.isSome]
theorem removeClass_findClass_gl (cid : Nat) (l : List DrrClass) (h : (findClass cid l).isSome = true) : (removeClass cid l).length + 1 = l.length := by
  induction l <;> first | grind [removeClass, findClass, Option.isSome] | grind (splits := 20) [removeClass, findClass, Option.isSome, Option.isSome]
theorem allPosNat_gp  (l : List Nat) (x : Nat) (h : allPosNat l) (hm : x ∈ l) : (1 ≤ x) := by
  induction l <;> first | grind [allPosNat] | grind (splits := 20) [allPosNat, Option.isSome]
theorem allValidClasses_gp  (l : List DrrClass) (x : DrrClass) (h : allValidClasses l) (hm : x ∈ l) : ((1 ≤ x.quantum ∧ allPosNat x.pkts)) := by
  induction l <;> first | grind [allValidClasses] | grind (splits := 20) [allValidClasses, Option.isSome]
theorem hasNat_mt (k : Nat) (l : List Nat) : hasNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_app_or (x : Nat) (l m : List Nat) : hasNat x (l ++ m) = (hasNat x l || hasNat x m) := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem totalQueued_app_add  (l m : List DrrClass) : totalQueued  (l ++ m) = totalQueued  l + totalQueued  m := by
  induction l <;> first | grind [totalQueued] | grind (splits := 20) [totalQueued, Option.isSome]
theorem hasNat_m_hh (k : Nat) (l : List Nat) : hasNat k l = false ↔ k ∉ l := by
  induction l with
  | nil => simp [hasNat]
  | cons a0 t ih => simp only [hasNat]; first | grind | (split <;> grind)
theorem noDupNat_n_hh (l : List Nat) : (noDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons a0 t ih => first | (simp only [noDupNat, List.nodup_cons, ih, hasNat_m_hh]; done) | grind [noDupNat, List.nodup_cons, hasNat_m_hh]
theorem classIds_i_hh (l : List DrrClass) : classIds l = l.map (·.cid) := by
  induction l <;> simp_all [classIds]
theorem noDupNat_classIds_ap_id (a : DrrClass) (l : List DrrClass) (h : noDupNat (classIds l)) (h2 : ∀ x ∈ l, x.cid ≠ a.cid) : noDupNat (classIds (l ++ [a])) := by
  rw [classIds_i_hh] at h ⊢; rw [noDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateClass_cid_s_hh (cNew : DrrClass) (l : List DrrClass) : ((updateClass cNew l).map (·.cid)).Sublist (l.map (·.cid)) := by
  induction l with
  | nil => simp [updateClass]
  | cons a0 t ih =>
    simp only [updateClass, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupNat_classIds_updateClass_id (cNew : DrrClass) (l : List DrrClass) (h : noDupNat (classIds l)) : noDupNat (classIds (updateClass cNew l)) := by
  rw [classIds_i_hh] at h ⊢; rw [noDupNat_n_hh] at h ⊢; exact h.sublist (updateClass_cid_s_hh cNew l)
theorem removeClass_cid_s_hh (cid : Nat) (l : List DrrClass) : ((removeClass cid l).map (·.cid)).Sublist (l.map (·.cid)) := by
  induction l with
  | nil => simp [removeClass]
  | cons a0 t ih =>
    simp only [removeClass, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupNat_classIds_removeClass_id (cid : Nat) (l : List DrrClass) (h : noDupNat (classIds l)) : noDupNat (classIds (removeClass cid l)) := by
  rw [classIds_i_hh] at h ⊢; rw [noDupNat_n_hh] at h ⊢; exact h.sublist (removeClass_cid_s_hh cid l)
theorem totalQueued_findClass_fle  (k0 : Nat) (l0 : List DrrClass) (e0 : DrrClass) (h : findClass k0 l0 = some e0) : e0.pkts.length ≤ totalQueued l0 := by
  induction l0 with
  | nil => simp [findClass] at h
  | cons a0 t0 ih =>
    simp only [findClass] at h; split at h
    · cases h; simp only [totalQueued]; omega
    · have := ih h; simp only [totalQueued]; omega
theorem totalQueued_removeClass_frm  (k0 : Nat) (l0 : List DrrClass) (e0 : DrrClass) (h : findClass k0 l0 = some e0) : totalQueued (removeClass k0 l0) + e0.pkts.length = totalQueued l0 := by
  induction l0 with
  | nil => simp [findClass] at h
  | cons a0 t0 ih =>
    simp only [findClass] at h; simp only [removeClass]; split at h
    · rename_i c; cases h; simp only [c, if_true, totalQueued]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, totalQueued]; omega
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
theorem noDupNat_DrrClass_cid_uq_hh (l : List DrrClass) (hn : noDupNat (l.map (·.cid))) (x y : DrrClass) (hx : x ∈ l) (hy : y ∈ l) (e : x.cid = y.cid) : x = y := by
  rw [noDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem noDupNat_DrrClass_cid_ax_hh (l : List DrrClass) (a : DrrClass) (hn : noDupNat (l.map (·.cid))) (h : ∀ y ∈ l, y.cid ≠ a.cid) : noDupNat ((l ++ [a]).map (·.cid)) := by
  rw [noDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem findClass_pk_hh (cid0 : Nat) (l : List DrrClass) (e : DrrClass) (h : findClass cid0 l = some e) : e ∈ l ∧ (e.cid == cid0) := by
  induction l generalizing e with
  | nil => simp [findClass] at h
  | cons a0 t ih => first | grind [findClass] | (simp only [findClass] at h; (repeat' split at h) <;> grind)
grind_pattern findClass_pk_hh => findClass cid0 l, some e
theorem findClass_pk (cid0 : Nat) (l : List DrrClass) (e : DrrClass) (h : findClass cid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findClass] at h
  | cons a0 t ih => first | grind [findClass] | (simp only [findClass] at h; (repeat' split at h) <;> grind)
theorem totalQueued_ml_hh  (l : List DrrClass) (e : DrrClass) (h : e ∈ l) : totalQueued  [e] ≤ totalQueued  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [totalQueued]; omega
                    · have := ih g; simp only [totalQueued] at *; omega
grind_pattern totalQueued_ml_hh => totalQueued  l, e ∈ l
theorem removeClass_rz_hh (cid0 : Nat) (l : List DrrClass) (h : ∀ y ∈ l, y.cid ≠ cid0) : removeClass cid0 l = l := by
  induction l with
  | nil => simp [removeClass]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeClass, *]
theorem removeClass_rk_hh (cid0 : Nat) (l : List DrrClass) (hn : (l.map (·.cid)).Nodup) (x : DrrClass) : x ∈ removeClass cid0 l ↔ x ∈ l ∧ x.cid ≠ cid0 := by
  induction l with
  | nil => simp [removeClass]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeClass_rz_hh cid0 t; have hm : ∀ y ∈ t, y.cid ≠ a0.cid := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.cid = cid0
    · have w := hz (by rw [← c]; exact hm); simp [removeClass, c, w]; grind
    · simp [removeClass, c, i]; grind
theorem totalQueued_removeClass_rm_hh  (cid0 : Nat) (l : List DrrClass) (e : DrrClass) (hn : (l.map (·.cid)).Nodup) (hm : e ∈ l) (hk : e.cid = cid0) : totalQueued  (removeClass cid0 l) + totalQueued  [e] = totalQueued  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeClass_rz_hh cid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeClass, totalQueued, w, hk]; try omega
    · have := i g; have c : ¬ (a0.cid = cid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeClass, totalQueued, c] at *; omega
theorem List_length_removeClass_rm_hh  (cid0 : Nat) (l : List DrrClass) (e : DrrClass) (hn : (l.map (·.cid)).Nodup) (hm : e ∈ l) (hk : e.cid = cid0) : List.length  (removeClass cid0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeClass_rz_hh cid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeClass, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.cid = cid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeClass, List.length_cons, c] at *; omega
theorem removeClass_noDupNat_ri (cid0 : Nat) (l : List DrrClass) (hn : noDupNat (l.map (·.cid))) (x : DrrClass) (h : x ∈ removeClass cid0 l) : x ∈ l ∧ x.cid ≠ cid0 := by
  rw [noDupNat_n_hh] at hn; exact (removeClass_rk_hh _ l hn x).1 h
theorem totalQueued_removeClass_noDupNat_rp_hh  (cid0 : Nat) (l : List DrrClass) (e : DrrClass) (hn : noDupNat (l.map (·.cid))) (hm : e ∈ l) (hk : e.cid = cid0) : totalQueued  (removeClass cid0 l) + totalQueued  [e] = totalQueued  l := by
  rw [noDupNat_n_hh] at hn; exact totalQueued_removeClass_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern totalQueued_removeClass_noDupNat_rp_hh => totalQueued  (removeClass cid0 l), e ∈ l
theorem List_length_removeClass_noDupNat_rp_hh  (cid0 : Nat) (l : List DrrClass) (e : DrrClass) (hn : noDupNat (l.map (·.cid))) (hm : e ∈ l) (hk : e.cid = cid0) : List.length  (removeClass cid0 l) + List.length  [e] = List.length  l := by
  rw [noDupNat_n_hh] at hn; exact List_length_removeClass_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeClass_noDupNat_rp_hh => List.length  (removeClass cid0 l), e ∈ l
theorem updateClass_vm (cNew0 : DrrClass) (l : List DrrClass) (x : DrrClass) (h : x ∈ updateClass cNew0 l) : x ∈ l ∨ x = cNew0 := by
  induction l with
  | nil => simp [updateClass] at h
  | cons a0 t ih => simp only [updateClass] at h; grind
theorem totalQueued_removeClass_lx_hh  (cid0 : Nat) (l : List DrrClass) : totalQueued  (removeClass cid0 l) ≤ totalQueued  l := by
  induction l with
  | nil => simp [removeClass, totalQueued]
  | cons a0 t ih => simp only [removeClass, totalQueued]; (repeat' split) <;> simp_all [totalQueued] <;> omega
grind_pattern totalQueued_removeClass_lx_hh => totalQueued  (removeClass cid0 l)
--auto
theorem hm (x : Nat) (l : List Nat) : hasNat x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [hasNat]
  | cons a t ih => simp only [hasNat]; split
                   · rename_i z; simp only [beq_iff_eq] at z; simp [z]
                   · rename_i z; simp only [beq_iff_eq] at z; rw [ih, List.mem_cons]; exact ⟨Or.inr, fun h => h.resolve_left (fun e => z e.symm)⟩
theorem hf (x : Nat) (l : List Nat) : hasNat x l = false ↔ x ∉ l := by rw [← hm]; simp
theorem na (x : Nat) (l : List Nat) (h : noDupNat l) (n : x ∉ l) : noDupNat (l ++ [x]) := by
  induction l with
  | nil => exact ⟨rfl, trivial⟩
  | cons a t ih => refine ⟨(hf _ _).2 ?_, ih h.2 (fun m => n (List.mem_cons_of_mem _ m))⟩
                   have q := (hf _ _).1 h.1; intro m; rcases List.mem_append.1 m with m | m
                   · exact q m
                   · exact n (by rw [← List.mem_singleton.1 m]; simp)
theorem ui (c : DrrClass) (l : List DrrClass) : classIds (updateClass c l) = classIds l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updateClass]; split
                   · rename_i z; simp only [beq_iff_eq] at z; simp only [classIds, z]
                   · simp only [classIds, ih]
theorem fs (c o : DrrClass) (l : List DrrClass) (h : findClass c.cid l = some o) : findClass c.cid (updateClass c l) = some c := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [findClass] at h; simp only [updateClass]; split at h
                   · rename_i z; rw [if_pos z]; simp [findClass]
                   · rename_i z; rw [if_neg z]; simp only [findClass]; rw [if_neg z]; exact ih h
theorem fo (c : DrrClass) (j : Nat) (l : List DrrClass) (n : j ≠ c.cid) : findClass j (updateClass c l) = findClass j l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updateClass]; split
                   · rename_i z; simp only [beq_iff_eq] at z; simp only [findClass]
                     rw [if_neg (by simp only [beq_iff_eq]; omega), if_neg (by simp only [beq_iff_eq]; omega)]
                   · simp only [findClass, ih]
theorem uv (c : DrrClass) (l : List DrrClass) (h : allValidClasses l) (v : 1 ≤ c.quantum ∧ allPosNat c.pkts) : allValidClasses (updateClass c l) := by
  induction l with
  | nil => trivial
  | cons a t ih => simp only [updateClass]; split
                   · exact ⟨v, h.2⟩
                   · exact ⟨h.1, ih h.2⟩
theorem ut (c o : DrrClass) (l : List DrrClass) (h : findClass c.cid l = some o) : totalQueued (updateClass c l) + o.pkts.length = totalQueued l + c.pkts.length := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [findClass] at h; simp only [updateClass]; split at h
                   · rename_i z; cases h; rw [if_pos z]; simp only [totalQueued]; omega
                   · rename_i z; rw [if_neg z]; simp only [totalQueued]; have := ih h; omega
theorem fi (i : Nat) (o : DrrClass) (l : List DrrClass) (h : findClass i l = some o) : o.cid = i := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [findClass] at h; split at h
                   · rename_i z; cases h; simpa using z
                   · exact ih h
theorem fv (i : Nat) (o : DrrClass) (l : List DrrClass) (h : findClass i l = some o) (v : allValidClasses l) : 1 ≤ o.quantum ∧ allPosNat o.pkts := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [findClass] at h; split at h
                   · cases h; exact v.1
                   · exact ih h v.2
theorem f0 (i : Nat) (l : List DrrClass) : findClass i l = none ↔ i ∉ classIds l := by
  induction l with
  | nil => simp [findClass, classIds]
  | cons a t ih => simp only [findClass, classIds]; split
                   · rename_i z; simp only [beq_iff_eq] at z; simp [z]
                   · rename_i z; simp only [beq_iff_eq] at z; rw [ih, List.mem_cons, not_or]; exact ⟨fun h => ⟨fun e => z e.symm, h⟩, fun h => h.2⟩
theorem ap (l : List Nat) (x : Nat) (h : allPosNat l) (p : 1 ≤ x) : allPosNat (l ++ [x]) := by
  induction l with
  | nil => exact ⟨p, trivial⟩
  | cons a t ih => exact ⟨h.1, ih h.2⟩
theorem ri (i j : Nat) (l : List DrrClass) (h : j ∈ classIds (removeClass i l)) : j ∈ classIds l := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [removeClass] at h; split at h
                   · exact List.mem_cons_of_mem _ h
                   · rcases List.mem_cons.1 h with h | h
                     · rw [h]; exact List.mem_cons_self
                     · exact List.mem_cons_of_mem _ (ih h)
theorem rn (i : Nat) (l : List DrrClass) (h : noDupNat (classIds l)) : noDupNat (classIds (removeClass i l)) := by
  induction l with
  | nil => trivial
  | cons a t ih => simp only [removeClass]; split
                   · exact h.2
                   · exact ⟨(hf _ _).2 (fun m => (hf _ _).1 h.1 (ri _ _ _ m)), ih h.2⟩
theorem ra (i : Nat) (l : List DrrClass) (h : allValidClasses l) : allValidClasses (removeClass i l) := by
  induction l with
  | nil => trivial
  | cons a t ih => simp only [removeClass]; split
                   · exact h.2
                   · exact ⟨h.1, ih h.2⟩
theorem ro (i j : Nat) (l : List DrrClass) (n : j ≠ i) : findClass j (removeClass i l) = findClass j l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [removeClass]; split
                   · rename_i z; simp only [beq_iff_eq] at z; simp only [findClass]; rw [if_neg (by simp only [beq_iff_eq]; omega)]
                   · simp only [findClass, ih]
theorem rs (i : Nat) (l : List DrrClass) (h : noDupNat (classIds l)) : findClass i (removeClass i l) = none := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [removeClass]; split
                   · rename_i z; simp only [beq_iff_eq] at z; exact (f0 _ _).2 (z ▸ (hf _ _).1 h.1)
                   · rename_i z; simp only [findClass]; rw [if_neg z]; exact ih h.2
theorem rt (i : Nat) (o : DrrClass) (l : List DrrClass) (h : findClass i l = some o) : totalQueued (removeClass i l) + o.pkts.length = totalQueued l := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [findClass] at h; simp only [removeClass]; split at h
                   · rename_i z; cases h; rw [if_pos z]; simp only [totalQueued]; omega
                   · rename_i z; rw [if_neg z]; simp only [totalQueued]; have := ih h; omega
theorem up (s s' : DrrState) (h : ValidDrr s) (c o : DrrClass) (f : findClass c.cid s.classes = some o) (cv : 1 ≤ c.quantum ∧ allPosNat c.pkts)
    (e : s'.classes = updateClass c s.classes) (n : noDupNat s'.active)
    (m1 : c.cid ∈ s'.active ↔ c.pkts ≠ []) (m2 : ∀ j, j ≠ c.cid → (j ∈ s'.active ↔ j ∈ s.active))
    (t : c.pkts.length + s.enqueued + s'.dequeued = o.pkts.length + s'.enqueued + s.dequeued) : ValidDrr s' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨by rw [e, ui]; exact h1, n, by rw [e]; exact uv _ _ h3 cv, fun j => ?_, ?_⟩
  · rw [e, hm]; by_cases z : j = c.cid
    · subst z; rw [fs _ _ _ f, m1]; exact ⟨fun p => ⟨c, rfl, p⟩, fun ⟨x, y, p⟩ => by cases y; exact p⟩
    · rw [fo _ _ _ z, m2 j z, ← hm]; exact h4 j
  · rw [e]; have := ut _ _ _ f; omega
theorem step_ok (s : DrrState) (op : DrrOp) (h : ValidDrr s) : ValidDrr (stepDrr s op) := by
  have h0 := h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases op with
  | addClass i q =>
    simp only [stepDrr]; split
    · exact h0
    · rename_i z; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at z
      have f : findClass i s.classes = none := by
        cases y : findClass i s.classes with
        | none => rfl
        | some o => rw [y] at z; exact (z.2 rfl).elim
      refine ⟨⟨(hf _ _).2 ((f0 _ _).1 f), h1⟩, h2, ⟨⟨Nat.pos_of_ne_zero z.1, trivial⟩, h3⟩, fun j => ?_, by simp only [totalQueued, List.length_nil]; omega⟩
      refine (h4 j).trans ?_
      simp only [findClass]; split
      · rename_i y; simp only [beq_iff_eq] at y; rw [← y, f]
        exact ⟨fun ⟨x, p, _⟩ => (by cases p), fun ⟨x, p, q⟩ => by cases p; exact (q rfl).elim⟩
      · exact Iff.rfl
  | enqueue i p =>
    simp only [stepDrr]; split
    · exact h0
    · rename_i z; simp only [beq_iff_eq] at z; split
      · exact h0
      · rename_i o f; have g := fi _ _ _ f; have v := fv _ _ _ f h3; subst g
        split
        · rename_i y; have y : o.pkts = [] := List.isEmpty_iff.1 y
          have k : o.cid ∉ s.active := by
            intro m; obtain ⟨x, a, b⟩ := (h4 _).1 ((hm _ _).2 m); rw [f] at a; cases a; exact b y
          exact up s _ h0 (c := { o with deficit := o.quantum, pkts := [p] }) o f ⟨v.1, Nat.pos_of_ne_zero z, trivial⟩ rfl (na _ _ h2 k)
            ⟨fun _ => by simp, fun _ => by simp⟩ (fun j n => by simp only [List.mem_append, List.mem_singleton]; exact ⟨fun h => h.resolve_right n, Or.inl⟩)
            (by simp only [y, List.length_cons, List.length_nil]; omega)
        · rename_i y; have y : o.pkts ≠ [] := fun e => y (List.isEmpty_iff.2 e)
          exact up s _ h0 (c := { o with pkts := o.pkts ++ [p] }) o f ⟨v.1, ap _ _ v.2 (Nat.pos_of_ne_zero z)⟩ rfl h2
            ⟨fun _ => by simp, fun _ => (hm _ _).1 ((h4 _).2 ⟨o, f, y⟩)⟩ (fun j n => Iff.rfl)
            (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  | dequeueStep =>
    simp only [stepDrr]; split
    · exact h0
    · rename_i i rest a; split
      · exact h0
      · rename_i o f; have g := fi _ _ _ f; have v := fv _ _ _ f h3; subst g
        have h2' := h2; rw [a] at h2'; have k := (hf _ _).1 h2'.1
        split
        · exact h0
        · rename_i p more y; rw [y] at v; split
          · refine up s _ h0 (c := { o with deficit := o.deficit - p, pkts := more }) o f ⟨v.1, v.2.2⟩ rfl ?_ ?_ ?_ ?_
            · show noDupNat (if more.isEmpty then rest else o.cid :: rest); split
              · exact h2'.2
              · exact h2'
            · show o.cid ∈ (if more.isEmpty then rest else o.cid :: rest) ↔ more ≠ []; split
              · rename_i w; exact ⟨fun m => (k m).elim, fun m => (m (List.isEmpty_iff.1 w)).elim⟩
              · rename_i w; exact ⟨fun _ e => w (List.isEmpty_iff.2 e), fun _ => List.mem_cons_self⟩
            · intro j n; have n : j ≠ o.cid := n; show j ∈ (if more.isEmpty then rest else o.cid :: rest) ↔ _; rw [a, List.mem_cons]; split
              · exact ⟨Or.inr, fun h => h.resolve_left n⟩
              · rw [List.mem_cons]
            · simp only [y, List.length_cons]; omega
          · refine up s _ h0 (c := { o with deficit := o.deficit + o.quantum }) o f ⟨v.1, by rw [y]; exact v.2⟩ rfl (na _ _ h2'.2 k) ?_ ?_ ?_
            · exact ⟨fun _ => by show o.pkts ≠ []; rw [y]; simp, fun _ => by simp⟩
            · intro j n; have n : j ≠ o.cid := n; simp only [a, List.mem_append, List.mem_cons, List.mem_singleton]; simp [n]
            · rfl
  | delClass i =>
    simp only [stepDrr]; split
    · exact h0
    · rename_i o f; split
      · exact h0
      · rename_i y; have y : o.pkts = [] := by simpa using y
        refine ⟨rn _ _ h1, h2, ra _ _ h3, fun j => (h4 j).trans ?_, ?_⟩
        · show _ ↔ ∃ c, findClass j (removeClass i s.classes) = some c ∧ _
          by_cases z : j = i
          · subst z; rw [rs _ _ h1, f]; exact ⟨fun ⟨x, p, q⟩ => by cases p; exact (q y).elim, fun ⟨x, p, _⟩ => by cases p⟩
          · rw [ro _ _ _ z]
        · have := rt _ _ _ f; rw [y] at this; show totalQueued (removeClass i s.classes) + s.dequeued = s.enqueued; simp only [List.length_nil] at this; omega
theorem c2 (s : DrrState) (i : Nat) (o : DrrClass) (p : Nat) (h : 1 ≤ p) (f : findClass i s.classes = some o) (e : o.pkts = []) : findClass i (stepDrr s (.enqueue i p)).classes = some { o with deficit := o.quantum, pkts := [p] } := by
  have g := fi _ _ _ f; subst g; have z : ¬ (p == 0) = true := by simp only [beq_iff_eq]; omega
  simp only [stepDrr, f, if_neg z, if_pos (List.isEmpty_iff.2 e)]
  exact fs { o with deficit := o.quantum, pkts := [p] } o _ f
theorem c5 (s : DrrState) (i : Nat) (r : List Nat) (o : DrrClass) (p : Nat) (m : List Nat) (a : s.active = i :: r) (f : findClass i s.classes = some o) (e : o.pkts = p :: m) (l : p ≤ o.deficit) : findClass i (stepDrr s .dequeueStep).classes = some { o with deficit := o.deficit - p, pkts := m } := by
  have g := fi _ _ _ f; subst g; simp only [stepDrr, a, f, e, if_pos l]
  exact fs { o with deficit := o.deficit - p, pkts := m } o _ f
theorem c10 (s : DrrState) (i : Nat) (r : List Nat) (o : DrrClass) (p : Nat) (m : List Nat) (a : s.active = i :: r) (f : findClass i s.classes = some o) (e : o.pkts = p :: m) (l : o.deficit < p) : findClass i (stepDrr s .dequeueStep).classes = some { o with deficit := o.deficit + o.quantum } := by
  have g := fi _ _ _ f; subst g; simp only [stepDrr, a, f, e, if_neg (Nat.not_le_of_lt l)]
  have := fs { o with deficit := o.deficit + o.quantum } o _ f; simpa only [e] using this
--nohint hm
--nohint hf
--nohint na
--nohint ui
--nohint fs
--nohint fo
--nohint uv
--nohint ut
--nohint fi
--nohint fv
--nohint f0
--nohint ap
--nohint ri
--nohint rn
--nohint ra
--nohint ro
--nohint rs
--nohint rt
--nohint up
--nohint c2
--nohint c5
theorem c12 (s : DrrState) (i j p : Nat) (n : j ≠ i) : findClass j (stepDrr s (.enqueue i p)).classes = findClass j s.classes := by
  simp only [stepDrr]; split
  · rfl
  · split
    · rfl
    · rename_i o f; have g := fi _ _ _ f; subst g; split
      · exact fo { o with deficit := o.quantum, pkts := [p] } _ _ n
      · exact fo { o with pkts := o.pkts ++ [p] } _ _ n
--nohint c10



theorem run_ok (ops : List DrrOp) : ∀ s, ValidDrr s → ValidDrr (runDrr s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidDrr (initDrr ) := by
  first | (simp [ValidDrr, initDrr, hasNat, noDupNat, classIds, findClass, updateClass, removeClass, allPosNat, allValidClasses, totalQueued, activeMatchesNonEmpty, findClass_mem, findClass_none, findClass_isNone, totalQueued_findClass_le, allValidClasses_findClass, totalQueued_removeClass, removeClass_len, removeClass_mem, allValidClasses_removeClass, hasNat_iff, hasNat_f, hasNat_app, allPosNat_mem, allValidClasses_mem, totalQueued_append, allPosNat_append, allValidClasses_append, updateClass_len_le, updateClass_len_eq, allValidClasses_updateClass, allPosNat_cat, allValidClasses_cat, noDupNat_cat, findClass_gs, findClass_gn, removeClass_gm, removeClass_gk, removeClass_findClass_gl, allPosNat_gp, allValidClasses_gp, hasNat_mt, hasNat_app_or, totalQueued_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_updateClass_id, noDupNat_classIds_removeClass_id, totalQueued_findClass_fle, totalQueued_removeClass_frm, findClass_pk, removeClass_noDupNat_ri, updateClass_vm, c12]; done) | grind [ValidDrr, initDrr, hasNat, noDupNat, classIds, findClass, updateClass, removeClass, allPosNat, allValidClasses, totalQueued, activeMatchesNonEmpty, findClass_mem, findClass_none, findClass_isNone, totalQueued_findClass_le, allValidClasses_findClass, totalQueued_removeClass, removeClass_len, removeClass_mem, allValidClasses_removeClass, hasNat_iff, hasNat_f, hasNat_app, allPosNat_mem, allValidClasses_mem, totalQueued_append, allPosNat_append, allValidClasses_append, updateClass_len_le, updateClass_len_eq, allValidClasses_updateClass, allPosNat_cat, allValidClasses_cat, noDupNat_cat, findClass_gs, findClass_gn, removeClass_gm, removeClass_gk, removeClass_findClass_gl, allPosNat_gp, allValidClasses_gp, hasNat_mt, hasNat_app_or, totalQueued_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_updateClass_id, noDupNat_classIds_removeClass_id, totalQueued_findClass_fle, totalQueued_removeClass_frm, findClass_pk, removeClass_noDupNat_ri, updateClass_vm, c12] | (simp [ValidDrr, initDrr, hasNat, noDupNat, classIds, findClass, updateClass, removeClass, allPosNat, allValidClasses, totalQueued, activeMatchesNonEmpty, findClass_mem, findClass_none, findClass_isNone, totalQueued_findClass_le, allValidClasses_findClass, totalQueued_removeClass, removeClass_len, removeClass_mem, allValidClasses_removeClass, hasNat_iff, hasNat_f, hasNat_app, allPosNat_mem, allValidClasses_mem, totalQueued_append, allPosNat_append, allValidClasses_append, updateClass_len_le, updateClass_len_eq, allValidClasses_updateClass, allPosNat_cat, allValidClasses_cat, noDupNat_cat, findClass_gs, findClass_gn, removeClass_gm, removeClass_gk, removeClass_findClass_gl, allPosNat_gp, allValidClasses_gp, hasNat_mt, hasNat_app_or, totalQueued_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_updateClass_id, noDupNat_classIds_removeClass_id, totalQueued_findClass_fle, totalQueued_removeClass_frm, findClass_pk, removeClass_noDupNat_ri, updateClass_vm, c12]; omega)
theorem reach_ok  (ops : List DrrOp) : ValidDrr (runDrr (initDrr ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runDrr (initDrr ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDrr, initDrr, hasNat, noDupNat, classIds, findClass, updateClass, removeClass, allPosNat, allValidClasses, totalQueued, activeMatchesNonEmpty, findClass_mem, findClass_none, findClass_isNone, totalQueued_findClass_le, allValidClasses_findClass, totalQueued_removeClass, removeClass_len, removeClass_mem, allValidClasses_removeClass, hasNat_iff, hasNat_f, hasNat_app, allPosNat_mem, allValidClasses_mem, totalQueued_append, allPosNat_append, allValidClasses_append, updateClass_len_le, updateClass_len_eq, allValidClasses_updateClass, allPosNat_cat, allValidClasses_cat, noDupNat_cat, findClass_gs, findClass_gn, removeClass_gm, removeClass_gk, removeClass_findClass_gl, allPosNat_gp, allValidClasses_gp, hasNat_mt, hasNat_app_or, totalQueued_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_updateClass_id, noDupNat_classIds_removeClass_id, totalQueued_findClass_fle, totalQueued_removeClass_frm, findClass_pk, removeClass_noDupNat_ri, updateClass_vm, c12]; done) | grind [ValidDrr, initDrr, hasNat, noDupNat, classIds, findClass, updateClass, removeClass, allPosNat, allValidClasses, totalQueued, activeMatchesNonEmpty, findClass_mem, findClass_none, findClass_isNone, totalQueued_findClass_le, allValidClasses_findClass, totalQueued_removeClass, removeClass_len, removeClass_mem, allValidClasses_removeClass, hasNat_iff, hasNat_f, hasNat_app, allPosNat_mem, allValidClasses_mem, totalQueued_append, allPosNat_append, allValidClasses_append, updateClass_len_le, updateClass_len_eq, allValidClasses_updateClass, allPosNat_cat, allValidClasses_cat, noDupNat_cat, findClass_gs, findClass_gn, removeClass_gm, removeClass_gk, removeClass_findClass_gl, allPosNat_gp, allValidClasses_gp, hasNat_mt, hasNat_app_or, totalQueued_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_updateClass_id, noDupNat_classIds_removeClass_id, totalQueued_findClass_fle, totalQueued_removeClass_frm, findClass_pk, removeClass_noDupNat_ri, updateClass_vm, c12] | (simp [ValidDrr, initDrr, hasNat, noDupNat, classIds, findClass, updateClass, removeClass, allPosNat, allValidClasses, totalQueued, activeMatchesNonEmpty, findClass_mem, findClass_none, findClass_isNone, totalQueued_findClass_le, allValidClasses_findClass, totalQueued_removeClass, removeClass_len, removeClass_mem, allValidClasses_removeClass, hasNat_iff, hasNat_f, hasNat_app, allPosNat_mem, allValidClasses_mem, totalQueued_append, allPosNat_append, allValidClasses_append, updateClass_len_le, updateClass_len_eq, allValidClasses_updateClass, allPosNat_cat, allValidClasses_cat, noDupNat_cat, findClass_gs, findClass_gn, removeClass_gm, removeClass_gk, removeClass_findClass_gl, allPosNat_gp, allValidClasses_gp, hasNat_mt, hasNat_app_or, totalQueued_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_updateClass_id, noDupNat_classIds_removeClass_id, totalQueued_findClass_fle, totalQueued_removeClass_frm, findClass_pk, removeClass_noDupNat_ri, updateClass_vm, c12]; omega))
  · grind [ValidDrr, stepDrr, hasNat, noDupNat, classIds, findClass, updateClass, removeClass, allPosNat, allValidClasses, totalQueued, activeMatchesNonEmpty, findClass_mem, findClass_none, findClass_isNone, totalQueued_findClass_le, allValidClasses_findClass, totalQueued_removeClass, removeClass_len, removeClass_mem, allValidClasses_removeClass, hasNat_iff, hasNat_f, hasNat_app, allPosNat_mem, allValidClasses_mem, totalQueued_append, allPosNat_append, allValidClasses_append, updateClass_len_le, updateClass_len_eq, allValidClasses_updateClass, allPosNat_cat, allValidClasses_cat, noDupNat_cat, findClass_gs, findClass_gn, removeClass_gm, removeClass_gk, removeClass_findClass_gl, allPosNat_gp, allValidClasses_gp, hasNat_mt, hasNat_app_or, totalQueued_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_updateClass_id, noDupNat_classIds_removeClass_id, totalQueued_findClass_fle, totalQueued_removeClass_frm, findClass_pk, removeClass_noDupNat_ri, updateClass_vm, c12]
  · exact c2 _ _ _ _ (by assumption) (by assumption) (by assumption)
  · (simp_all [hasNat, noDupNat, classIds, findClass, updateClass, removeClass, allPosNat, allValidClasses, totalQueued, activeMatchesNonEmpty, initDrr, stepDrr, runDrr, ValidDrr, drrWitnessOps, findClass_mem, findClass_none, findClass_isNone, totalQueued_findClass_le, allValidClasses_findClass, totalQueued_removeClass, removeClass_len, removeClass_mem, allValidClasses_removeClass, hasNat_iff, hasNat_f, hasNat_app, allPosNat_mem, allValidClasses_mem, totalQueued_append, allPosNat_append, allValidClasses_append, updateClass_len_le, updateClass_len_eq, allValidClasses_updateClass, allPosNat_cat, allValidClasses_cat, noDupNat_cat, findClass_gs, findClass_gn, removeClass_gm, removeClass_gk, removeClass_findClass_gl, allPosNat_gp, allValidClasses_gp, hasNat_mt, hasNat_app_or, totalQueued_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_updateClass_id, noDupNat_classIds_removeClass_id, totalQueued_findClass_fle, totalQueued_removeClass_frm, findClass_pk, removeClass_noDupNat_ri, updateClass_vm, c12]; done)
  · (simp_all [hasNat, noDupNat, classIds, findClass, updateClass, removeClass, allPosNat, allValidClasses, totalQueued, activeMatchesNonEmpty, initDrr, stepDrr, runDrr, ValidDrr, drrWitnessOps, findClass_mem, findClass_none, findClass_isNone, totalQueued_findClass_le, allValidClasses_findClass, totalQueued_removeClass, removeClass_len, removeClass_mem, allValidClasses_removeClass, hasNat_iff, hasNat_f, hasNat_app, allPosNat_mem, allValidClasses_mem, totalQueued_append, allPosNat_append, allValidClasses_append, updateClass_len_le, updateClass_len_eq, allValidClasses_updateClass, allPosNat_cat, allValidClasses_cat, noDupNat_cat, findClass_gs, findClass_gn, removeClass_gm, removeClass_gk, removeClass_findClass_gl, allPosNat_gp, allValidClasses_gp, hasNat_mt, hasNat_app_or, totalQueued_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_updateClass_id, noDupNat_classIds_removeClass_id, totalQueued_findClass_fle, totalQueued_removeClass_frm, findClass_pk, removeClass_noDupNat_ri, updateClass_vm, c12]; done)
  · exact c5 _ _ _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption)
  · (simp_all [hasNat, noDupNat, classIds, findClass, updateClass, removeClass, allPosNat, allValidClasses, totalQueued, activeMatchesNonEmpty, initDrr, stepDrr, runDrr, ValidDrr, drrWitnessOps, findClass_mem, findClass_none, findClass_isNone, totalQueued_findClass_le, allValidClasses_findClass, totalQueued_removeClass, removeClass_len, removeClass_mem, allValidClasses_removeClass, hasNat_iff, hasNat_f, hasNat_app, allPosNat_mem, allValidClasses_mem, totalQueued_append, allPosNat_append, allValidClasses_append, updateClass_len_le, updateClass_len_eq, allValidClasses_updateClass, allPosNat_cat, allValidClasses_cat, noDupNat_cat, findClass_gs, findClass_gn, removeClass_gm, removeClass_gk, removeClass_findClass_gl, allPosNat_gp, allValidClasses_gp, hasNat_mt, hasNat_app_or, totalQueued_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_updateClass_id, noDupNat_classIds_removeClass_id, totalQueued_findClass_fle, totalQueued_removeClass_frm, findClass_pk, removeClass_noDupNat_ri, updateClass_vm, c12]; done)
  · grind [ValidDrr, stepDrr, hasNat, noDupNat, classIds, findClass, updateClass, removeClass, allPosNat, allValidClasses, totalQueued, activeMatchesNonEmpty, findClass_mem, findClass_none, findClass_isNone, totalQueued_findClass_le, allValidClasses_findClass, totalQueued_removeClass, removeClass_len, removeClass_mem, allValidClasses_removeClass, hasNat_iff, hasNat_f, hasNat_app, allPosNat_mem, allValidClasses_mem, totalQueued_append, allPosNat_append, allValidClasses_append, updateClass_len_le, updateClass_len_eq, allValidClasses_updateClass, allPosNat_cat, allValidClasses_cat, noDupNat_cat, findClass_gs, findClass_gn, removeClass_gm, removeClass_gk, removeClass_findClass_gl, allPosNat_gp, allValidClasses_gp, hasNat_mt, hasNat_app_or, totalQueued_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_updateClass_id, noDupNat_classIds_removeClass_id, totalQueued_findClass_fle, totalQueued_removeClass_frm, findClass_pk, removeClass_noDupNat_ri, updateClass_vm, c12]
  · grind [ValidDrr, stepDrr, hasNat, noDupNat, classIds, findClass, updateClass, removeClass, allPosNat, allValidClasses, totalQueued, activeMatchesNonEmpty, findClass_mem, findClass_none, findClass_isNone, totalQueued_findClass_le, allValidClasses_findClass, totalQueued_removeClass, removeClass_len, removeClass_mem, allValidClasses_removeClass, hasNat_iff, hasNat_f, hasNat_app, allPosNat_mem, allValidClasses_mem, totalQueued_append, allPosNat_append, allValidClasses_append, updateClass_len_le, updateClass_len_eq, allValidClasses_updateClass, allPosNat_cat, allValidClasses_cat, noDupNat_cat, findClass_gs, findClass_gn, removeClass_gm, removeClass_gk, removeClass_findClass_gl, allPosNat_gp, allValidClasses_gp, hasNat_mt, hasNat_app_or, totalQueued_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_updateClass_id, noDupNat_classIds_removeClass_id, totalQueued_findClass_fle, totalQueued_removeClass_frm, findClass_pk, removeClass_noDupNat_ri, updateClass_vm, c12]
  · grind [ValidDrr, stepDrr, hasNat, noDupNat, classIds, findClass, updateClass, removeClass, allPosNat, allValidClasses, totalQueued, activeMatchesNonEmpty, findClass_mem, findClass_none, findClass_isNone, totalQueued_findClass_le, allValidClasses_findClass, totalQueued_removeClass, removeClass_len, removeClass_mem, allValidClasses_removeClass, hasNat_iff, hasNat_f, hasNat_app, allPosNat_mem, allValidClasses_mem, totalQueued_append, allPosNat_append, allValidClasses_append, updateClass_len_le, updateClass_len_eq, allValidClasses_updateClass, allPosNat_cat, allValidClasses_cat, noDupNat_cat, findClass_gs, findClass_gn, removeClass_gm, removeClass_gk, removeClass_findClass_gl, allPosNat_gp, allValidClasses_gp, hasNat_mt, hasNat_app_or, totalQueued_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_updateClass_id, noDupNat_classIds_removeClass_id, totalQueued_findClass_fle, totalQueued_removeClass_frm, findClass_pk, removeClass_noDupNat_ri, updateClass_vm, c12]
  · exact c10 _ _ _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption)
  · (simp_all [hasNat, noDupNat, classIds, findClass, updateClass, removeClass, allPosNat, allValidClasses, totalQueued, activeMatchesNonEmpty, initDrr, stepDrr, runDrr, ValidDrr, drrWitnessOps, findClass_mem, findClass_none, findClass_isNone, totalQueued_findClass_le, allValidClasses_findClass, totalQueued_removeClass, removeClass_len, removeClass_mem, allValidClasses_removeClass, hasNat_iff, hasNat_f, hasNat_app, allPosNat_mem, allValidClasses_mem, totalQueued_append, allPosNat_append, allValidClasses_append, updateClass_len_le, updateClass_len_eq, allValidClasses_updateClass, allPosNat_cat, allValidClasses_cat, noDupNat_cat, findClass_gs, findClass_gn, removeClass_gm, removeClass_gk, removeClass_findClass_gl, allPosNat_gp, allValidClasses_gp, hasNat_mt, hasNat_app_or, totalQueued_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_updateClass_id, noDupNat_classIds_removeClass_id, totalQueued_findClass_fle, totalQueued_removeClass_frm, findClass_pk, removeClass_noDupNat_ri, updateClass_vm, c12]; done)
  · exact c12 _ _ _ _ (by assumption)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDrr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, classIds, findClass, updateClass, removeClass, allPosNat, allValidClasses, totalQueued, activeMatchesNonEmpty, findClass_mem, findClass_none, findClass_isNone, totalQueued_findClass_le, allValidClasses_findClass, totalQueued_removeClass, removeClass_len, removeClass_mem, allValidClasses_removeClass, hasNat_iff, hasNat_f, hasNat_app, allPosNat_mem, allValidClasses_mem, totalQueued_append, allPosNat_append, allValidClasses_append, updateClass_len_le, updateClass_len_eq, allValidClasses_updateClass, allPosNat_cat, allValidClasses_cat, noDupNat_cat, findClass_gs, findClass_gn, removeClass_gm, removeClass_gk, removeClass_findClass_gl, allPosNat_gp, allValidClasses_gp, hasNat_mt, hasNat_app_or, totalQueued_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_updateClass_id, noDupNat_classIds_removeClass_id, totalQueued_findClass_fle, totalQueued_removeClass_frm, findClass_pk, removeClass_noDupNat_ri, updateClass_vm, c12])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDrr]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, classIds, findClass, updateClass, removeClass, allPosNat, allValidClasses, totalQueued, activeMatchesNonEmpty, findClass_mem, findClass_none, findClass_isNone, totalQueued_findClass_le, allValidClasses_findClass, totalQueued_removeClass, removeClass_len, removeClass_mem, allValidClasses_removeClass, hasNat_iff, hasNat_f, hasNat_app, allPosNat_mem, allValidClasses_mem, totalQueued_append, allPosNat_append, allValidClasses_append, updateClass_len_le, updateClass_len_eq, allValidClasses_updateClass, allPosNat_cat, allValidClasses_cat, noDupNat_cat, findClass_gs, findClass_gn, removeClass_gm, removeClass_gk, removeClass_findClass_gl, allPosNat_gp, allValidClasses_gp, hasNat_mt, hasNat_app_or, totalQueued_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_updateClass_id, noDupNat_classIds_removeClass_id, totalQueued_findClass_fle, totalQueued_removeClass_frm, findClass_pk, removeClass_noDupNat_ri, updateClass_vm, c12]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDrr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, classIds, findClass, updateClass, removeClass, allPosNat, allValidClasses, totalQueued, activeMatchesNonEmpty, findClass_mem, findClass_none, findClass_isNone, totalQueued_findClass_le, allValidClasses_findClass, totalQueued_removeClass, removeClass_len, removeClass_mem, allValidClasses_removeClass, hasNat_iff, hasNat_f, hasNat_app, allPosNat_mem, allValidClasses_mem, totalQueued_append, allPosNat_append, allValidClasses_append, updateClass_len_le, updateClass_len_eq, allValidClasses_updateClass, allPosNat_cat, allValidClasses_cat, noDupNat_cat, findClass_gs, findClass_gn, removeClass_gm, removeClass_gk, removeClass_findClass_gl, allPosNat_gp, allValidClasses_gp, hasNat_mt, hasNat_app_or, totalQueued_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_updateClass_id, noDupNat_classIds_removeClass_id, totalQueued_findClass_fle, totalQueued_removeClass_frm, findClass_pk, removeClass_noDupNat_ri, updateClass_vm, c12])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDrr]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, classIds, findClass, updateClass, removeClass, allPosNat, allValidClasses, totalQueued, activeMatchesNonEmpty, findClass_mem, findClass_none, findClass_isNone, totalQueued_findClass_le, allValidClasses_findClass, totalQueued_removeClass, removeClass_len, removeClass_mem, allValidClasses_removeClass, hasNat_iff, hasNat_f, hasNat_app, allPosNat_mem, allValidClasses_mem, totalQueued_append, allPosNat_append, allValidClasses_append, updateClass_len_le, updateClass_len_eq, allValidClasses_updateClass, allPosNat_cat, allValidClasses_cat, noDupNat_cat, findClass_gs, findClass_gn, removeClass_gm, removeClass_gk, removeClass_findClass_gl, allPosNat_gp, allValidClasses_gp, hasNat_mt, hasNat_app_or, totalQueued_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_updateClass_id, noDupNat_classIds_removeClass_id, totalQueued_findClass_fle, totalQueued_removeClass_frm, findClass_pk, removeClass_noDupNat_ri, updateClass_vm, c12]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDrr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, classIds, findClass, updateClass, removeClass, allPosNat, allValidClasses, totalQueued, activeMatchesNonEmpty, findClass_mem, findClass_none, findClass_isNone, totalQueued_findClass_le, allValidClasses_findClass, totalQueued_removeClass, removeClass_len, removeClass_mem, allValidClasses_removeClass, hasNat_iff, hasNat_f, hasNat_app, allPosNat_mem, allValidClasses_mem, totalQueued_append, allPosNat_append, allValidClasses_append, updateClass_len_le, updateClass_len_eq, allValidClasses_updateClass, allPosNat_cat, allValidClasses_cat, noDupNat_cat, findClass_gs, findClass_gn, removeClass_gm, removeClass_gk, removeClass_findClass_gl, allPosNat_gp, allValidClasses_gp, hasNat_mt, hasNat_app_or, totalQueued_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_updateClass_id, noDupNat_classIds_removeClass_id, totalQueued_findClass_fle, totalQueued_removeClass_frm, findClass_pk, removeClass_noDupNat_ri, updateClass_vm, c12])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDrr]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, classIds, findClass, updateClass, removeClass, allPosNat, allValidClasses, totalQueued, activeMatchesNonEmpty, findClass_mem, findClass_none, findClass_isNone, totalQueued_findClass_le, allValidClasses_findClass, totalQueued_removeClass, removeClass_len, removeClass_mem, allValidClasses_removeClass, hasNat_iff, hasNat_f, hasNat_app, allPosNat_mem, allValidClasses_mem, totalQueued_append, allPosNat_append, allValidClasses_append, updateClass_len_le, updateClass_len_eq, allValidClasses_updateClass, allPosNat_cat, allValidClasses_cat, noDupNat_cat, findClass_gs, findClass_gn, removeClass_gm, removeClass_gk, removeClass_findClass_gl, allPosNat_gp, allValidClasses_gp, hasNat_mt, hasNat_app_or, totalQueued_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_updateClass_id, noDupNat_classIds_removeClass_id, totalQueued_findClass_fle, totalQueued_removeClass_frm, findClass_pk, removeClass_noDupNat_ri, updateClass_vm, c12]))
  · (with_reducible apply run_ok; first | (simp [ValidDrr, initDrr, hasNat, noDupNat, classIds, findClass, updateClass, removeClass, allPosNat, allValidClasses, totalQueued, activeMatchesNonEmpty, findClass_mem, findClass_none, findClass_isNone, totalQueued_findClass_le, allValidClasses_findClass, totalQueued_removeClass, removeClass_len, removeClass_mem, allValidClasses_removeClass, hasNat_iff, hasNat_f, hasNat_app, allPosNat_mem, allValidClasses_mem, totalQueued_append, allPosNat_append, allValidClasses_append, updateClass_len_le, updateClass_len_eq, allValidClasses_updateClass, allPosNat_cat, allValidClasses_cat, noDupNat_cat, findClass_gs, findClass_gn, removeClass_gm, removeClass_gk, removeClass_findClass_gl, allPosNat_gp, allValidClasses_gp, hasNat_mt, hasNat_app_or, totalQueued_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_updateClass_id, noDupNat_classIds_removeClass_id, totalQueued_findClass_fle, totalQueued_removeClass_frm, findClass_pk, removeClass_noDupNat_ri, updateClass_vm, c12]; done) | grind [ValidDrr, initDrr, hasNat, noDupNat, classIds, findClass, updateClass, removeClass, allPosNat, allValidClasses, totalQueued, activeMatchesNonEmpty, findClass_mem, findClass_none, findClass_isNone, totalQueued_findClass_le, allValidClasses_findClass, totalQueued_removeClass, removeClass_len, removeClass_mem, allValidClasses_removeClass, hasNat_iff, hasNat_f, hasNat_app, allPosNat_mem, allValidClasses_mem, totalQueued_append, allPosNat_append, allValidClasses_append, updateClass_len_le, updateClass_len_eq, allValidClasses_updateClass, allPosNat_cat, allValidClasses_cat, noDupNat_cat, findClass_gs, findClass_gn, removeClass_gm, removeClass_gk, removeClass_findClass_gl, allPosNat_gp, allValidClasses_gp, hasNat_mt, hasNat_app_or, totalQueued_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_updateClass_id, noDupNat_classIds_removeClass_id, totalQueued_findClass_fle, totalQueued_removeClass_frm, findClass_pk, removeClass_noDupNat_ri, updateClass_vm, c12] | (simp [ValidDrr, initDrr, hasNat, noDupNat, classIds, findClass, updateClass, removeClass, allPosNat, allValidClasses, totalQueued, activeMatchesNonEmpty, findClass_mem, findClass_none, findClass_isNone, totalQueued_findClass_le, allValidClasses_findClass, totalQueued_removeClass, removeClass_len, removeClass_mem, allValidClasses_removeClass, hasNat_iff, hasNat_f, hasNat_app, allPosNat_mem, allValidClasses_mem, totalQueued_append, allPosNat_append, allValidClasses_append, updateClass_len_le, updateClass_len_eq, allValidClasses_updateClass, allPosNat_cat, allValidClasses_cat, noDupNat_cat, findClass_gs, findClass_gn, removeClass_gm, removeClass_gk, removeClass_findClass_gl, allPosNat_gp, allValidClasses_gp, hasNat_mt, hasNat_app_or, totalQueued_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_updateClass_id, noDupNat_classIds_removeClass_id, totalQueued_findClass_fle, totalQueued_removeClass_frm, findClass_pk, removeClass_noDupNat_ri, updateClass_vm, c12]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
