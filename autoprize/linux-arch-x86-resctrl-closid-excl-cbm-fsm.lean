/-
  AutoPrize (autoprize.org), problem linux-arch-x86-resctrl-closid-excl-cbm-fsm
  Accepted 2026-12-31, proof id 60082, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findGroup_mem (k : Nat) (l : List RdtGroup) (e : RdtGroup) (h : findGroup k l = some e) : e ∈ l ∧ e.closid = k := by
  induction l <;> first | grind [findGroup] | grind (splits := 20) [findGroup, Option.isSome]
theorem findGroup_none (k : Nat) (l : List RdtGroup) (h : findGroup k l = none) : ∀ e ∈ l, e.closid ≠ k := by
  induction l <;> first | grind [findGroup] | grind (splits := 20) [findGroup, Option.isSome]
theorem findGroup_isNone (k : Nat) (l : List RdtGroup) (h : (findGroup k l).isSome = false) : findGroup k l = none := by
  induction l <;> first | grind [findGroup, Option.isSome] | grind (splits := 20) [findGroup, Option.isSome, Option.isSome]
theorem removeGroup_mem (k : Nat) (l : List RdtGroup) (x : RdtGroup) (h : x ∈ removeGroup k l) : x ∈ l := by
  induction l <;> first | grind [removeGroup] | grind (splits := 20) [removeGroup, Option.isSome]
theorem setGroupCbm_len_le (cid cbm : Nat) (l : List RdtGroup) : (setGroupCbm cid cbm l).length ≤ l.length := by
  induction l <;> first | grind [setGroupCbm] | grind (splits := 20) [setGroupCbm, Option.isSome]
theorem setGroupCbm_len_eq (cid cbm : Nat) (l : List RdtGroup) : (setGroupCbm cid cbm l).length = l.length := by
  induction l <;> first | grind [setGroupCbm] | grind (splits := 20) [setGroupCbm, Option.isSome]
theorem findGroup_gs (cid : Nat) (l : List RdtGroup) (x : RdtGroup) (h : findGroup cid l = some x) : x ∈ l ∧ (x.closid == cid) := by
  induction l <;> first | grind [findGroup] | grind (splits := 20) [findGroup, Option.isSome]
theorem findGroup_gn (cid : Nat) (l : List RdtGroup) (h : findGroup cid l = none) : ∀ x ∈ l, ¬(x.closid == cid) := by
  induction l <;> first | grind [findGroup] | grind (splits := 20) [findGroup, Option.isSome]
theorem removeGroup_gm (cid : Nat) (l : List RdtGroup) (x : RdtGroup) (h : x ∈ removeGroup cid l) : x ∈ l := by
  induction l <;> first | grind [removeGroup] | grind (splits := 20) [removeGroup, Option.isSome]
theorem removeGroup_gi (cid : Nat) (l : List RdtGroup) (x : RdtGroup) : x ∈ removeGroup cid l ↔ x ∈ l ∧ ¬(x.closid == cid) := by
  induction l <;> first | grind [removeGroup] | grind (splits := 20) [removeGroup, Option.isSome]
theorem allDisjointCbm_ga (m : Nat) (l : List RdtGroup) : allDisjointCbm m l = true ↔ ∀ x ∈ l, (((m &&& x.cbm) == 0)) := by
  induction l <;> first | grind [allDisjointCbm] | grind (splits := 20) [allDisjointCbm, Option.isSome]
theorem allExclDisjointCbm_ga (m : Nat) (l : List RdtGroup) : allExclDisjointCbm m l = true ↔ ∀ x ∈ l, ((!x.exclusive || (m &&& x.cbm) == 0)) := by
  induction l <;> first | grind [allExclDisjointCbm] | grind (splits := 20) [allExclDisjointCbm, Option.isSome]
theorem AllGroupsValid_gp (nc fm rcbm : Nat) (l : List RdtGroup) : AllGroupsValid nc fm rcbm l ↔ ∀ x ∈ l, (0 < x.closid ∧ x.closid < nc ∧ 0 < x.cbm ∧ MaskSubset x.cbm fm ∧ (x.exclusive = true → (x.cbm &&& rcbm) = 0)) := by
  induction l <;> first | grind [AllGroupsValid] | grind (splits := 20) [AllGroupsValid, Option.isSome]
theorem UniqueClosids_n_hh (l : List RdtGroup) : (UniqueClosids l) ↔ (l.map (·.closid)).Nodup := by
  induction l with
  | nil => simp [UniqueClosids]
  | cons a0 t ih => simp only [UniqueClosids, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem UniqueClosids_ap_id (a : RdtGroup) (l : List RdtGroup) (h : UniqueClosids l) (h2 : ∀ x ∈ l, x.closid ≠ a.closid) : UniqueClosids (l ++ [a]) := by
  rw [UniqueClosids_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeGroup_closid_s_hh (cid : Nat) (l : List RdtGroup) : ((removeGroup cid l).map (·.closid)).Sublist (l.map (·.closid)) := by
  induction l with
  | nil => simp [removeGroup]
  | cons a0 t ih =>
    simp only [removeGroup, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem UniqueClosids_removeGroup_id (cid : Nat) (l : List RdtGroup) (h : UniqueClosids l) : UniqueClosids (removeGroup cid l) := by
  rw [UniqueClosids_n_hh] at h ⊢; exact h.sublist (removeGroup_closid_s_hh cid l)
theorem setGroupCbm_closid_s_hh (cid cbm : Nat) (l : List RdtGroup) : ((setGroupCbm cid cbm l).map (·.closid)).Sublist (l.map (·.closid)) := by
  induction l with
  | nil => simp [setGroupCbm]
  | cons a0 t ih =>
    simp only [setGroupCbm, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem UniqueClosids_setGroupCbm_id (cid cbm : Nat) (l : List RdtGroup) (h : UniqueClosids l) : UniqueClosids (setGroupCbm cid cbm l) := by
  rw [UniqueClosids_n_hh] at h ⊢; exact h.sublist (setGroupCbm_closid_s_hh cid cbm l)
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
theorem UniqueClosids_RdtGroup_closid_uq_hh (l : List RdtGroup) (hn : UniqueClosids l) (x y : RdtGroup) (hx : x ∈ l) (hy : y ∈ l) (e : x.closid = y.closid) : x = y := by
  rw [UniqueClosids_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem setGroupCbm_yw (cid0 cbm0 : Nat) (l : List RdtGroup) (x : RdtGroup) (h : x ∈ setGroupCbm cid0 cbm0 l) : x ∈ l ∨ ∃ y ∈ l, y.closid = cid0 ∧ x = (fun w1 : RdtGroup => { w1 with cbm := cbm0 }) y := by
  induction l with
  | nil => simp [setGroupCbm] at h
  | cons a0 t ih => simp only [setGroupCbm] at h; grind
theorem setGroupCbm_yz_hh (cid0 cbm0 : Nat) (l : List RdtGroup) (h : ∀ y ∈ l, y.closid ≠ cid0) : setGroupCbm cid0 cbm0 l = l := by
  induction l with
  | nil => simp [setGroupCbm]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [setGroupCbm, *]
theorem setGroupCbm_closid_yk_hh (cid0 cbm0 : Nat) (l : List RdtGroup) (hf : ∀ y, ((fun w1 : RdtGroup => { w1 with cbm := cbm0 }) y).closid = y.closid) (hn : (l.map (·.closid)).Nodup) (x : RdtGroup) (h : x ∈ setGroupCbm cid0 cbm0 l) : (x ∈ l ∧ x.closid ≠ cid0) ∨ ∃ y ∈ l, y.closid = cid0 ∧ x = (fun w1 : RdtGroup => { w1 with cbm := cbm0 }) y := by
  induction l with
  | nil => simp [setGroupCbm] at h
  | cons a0 t ih => have hz := setGroupCbm_yz_hh cid0 cbm0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [setGroupCbm] at h; grind
theorem setGroupCbm_findGroup_fs (cid0 cbm0 : Nat) (l : List RdtGroup) (hf : ∀ y, ((fun w1 : RdtGroup => { w1 with cbm := cbm0 }) y).closid = y.closid) : findGroup cid0 (setGroupCbm cid0 cbm0 l) = (findGroup cid0 l).map (fun w1 : RdtGroup => { w1 with cbm := cbm0 }) := by
  induction l with
  | nil => simp [setGroupCbm, findGroup]
  | cons a0 t ih => by_cases c : a0.closid = cid0 <;> simp [setGroupCbm, findGroup, c, hf, ih]
theorem setGroupCbm_findGroup_fo (cid0 cbm0 : Nat) (l : List RdtGroup) (j : Nat) (hf : ∀ y, ((fun w1 : RdtGroup => { w1 with cbm := cbm0 }) y).closid = y.closid) (hj : j ≠ cid0) : findGroup j (setGroupCbm cid0 cbm0 l) = findGroup j l := by
  induction l with
  | nil => simp [setGroupCbm, findGroup]
  | cons a0 t ih => by_cases c : a0.closid = cid0 <;> by_cases c2 : a0.closid = j <;> first | (simp [setGroupCbm, findGroup, c, c2, hf, ih]; done) | (simp [setGroupCbm, findGroup, c, c2, hf, ih] <;> simp_all; done) | grind [setGroupCbm, findGroup]
theorem setGroupCbm_UniqueClosids_yi_hh (cid0 cbm0 : Nat) (l : List RdtGroup) (y : RdtGroup) (hn : UniqueClosids l) (h : y ∈ l) : (y ∈ setGroupCbm cid0 cbm0 l ∧ y.closid ≠ cid0) ∨ ((fun w1 : RdtGroup => { w1 with cbm := cbm0 }) y ∈ setGroupCbm cid0 cbm0 l ∧ y.closid = cid0) := by
  rw [UniqueClosids_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := setGroupCbm_yz_hh cid0 cbm0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.closid = cid0
      · exact Or.inr ⟨by simp [setGroupCbm, c], c⟩
      · exact Or.inl ⟨by simp [setGroupCbm, c], c⟩
    · by_cases c : a0.closid = cid0
      · have e : y.closid ≠ cid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [setGroupCbm, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [setGroupCbm, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [setGroupCbm, c, q.1], q.2⟩
grind_pattern setGroupCbm_UniqueClosids_yi_hh => setGroupCbm cid0 cbm0 l, y ∈ l
theorem setGroupCbm_UniqueClosids_ye_hh (cid0 cbm0 : Nat) (l : List RdtGroup) (e x : RdtGroup) (hf : ∀ y, ((fun w1 : RdtGroup => { w1 with cbm := cbm0 }) y).closid = y.closid) (hn : UniqueClosids l) (hm : e ∈ l) (hk : e.closid = cid0) (h : x ∈ setGroupCbm cid0 cbm0 l) : (x ∈ l ∧ x.closid ≠ cid0) ∨ x = (fun w1 : RdtGroup => { w1 with cbm := cbm0 }) e := by
  have q := hn; rw [UniqueClosids_n_hh] at q
  rcases setGroupCbm_closid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, UniqueClosids_RdtGroup_closid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern setGroupCbm_UniqueClosids_ye_hh => x ∈ setGroupCbm cid0 cbm0 l, e ∈ l
theorem setGroupCbm_UniqueClosids_yk (cid0 cbm0 : Nat) (l : List RdtGroup) (hf : ∀ y, ((fun w1 : RdtGroup => { w1 with cbm := cbm0 }) y).closid = y.closid) (hn : UniqueClosids l) (x : RdtGroup) (h : x ∈ setGroupCbm cid0 cbm0 l) : (x ∈ l ∧ x.closid ≠ cid0) ∨ ∃ y ∈ l, y.closid = cid0 ∧ x = (fun w1 : RdtGroup => { w1 with cbm := cbm0 }) y := by
  rw [UniqueClosids_n_hh] at hn; exact setGroupCbm_closid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findGroup_pk_hh (cid0 : Nat) (l : List RdtGroup) (e : RdtGroup) (h : findGroup cid0 l = some e) : e ∈ l ∧ (e.closid == cid0) := by
  induction l generalizing e with
  | nil => simp [findGroup] at h
  | cons a0 t ih => first | grind [findGroup] | (simp only [findGroup] at h; (repeat' split at h) <;> grind)
grind_pattern findGroup_pk_hh => findGroup cid0 l, some e
theorem findGroup_pk (cid0 : Nat) (l : List RdtGroup) (e : RdtGroup) (h : findGroup cid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findGroup] at h
  | cons a0 t ih => first | grind [findGroup] | (simp only [findGroup] at h; (repeat' split at h) <;> grind)
theorem removeGroup_rz_hh (cid0 : Nat) (l : List RdtGroup) (h : ∀ y ∈ l, y.closid ≠ cid0) : removeGroup cid0 l = l := by
  induction l with
  | nil => simp [removeGroup]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeGroup, *]
theorem removeGroup_rk_hh (cid0 : Nat) (l : List RdtGroup) (hn : (l.map (·.closid)).Nodup) (x : RdtGroup) : x ∈ removeGroup cid0 l ↔ x ∈ l ∧ x.closid ≠ cid0 := by
  induction l with
  | nil => simp [removeGroup]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeGroup_rz_hh cid0 t; have hm : ∀ y ∈ t, y.closid ≠ a0.closid := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.closid = cid0
    · have w := hz (by rw [← c]; exact hm); simp [removeGroup, c, w]; grind
    · simp [removeGroup, c, i]; grind
theorem List_length_removeGroup_rm_hh  (cid0 : Nat) (l : List RdtGroup) (e : RdtGroup) (hn : (l.map (·.closid)).Nodup) (hm : e ∈ l) (hk : e.closid = cid0) : List.length  (removeGroup cid0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeGroup_rz_hh cid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeGroup, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.closid = cid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeGroup, List.length_cons, c] at *; omega
theorem removeGroup_UniqueClosids_ri (cid0 : Nat) (l : List RdtGroup) (hn : UniqueClosids l) (x : RdtGroup) (h : x ∈ removeGroup cid0 l) : x ∈ l ∧ x.closid ≠ cid0 := by
  rw [UniqueClosids_n_hh] at hn; exact (removeGroup_rk_hh _ l hn x).1 h
theorem List_length_removeGroup_UniqueClosids_rp_hh  (cid0 : Nat) (l : List RdtGroup) (e : RdtGroup) (hn : UniqueClosids l) (hm : e ∈ l) (hk : e.closid = cid0) : List.length  (removeGroup cid0 l) + List.length  [e] = List.length  l := by
  rw [UniqueClosids_n_hh] at hn; exact List_length_removeGroup_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeGroup_UniqueClosids_rp_hh => List.length  (removeGroup cid0 l), e ∈ l
--auto
theorem av (nc fm r : Nat) (l : List RdtGroup) : AllGroupsValid nc fm r l ↔ ∀ g ∈ l, 0 < g.closid ∧ g.closid < nc ∧ 0 < g.cbm ∧ MaskSubset g.cbm fm ∧ (g.exclusive = true → (g.cbm &&& r) = 0) := by
  induction l with
  | nil => simp [AllGroupsValid]
  | cons a t ih => simp only [AllGroupsValid, List.mem_cons, forall_eq_or_imp, ih]; simp only [and_assoc]
theorem d1 (m : Nat) (l : List RdtGroup) (h : allDisjointCbm m l = true) : ∀ g ∈ l, m &&& g.cbm = 0 := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [allDisjointCbm, Bool.and_eq_true, beq_iff_eq] at h; intro g hg; rcases List.mem_cons.1 hg with q | q
                   · subst q; exact h.1
                   · exact ih h.2 g q
theorem d2 (m : Nat) (l : List RdtGroup) (h : allExclDisjointCbm m l = true) : ∀ g ∈ l, g.exclusive = true → m &&& g.cbm = 0 := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [allExclDisjointCbm, Bool.and_eq_true] at h; intro g hg he; rcases List.mem_cons.1 hg with q | q
                   · subst q; simpa [he] using h.1
                   · exact ih h.2 g q he
theorem rm (k : Nat) (l : List RdtGroup) (x : RdtGroup) : x ∈ removeGroup k l ↔ x ∈ l ∧ x.closid ≠ k := by
  induction l with
  | nil => simp [removeGroup]
  | cons a t ih => simp only [removeGroup]; split
                   · rename_i c; simp at c; rw [ih, List.mem_cons]; constructor
                     · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
                     · rintro ⟨h1, h2⟩; rcases h1 with g | g
                       · subst g; exact absurd c h2
                       · exact ⟨g, h2⟩
                   · rename_i c; simp at c; rw [List.mem_cons, ih, List.mem_cons]; constructor
                     · rintro (g | g)
                       · subst g; exact ⟨Or.inl rfl, c⟩
                       · exact ⟨Or.inr g.1, g.2⟩
                     · rintro ⟨g | g, h2⟩
                       · exact Or.inl g
                       · exact Or.inr ⟨g, h2⟩
theorem st (k c : Nat) (l : List RdtGroup) (g : RdtGroup) (h : findGroup k l = some g) (x : RdtGroup) (hx : x ∈ setGroupCbm k c l) : x = { g with cbm := c } ∨ x ∈ l := by
  induction l with
  | nil => simp [findGroup] at h
  | cons a t ih => simp only [findGroup] at h; simp only [setGroupCbm] at hx; split at h
                   · rename_i e; rw [if_pos e] at hx; cases h; rcases List.mem_cons.1 hx with q | q
                     · exact Or.inl q
                     · simp [q]
                   · rename_i e; rw [if_neg e] at hx; rcases List.mem_cons.1 hx with q | q
                     · simp [q]
                     · rcases ih h q with z | z <;> simp [z]
theorem fm (k : Nat) (l : List RdtGroup) (g : RdtGroup) (h : findGroup k l = some g) : g ∈ l := by
  induction l with
  | nil => simp [findGroup] at h
  | cons a t ih => simp only [findGroup] at h; split at h
                   · cases h; simp
                   · simp [ih h]
theorem ep (k c : Nat) (l : List RdtGroup) (g : RdtGroup) (hu : UniqueClosids l) (hp : ExclPairwiseDisjoint l) (h : findGroup k l = some g) (hd : ∀ y ∈ l, y.closid ≠ k → (g.exclusive = true ∨ y.exclusive = true) → c &&& y.cbm = 0) : ExclPairwiseDisjoint (setGroupCbm k c l) := by
  induction l with
  | nil => simp [findGroup] at h
  | cons a t ih =>
    simp only [UniqueClosids] at hu; simp only [ExclPairwiseDisjoint] at hp; simp only [findGroup] at h; simp only [setGroupCbm]; split at h
    · rename_i e; rw [if_pos e]; cases h; simp at e; simp only [ExclPairwiseDisjoint]; exact ⟨fun y hy z => hd y (by simp [hy]) (fun q => hu.1 y hy (by rw [e, q])) z, hp.2⟩
    · rename_i e; rw [if_neg e]; simp at e; simp only [ExclPairwiseDisjoint]; refine ⟨fun y hy z => ?_, ih hu.2 hp.2 h (fun y hy => hd y (by simp [hy]))⟩
      rcases st _ _ _ _ h y hy with q | q
      · subst q; rw [Nat.and_comm]; exact hd a (by simp) e z.symm
      · exact hp.1 y q z
theorem er (k : Nat) (l : List RdtGroup) (hp : ExclPairwiseDisjoint l) : ExclPairwiseDisjoint (removeGroup k l) := by
  induction l with
  | nil => exact hp
  | cons a t ih => simp only [ExclPairwiseDisjoint] at hp; simp only [removeGroup]; split
                   · exact ih hp.2
                   · simp only [ExclPairwiseDisjoint]; exact ⟨fun y hy => hp.1 y ((rm _ _ _).1 hy).1, ih hp.2⟩
--nohint av
--nohint d1
--nohint d2
--nohint rm
--nohint st
--nohint fm
--nohint ep
--nohint er

set_option maxHeartbeats 0 in
theorem step_ok (s : ResctrlState) (op : ResctrlOp) (h : ValidResctrl s) : ValidResctrl (stepResctrl s op) := by
  simp only [ValidResctrl] at h
  cases op <;> (try simp only [stepResctrl]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidResctrl]); (repeat' apply And.intro)))
  · omega
  · omega
  · omega
  · grind [MaskSubset, findGroup, allDisjointCbm, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_gs, findGroup_gn, allDisjointCbm_ga, findGroup_pk]
  · grind [MaskSubset, findGroup, allDisjointCbm, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_gs, findGroup_gn, allDisjointCbm_ga, findGroup_pk]
  · grind [MaskSubset, findGroup, allDisjointCbm, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_gs, findGroup_gn, allDisjointCbm_ga, findGroup_pk]
  · grind [MaskSubset, findGroup, allDisjointCbm, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_gs, findGroup_gn, allDisjointCbm_ga, findGroup_pk]
  · grind [MaskSubset, findGroup, allDisjointCbm, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_gs, findGroup_gn, allDisjointCbm_ga, findGroup_pk]
  · grind [MaskSubset, findGroup, allDisjointCbm, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_gs, findGroup_gn, allDisjointCbm_ga, findGroup_pk]
  · grind [MaskSubset, findGroup, allDisjointCbm, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_gs, findGroup_gn, allDisjointCbm_ga, findGroup_pk]
  · grind [MaskSubset, findGroup, allDisjointCbm, AllGroupsValid, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_gs, findGroup_gn, allDisjointCbm_ga, findGroup_pk]
  · (simp_all [Option.isSome] <;> grind [MaskSubset, findGroup, allDisjointCbm, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_gs, findGroup_gn, allDisjointCbm_ga, setGroupCbm_findGroup_fs, setGroupCbm_findGroup_fo, findGroup_pk])
  · grind [MaskSubset, findGroup, allDisjointCbm, UniqueClosids, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_gs, findGroup_gn, allDisjointCbm_ga, UniqueClosids_ap_id, findGroup_pk]
  · grind [MaskSubset, findGroup, allDisjointCbm, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_gs, findGroup_gn, allDisjointCbm_ga, findGroup_pk]
  · grind [MaskSubset, findGroup, allDisjointCbm, ExclPairwiseDisjoint, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_gs, findGroup_gn, allDisjointCbm_ga, findGroup_pk]
  · grind [MaskSubset, findGroup, allDisjointCbm, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_gs, findGroup_gn, allDisjointCbm_ga, findGroup_pk]
  · omega
  · omega
  · omega
  · grind [MaskSubset, findGroup, allExclDisjointCbm, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_gs, findGroup_gn, allExclDisjointCbm_ga, findGroup_pk]
  · grind [MaskSubset, findGroup, allExclDisjointCbm, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_gs, findGroup_gn, allExclDisjointCbm_ga, findGroup_pk]
  · grind [MaskSubset, findGroup, allExclDisjointCbm, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_gs, findGroup_gn, allExclDisjointCbm_ga, findGroup_pk]
  · grind [MaskSubset, findGroup, allExclDisjointCbm, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_gs, findGroup_gn, allExclDisjointCbm_ga, findGroup_pk]
  · grind [MaskSubset, findGroup, allExclDisjointCbm, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_gs, findGroup_gn, allExclDisjointCbm_ga, findGroup_pk]
  · grind [MaskSubset, findGroup, allExclDisjointCbm, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_gs, findGroup_gn, allExclDisjointCbm_ga, findGroup_pk]
  · grind [MaskSubset, findGroup, allExclDisjointCbm, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_gs, findGroup_gn, allExclDisjointCbm_ga, findGroup_pk]
  · grind [MaskSubset, findGroup, allExclDisjointCbm, AllGroupsValid, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_gs, findGroup_gn, allExclDisjointCbm_ga, findGroup_pk]
  · (simp_all [Option.isSome] <;> grind [MaskSubset, findGroup, allExclDisjointCbm, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_gs, findGroup_gn, allExclDisjointCbm_ga, setGroupCbm_findGroup_fs, setGroupCbm_findGroup_fo, findGroup_pk])
  · grind [MaskSubset, findGroup, allExclDisjointCbm, UniqueClosids, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_gs, findGroup_gn, allExclDisjointCbm_ga, UniqueClosids_ap_id, findGroup_pk]
  · grind [MaskSubset, findGroup, allExclDisjointCbm, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_gs, findGroup_gn, allExclDisjointCbm_ga, findGroup_pk]
  · grind [MaskSubset, findGroup, allExclDisjointCbm, ExclPairwiseDisjoint, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_gs, findGroup_gn, allExclDisjointCbm_ga, findGroup_pk]
  · grind [MaskSubset, findGroup, allExclDisjointCbm, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_gs, findGroup_gn, allExclDisjointCbm_ga, findGroup_pk]
  · omega
  · omega
  · grind [MaskSubset, allExclDisjointCbm, allExclDisjointCbm_ga]
  · grind [MaskSubset, allExclDisjointCbm, allExclDisjointCbm_ga]
  · omega
  · grind [MaskSubset, allExclDisjointCbm, AllGroupsValid, allExclDisjointCbm_ga, AllGroupsValid_gp]
  · grind [MaskSubset, allExclDisjointCbm, UniqueClosids, allExclDisjointCbm_ga, UniqueClosids_ap_id]
  · grind [MaskSubset, allExclDisjointCbm, ExclPairwiseDisjoint, allExclDisjointCbm_ga]
  · omega
  · omega
  · omega
  · omega
  · grind [MaskSubset, findGroup, removeGroup, allDisjointCbm, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, allDisjointCbm_ga, findGroup_pk]
  · grind [MaskSubset, findGroup, removeGroup, setGroupCbm, allDisjointCbm, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, setGroupCbm_len_le, setGroupCbm_len_eq, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, allDisjointCbm_ga, setGroupCbm_yw, setGroupCbm_findGroup_fs, setGroupCbm_findGroup_fo, findGroup_pk]
  · rename_i a nz _ g e x d; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at a d; have v := (av _ _ _ _).1 h.2.2.2.2.2.1
    rw [av]; intro y hy; rcases st _ _ _ _ e y hy with q | q
    · subst q; have w := v g (fm _ _ _ e); exact ⟨w.1, w.2.1, a.1, a.2, fun _ => d.1⟩
    · exact v y q
  · grind [MaskSubset, findGroup, removeGroup, setGroupCbm, allDisjointCbm, UniqueClosids, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, setGroupCbm_len_le, setGroupCbm_len_eq, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, allDisjointCbm_ga, UniqueClosids_ap_id, UniqueClosids_removeGroup_id, UniqueClosids_setGroupCbm_id, setGroupCbm_yw, setGroupCbm_findGroup_fs, setGroupCbm_findGroup_fo, setGroupCbm_UniqueClosids_yk, findGroup_pk, removeGroup_UniqueClosids_ri]
  · rename_i a nz _ g e x d; simp only [Bool.and_eq_true] at d; exact ep _ _ _ _ h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 e (fun y hy hk _ => d1 _ _ d.2 y ((rm _ _ _).2 ⟨hy, hk⟩))
  · grind [MaskSubset, findGroup, removeGroup, setGroupCbm, allDisjointCbm, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, setGroupCbm_len_le, setGroupCbm_len_eq, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, allDisjointCbm_ga, setGroupCbm_yw, setGroupCbm_findGroup_fs, setGroupCbm_findGroup_fo, findGroup_pk]
  · omega
  · omega
  · omega
  · grind [MaskSubset, findGroup, removeGroup, allExclDisjointCbm, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, allExclDisjointCbm_ga, findGroup_pk]
  · grind [MaskSubset, findGroup, removeGroup, setGroupCbm, allExclDisjointCbm, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, setGroupCbm_len_le, setGroupCbm_len_eq, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, allExclDisjointCbm_ga, setGroupCbm_yw, setGroupCbm_findGroup_fs, setGroupCbm_findGroup_fo, findGroup_pk]
  · rename_i a nz _ g e x d; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at a; have v := (av _ _ _ _).1 h.2.2.2.2.2.1
    rw [av]; intro y hy; rcases st _ _ _ _ e y hy with q | q
    · subst q; have w := v g (fm _ _ _ e); exact ⟨w.1, w.2.1, a.1, a.2, fun z => absurd z x⟩
    · exact v y q
  · grind [MaskSubset, findGroup, removeGroup, setGroupCbm, allExclDisjointCbm, UniqueClosids, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, setGroupCbm_len_le, setGroupCbm_len_eq, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, allExclDisjointCbm_ga, UniqueClosids_ap_id, UniqueClosids_removeGroup_id, UniqueClosids_setGroupCbm_id, setGroupCbm_yw, setGroupCbm_findGroup_fs, setGroupCbm_findGroup_fo, setGroupCbm_UniqueClosids_yk, findGroup_pk, removeGroup_UniqueClosids_ri]
  · rename_i a nz _ g e x d; exact ep _ _ _ _ h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 e (fun y hy hk z => d2 _ _ d y ((rm _ _ _).2 ⟨hy, hk⟩) (z.resolve_left x))
  · grind [MaskSubset, findGroup, removeGroup, setGroupCbm, allExclDisjointCbm, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, setGroupCbm_len_le, setGroupCbm_len_eq, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, allExclDisjointCbm_ga, setGroupCbm_yw, setGroupCbm_findGroup_fs, setGroupCbm_findGroup_fo, findGroup_pk]
  · omega
  · omega
  · omega
  · grind [MaskSubset, findGroup, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_gs, findGroup_gn, findGroup_pk]
  · (simp_all [Option.isSome] <;> grind [MaskSubset, findGroup, removeGroup, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, UniqueClosids_removeGroup_id, findGroup_pk, removeGroup_UniqueClosids_ri])
  · grind [MaskSubset, findGroup, removeGroup, AllGroupsValid, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, AllGroupsValid_gp, UniqueClosids_removeGroup_id, findGroup_pk, removeGroup_UniqueClosids_ri]
  · grind [MaskSubset, findGroup, removeGroup, UniqueClosids, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, UniqueClosids_ap_id, UniqueClosids_removeGroup_id, findGroup_pk, removeGroup_UniqueClosids_ri]
  · exact er _ _ h.2.2.2.2.2.2.2.1
  · (simp_all [Option.isSome] <;> grind [MaskSubset, findGroup, removeGroup, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, UniqueClosids_removeGroup_id, findGroup_pk, removeGroup_UniqueClosids_ri])
theorem run_ok (ops : List ResctrlOp) : ∀ s, ValidResctrl s → ValidResctrl (runResctrl s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (nc fm : Nat) : ValidResctrl (initResctrl nc fm) := by
  first | (simp [ValidResctrl, initResctrl, MaskSubset, findGroup, removeGroup, setGroupCbm, allDisjointCbm, allExclDisjointCbm, AllGroupsValid, UniqueClosids, ExclPairwiseDisjoint, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, setGroupCbm_len_le, setGroupCbm_len_eq, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, allDisjointCbm_ga, allExclDisjointCbm_ga, AllGroupsValid_gp, UniqueClosids_ap_id, UniqueClosids_removeGroup_id, UniqueClosids_setGroupCbm_id, setGroupCbm_yw, setGroupCbm_findGroup_fs, setGroupCbm_findGroup_fo, setGroupCbm_UniqueClosids_yk, findGroup_pk, removeGroup_UniqueClosids_ri]; done) | grind [ValidResctrl, initResctrl, MaskSubset, findGroup, removeGroup, setGroupCbm, allDisjointCbm, allExclDisjointCbm, AllGroupsValid, UniqueClosids, ExclPairwiseDisjoint, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, setGroupCbm_len_le, setGroupCbm_len_eq, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, allDisjointCbm_ga, allExclDisjointCbm_ga, AllGroupsValid_gp, UniqueClosids_ap_id, UniqueClosids_removeGroup_id, UniqueClosids_setGroupCbm_id, setGroupCbm_yw, setGroupCbm_findGroup_fs, setGroupCbm_findGroup_fo, setGroupCbm_UniqueClosids_yk, findGroup_pk, removeGroup_UniqueClosids_ri] | (simp [ValidResctrl, initResctrl, MaskSubset, findGroup, removeGroup, setGroupCbm, allDisjointCbm, allExclDisjointCbm, AllGroupsValid, UniqueClosids, ExclPairwiseDisjoint, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, setGroupCbm_len_le, setGroupCbm_len_eq, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, allDisjointCbm_ga, allExclDisjointCbm_ga, AllGroupsValid_gp, UniqueClosids_ap_id, UniqueClosids_removeGroup_id, UniqueClosids_setGroupCbm_id, setGroupCbm_yw, setGroupCbm_findGroup_fs, setGroupCbm_findGroup_fo, setGroupCbm_UniqueClosids_yk, findGroup_pk, removeGroup_UniqueClosids_ri]; omega)
theorem reach_ok (nc fm : Nat) (ops : List ResctrlOp) : ValidResctrl (runResctrl (initResctrl nc fm) ops) := run_ok ops _ (init_ok nc fm)
grind_pattern reach_ok => runResctrl (initResctrl nc fm) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidResctrl, initResctrl, MaskSubset, findGroup, removeGroup, setGroupCbm, allDisjointCbm, allExclDisjointCbm, AllGroupsValid, UniqueClosids, ExclPairwiseDisjoint, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, setGroupCbm_len_le, setGroupCbm_len_eq, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, allDisjointCbm_ga, allExclDisjointCbm_ga, AllGroupsValid_gp, UniqueClosids_ap_id, UniqueClosids_removeGroup_id, UniqueClosids_setGroupCbm_id, setGroupCbm_yw, setGroupCbm_findGroup_fs, setGroupCbm_findGroup_fo, setGroupCbm_UniqueClosids_yk, findGroup_pk, removeGroup_UniqueClosids_ri]; done) | grind [ValidResctrl, initResctrl, MaskSubset, findGroup, removeGroup, setGroupCbm, allDisjointCbm, allExclDisjointCbm, AllGroupsValid, UniqueClosids, ExclPairwiseDisjoint, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, setGroupCbm_len_le, setGroupCbm_len_eq, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, allDisjointCbm_ga, allExclDisjointCbm_ga, AllGroupsValid_gp, UniqueClosids_ap_id, UniqueClosids_removeGroup_id, UniqueClosids_setGroupCbm_id, setGroupCbm_yw, setGroupCbm_findGroup_fs, setGroupCbm_findGroup_fo, setGroupCbm_UniqueClosids_yk, findGroup_pk, removeGroup_UniqueClosids_ri] | (simp [ValidResctrl, initResctrl, MaskSubset, findGroup, removeGroup, setGroupCbm, allDisjointCbm, allExclDisjointCbm, AllGroupsValid, UniqueClosids, ExclPairwiseDisjoint, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, setGroupCbm_len_le, setGroupCbm_len_eq, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, allDisjointCbm_ga, allExclDisjointCbm_ga, AllGroupsValid_gp, UniqueClosids_ap_id, UniqueClosids_removeGroup_id, UniqueClosids_setGroupCbm_id, setGroupCbm_yw, setGroupCbm_findGroup_fs, setGroupCbm_findGroup_fo, setGroupCbm_UniqueClosids_yk, findGroup_pk, removeGroup_UniqueClosids_ri]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepResctrl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [MaskSubset, findGroup, removeGroup, setGroupCbm, allDisjointCbm, allExclDisjointCbm, AllGroupsValid, UniqueClosids, ExclPairwiseDisjoint, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, setGroupCbm_len_le, setGroupCbm_len_eq, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, allDisjointCbm_ga, allExclDisjointCbm_ga, AllGroupsValid_gp, UniqueClosids_ap_id, UniqueClosids_removeGroup_id, UniqueClosids_setGroupCbm_id, setGroupCbm_yw, setGroupCbm_findGroup_fs, setGroupCbm_findGroup_fo, setGroupCbm_UniqueClosids_yk, findGroup_pk, removeGroup_UniqueClosids_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepResctrl]) <;> (repeat' split) <;> first | rfl | grind [MaskSubset, findGroup, removeGroup, setGroupCbm, allDisjointCbm, allExclDisjointCbm, AllGroupsValid, UniqueClosids, ExclPairwiseDisjoint, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, setGroupCbm_len_le, setGroupCbm_len_eq, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, allDisjointCbm_ga, allExclDisjointCbm_ga, AllGroupsValid_gp, UniqueClosids_ap_id, UniqueClosids_removeGroup_id, UniqueClosids_setGroupCbm_id, setGroupCbm_yw, setGroupCbm_findGroup_fs, setGroupCbm_findGroup_fo, setGroupCbm_UniqueClosids_yk, findGroup_pk, removeGroup_UniqueClosids_ri]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepResctrl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [MaskSubset, findGroup, removeGroup, setGroupCbm, allDisjointCbm, allExclDisjointCbm, AllGroupsValid, UniqueClosids, ExclPairwiseDisjoint, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, setGroupCbm_len_le, setGroupCbm_len_eq, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, allDisjointCbm_ga, allExclDisjointCbm_ga, AllGroupsValid_gp, UniqueClosids_ap_id, UniqueClosids_removeGroup_id, UniqueClosids_setGroupCbm_id, setGroupCbm_yw, setGroupCbm_findGroup_fs, setGroupCbm_findGroup_fo, setGroupCbm_UniqueClosids_yk, findGroup_pk, removeGroup_UniqueClosids_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepResctrl]) <;> (repeat' split) <;> first | rfl | grind [MaskSubset, findGroup, removeGroup, setGroupCbm, allDisjointCbm, allExclDisjointCbm, AllGroupsValid, UniqueClosids, ExclPairwiseDisjoint, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, setGroupCbm_len_le, setGroupCbm_len_eq, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, allDisjointCbm_ga, allExclDisjointCbm_ga, AllGroupsValid_gp, UniqueClosids_ap_id, UniqueClosids_removeGroup_id, UniqueClosids_setGroupCbm_id, setGroupCbm_yw, setGroupCbm_findGroup_fs, setGroupCbm_findGroup_fo, setGroupCbm_UniqueClosids_yk, findGroup_pk, removeGroup_UniqueClosids_ri]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepResctrl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [MaskSubset, findGroup, removeGroup, setGroupCbm, allDisjointCbm, allExclDisjointCbm, AllGroupsValid, UniqueClosids, ExclPairwiseDisjoint, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, setGroupCbm_len_le, setGroupCbm_len_eq, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, allDisjointCbm_ga, allExclDisjointCbm_ga, AllGroupsValid_gp, UniqueClosids_ap_id, UniqueClosids_removeGroup_id, UniqueClosids_setGroupCbm_id, setGroupCbm_yw, setGroupCbm_findGroup_fs, setGroupCbm_findGroup_fo, setGroupCbm_UniqueClosids_yk, findGroup_pk, removeGroup_UniqueClosids_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepResctrl]) <;> (repeat' split) <;> first | rfl | grind [MaskSubset, findGroup, removeGroup, setGroupCbm, allDisjointCbm, allExclDisjointCbm, AllGroupsValid, UniqueClosids, ExclPairwiseDisjoint, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, setGroupCbm_len_le, setGroupCbm_len_eq, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, allDisjointCbm_ga, allExclDisjointCbm_ga, AllGroupsValid_gp, UniqueClosids_ap_id, UniqueClosids_removeGroup_id, UniqueClosids_setGroupCbm_id, setGroupCbm_yw, setGroupCbm_findGroup_fs, setGroupCbm_findGroup_fo, setGroupCbm_UniqueClosids_yk, findGroup_pk, removeGroup_UniqueClosids_ri]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepResctrl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [MaskSubset, findGroup, removeGroup, setGroupCbm, allDisjointCbm, allExclDisjointCbm, AllGroupsValid, UniqueClosids, ExclPairwiseDisjoint, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, setGroupCbm_len_le, setGroupCbm_len_eq, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, allDisjointCbm_ga, allExclDisjointCbm_ga, AllGroupsValid_gp, UniqueClosids_ap_id, UniqueClosids_removeGroup_id, UniqueClosids_setGroupCbm_id, setGroupCbm_yw, setGroupCbm_findGroup_fs, setGroupCbm_findGroup_fo, setGroupCbm_UniqueClosids_yk, findGroup_pk, removeGroup_UniqueClosids_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepResctrl]) <;> (repeat' split) <;> first | rfl | grind [MaskSubset, findGroup, removeGroup, setGroupCbm, allDisjointCbm, allExclDisjointCbm, AllGroupsValid, UniqueClosids, ExclPairwiseDisjoint, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, setGroupCbm_len_le, setGroupCbm_len_eq, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, allDisjointCbm_ga, allExclDisjointCbm_ga, AllGroupsValid_gp, UniqueClosids_ap_id, UniqueClosids_removeGroup_id, UniqueClosids_setGroupCbm_id, setGroupCbm_yw, setGroupCbm_findGroup_fs, setGroupCbm_findGroup_fo, setGroupCbm_UniqueClosids_yk, findGroup_pk, removeGroup_UniqueClosids_ri]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepResctrl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [MaskSubset, findGroup, removeGroup, setGroupCbm, allDisjointCbm, allExclDisjointCbm, AllGroupsValid, UniqueClosids, ExclPairwiseDisjoint, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, setGroupCbm_len_le, setGroupCbm_len_eq, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, allDisjointCbm_ga, allExclDisjointCbm_ga, AllGroupsValid_gp, UniqueClosids_ap_id, UniqueClosids_removeGroup_id, UniqueClosids_setGroupCbm_id, setGroupCbm_yw, setGroupCbm_findGroup_fs, setGroupCbm_findGroup_fo, setGroupCbm_UniqueClosids_yk, findGroup_pk, removeGroup_UniqueClosids_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepResctrl]) <;> (repeat' split) <;> first | rfl | grind [MaskSubset, findGroup, removeGroup, setGroupCbm, allDisjointCbm, allExclDisjointCbm, AllGroupsValid, UniqueClosids, ExclPairwiseDisjoint, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, setGroupCbm_len_le, setGroupCbm_len_eq, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, allDisjointCbm_ga, allExclDisjointCbm_ga, AllGroupsValid_gp, UniqueClosids_ap_id, UniqueClosids_removeGroup_id, UniqueClosids_setGroupCbm_id, setGroupCbm_yw, setGroupCbm_findGroup_fs, setGroupCbm_findGroup_fo, setGroupCbm_UniqueClosids_yk, findGroup_pk, removeGroup_UniqueClosids_ri]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepResctrl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [MaskSubset, findGroup, removeGroup, setGroupCbm, allDisjointCbm, allExclDisjointCbm, AllGroupsValid, UniqueClosids, ExclPairwiseDisjoint, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, setGroupCbm_len_le, setGroupCbm_len_eq, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, allDisjointCbm_ga, allExclDisjointCbm_ga, AllGroupsValid_gp, UniqueClosids_ap_id, UniqueClosids_removeGroup_id, UniqueClosids_setGroupCbm_id, setGroupCbm_yw, setGroupCbm_findGroup_fs, setGroupCbm_findGroup_fo, setGroupCbm_UniqueClosids_yk, findGroup_pk, removeGroup_UniqueClosids_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepResctrl]) <;> (repeat' split) <;> first | rfl | grind [MaskSubset, findGroup, removeGroup, setGroupCbm, allDisjointCbm, allExclDisjointCbm, AllGroupsValid, UniqueClosids, ExclPairwiseDisjoint, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, setGroupCbm_len_le, setGroupCbm_len_eq, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, allDisjointCbm_ga, allExclDisjointCbm_ga, AllGroupsValid_gp, UniqueClosids_ap_id, UniqueClosids_removeGroup_id, UniqueClosids_setGroupCbm_id, setGroupCbm_yw, setGroupCbm_findGroup_fs, setGroupCbm_findGroup_fo, setGroupCbm_UniqueClosids_yk, findGroup_pk, removeGroup_UniqueClosids_ri]))
  · rfl
  · rfl
  · grind [ValidResctrl, stepResctrl, MaskSubset, findGroup, removeGroup, setGroupCbm, allDisjointCbm, allExclDisjointCbm, AllGroupsValid, UniqueClosids, ExclPairwiseDisjoint, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, setGroupCbm_len_le, setGroupCbm_len_eq, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, allDisjointCbm_ga, allExclDisjointCbm_ga, AllGroupsValid_gp, UniqueClosids_ap_id, UniqueClosids_removeGroup_id, UniqueClosids_setGroupCbm_id, setGroupCbm_yw, setGroupCbm_findGroup_fs, setGroupCbm_findGroup_fo, setGroupCbm_UniqueClosids_yk, findGroup_pk, removeGroup_UniqueClosids_ri]
  · grind [ValidResctrl, stepResctrl, MaskSubset, findGroup, removeGroup, setGroupCbm, allDisjointCbm, allExclDisjointCbm, AllGroupsValid, UniqueClosids, ExclPairwiseDisjoint, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, setGroupCbm_len_le, setGroupCbm_len_eq, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, allDisjointCbm_ga, allExclDisjointCbm_ga, AllGroupsValid_gp, UniqueClosids_ap_id, UniqueClosids_removeGroup_id, UniqueClosids_setGroupCbm_id, setGroupCbm_yw, setGroupCbm_findGroup_fs, setGroupCbm_findGroup_fo, setGroupCbm_UniqueClosids_yk, findGroup_pk, removeGroup_UniqueClosids_ri]
  · (simp_all [MaskSubset, findGroup, removeGroup, setGroupCbm, allDisjointCbm, allExclDisjointCbm, AllGroupsValid, UniqueClosids, ExclPairwiseDisjoint, initResctrl, stepResctrl, runResctrl, ValidResctrl, resctrlWitnessTrace, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, setGroupCbm_len_le, setGroupCbm_len_eq, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, allDisjointCbm_ga, allExclDisjointCbm_ga, AllGroupsValid_gp, UniqueClosids_ap_id, UniqueClosids_removeGroup_id, UniqueClosids_setGroupCbm_id, setGroupCbm_yw, setGroupCbm_findGroup_fs, setGroupCbm_findGroup_fo, setGroupCbm_UniqueClosids_yk, findGroup_pk, removeGroup_UniqueClosids_ri]; done)
  · (simp_all [MaskSubset, findGroup, removeGroup, setGroupCbm, allDisjointCbm, allExclDisjointCbm, AllGroupsValid, UniqueClosids, ExclPairwiseDisjoint, initResctrl, stepResctrl, runResctrl, ValidResctrl, resctrlWitnessTrace, findGroup_mem, findGroup_none, findGroup_isNone, removeGroup_mem, setGroupCbm_len_le, setGroupCbm_len_eq, findGroup_gs, findGroup_gn, removeGroup_gm, removeGroup_gi, allDisjointCbm_ga, allExclDisjointCbm_ga, AllGroupsValid_gp, UniqueClosids_ap_id, UniqueClosids_removeGroup_id, UniqueClosids_setGroupCbm_id, setGroupCbm_yw, setGroupCbm_findGroup_fs, setGroupCbm_findGroup_fo, setGroupCbm_UniqueClosids_yk, findGroup_pk, removeGroup_UniqueClosids_ri]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
