/-
  AutoPrize (autoprize.org), problem linux-mm-mempolicy-numa-nodemask-interleave-fallback-sound
  Accepted 2026-12-31, proof id 60143, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem NoDupNodes_append (l : List NumaNode) (a : NumaNode) (h : NoDupNodes l) (h2 : ∀ x ∈ l, x.nid ≠ a.nid) : NoDupNodes (l ++ [a]) := by
  induction l <;> first | grind [NoDupNodes] | grind (splits := 20) [NoDupNodes, Option.isSome]
theorem decNode_len_le (nid : Nat) (l : List NumaNode) : (decNode nid l).length ≤ l.length := by
  induction l <;> first | grind [decNode] | grind (splits := 20) [decNode, Option.isSome]
theorem decNode_len_eq (nid : Nat) (l : List NumaNode) : (decNode nid l).length = l.length := by
  induction l <;> first | grind [decNode] | grind (splits := 20) [decNode, Option.isSome]
theorem decNode_key (nid : Nat) (l : List NumaNode) (x : NumaNode) (h : x ∈ decNode nid l) : ∃ y ∈ l, y.nid = x.nid := by
  induction l <;> first | grind [decNode] | grind (splits := 20) [decNode, Option.isSome]
theorem NoDupNodes_decNode_p (nid : Nat) (l : List NumaNode) (h : NoDupNodes l) : NoDupNodes (decNode nid l) := by
  induction l <;> first | grind [decNode, NoDupNodes, decNode_key] | grind (splits := 20) [decNode, NoDupNodes, decNode_key, Option.isSome]
theorem incNode_len_le (nid : Nat) (l : List NumaNode) : (incNode nid l).length ≤ l.length := by
  induction l <;> first | grind [incNode] | grind (splits := 20) [incNode, Option.isSome]
theorem incNode_len_eq (nid : Nat) (l : List NumaNode) : (incNode nid l).length = l.length := by
  induction l <;> first | grind [incNode] | grind (splits := 20) [incNode, Option.isSome]
theorem incNode_key (nid : Nat) (l : List NumaNode) (x : NumaNode) (h : x ∈ incNode nid l) : ∃ y ∈ l, y.nid = x.nid := by
  induction l <;> first | grind [incNode] | grind (splits := 20) [incNode, Option.isSome]
theorem NoDupNodes_incNode_p (nid : Nat) (l : List NumaNode) (h : NoDupNodes l) : NoDupNodes (incNode nid l) := by
  induction l <;> first | grind [incNode, NoDupNodes, incNode_key] | grind (splits := 20) [incNode, NoDupNodes, incNode_key, Option.isSome]
theorem NoDupNodes_cat_nid (l m : List NumaNode) : NoDupNodes (l ++ m) ↔ NoDupNodes l ∧ NoDupNodes m ∧ ∀ x ∈ l, ∀ y ∈ m, x.nid ≠ y.nid := by
  induction l <;> first | grind [NoDupNodes] | grind (splits := 20) [NoDupNodes, Option.isSome]
theorem isOnline_ex_nid (k : Nat) (l : List NumaNode) : isOnline k l = true ↔ ∃ e ∈ l, e.nid = k := by
  induction l <;> first | grind [isOnline] | grind (splits := 20) [isOnline, Option.isSome]
theorem isOnline_gx (nid : Nat) (l : List NumaNode) : isOnline nid l = true ↔ ∃ x ∈ l, (x.nid == nid) := by
  induction l <;> first | grind [isOnline] | grind (splits := 20) [isOnline, Option.isSome]
theorem firstAvailInMask_gs (nodes : List NumaNode) (l : List Nat) (x : Nat) (h : firstAvailInMask nodes l = some x) : x ∈ l ∧ (0 < freeOf x nodes) := by
  induction l <;> first | grind [firstAvailInMask] | grind (splits := 20) [firstAvailInMask, Option.isSome]
theorem firstAvailInMask_gn (nodes : List NumaNode) (l : List Nat) (h : firstAvailInMask nodes l = none) : ∀ x ∈ l, ¬(0 < freeOf x nodes) := by
  induction l <;> first | grind [firstAvailInMask] | grind (splits := 20) [firstAvailInMask, Option.isSome]
theorem allOnline_ga (nodes : List NumaNode) (l : List Nat) : allOnline nodes l = true ↔ ∀ x ∈ l, (isOnline x nodes) := by
  induction l <;> first | grind [allOnline] | grind (splits := 20) [allOnline, Option.isSome]
theorem isOnline_app_or (nid : Nat) (l m : List NumaNode) : isOnline nid (l ++ m) = (isOnline nid l || isOnline nid m) := by
  induction l <;> first | grind [isOnline] | grind (splits := 20) [isOnline, Option.isSome]
theorem allOnline_app_and (nodes : List NumaNode) (l m : List Nat) : allOnline nodes (l ++ m) = (allOnline nodes l && allOnline nodes m) := by
  induction l <;> first | grind [allOnline] | grind (splits := 20) [allOnline, Option.isSome]
theorem countOccurrences_app_add (x : Nat) (l m : List Nat) : countOccurrences x (l ++ m) = countOccurrences x l + countOccurrences x m := by
  induction l <;> first | grind [countOccurrences] | grind (splits := 20) [countOccurrences, Option.isSome]
theorem isOnline_nf (k : Nat) (l : List NumaNode) : isOnline k l = false ↔ ∀ e ∈ l, e.nid ≠ k := by
  induction l <;> first | grind [isOnline] | grind (splits := 20) [isOnline, Option.isSome]
theorem NoDupNodes_isOnline_ap (a : NumaNode) (l : List NumaNode) (h : NoDupNodes l) (h2 : isOnline a.nid l = false) : NoDupNodes (l ++ [a]) := by
  induction l <;> first | grind [NoDupNodes, isOnline, isOnline_nf] | grind (splits := 20) [NoDupNodes, isOnline, isOnline_nf, Option.isSome]
theorem decNode_idn (k : Nat) (l : List NumaNode) (h : ∀ e ∈ l, e.nid ≠ k) : decNode k l = l := by
  induction l <;> first | grind [decNode] | grind (splits := 20) [decNode, Option.isSome]
theorem incNode_idn (k : Nat) (l : List NumaNode) (h : ∀ e ∈ l, e.nid ≠ k) : incNode k l = l := by
  induction l <;> first | grind [incNode] | grind (splits := 20) [incNode, Option.isSome]
theorem noDupBool_n_hh (l : List Nat) : (noDupBool l = true) ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupBool]
  | cons a0 t ih => first | (simp only [noDupBool, List.nodup_cons, ih]; done) | grind [noDupBool, List.nodup_cons]
theorem NoDupNodes_n_hh (l : List NumaNode) : (NoDupNodes l) ↔ (l.map (·.nid)).Nodup := by
  induction l with
  | nil => simp [NoDupNodes]
  | cons a0 t ih => simp only [NoDupNodes, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupNodes_ap_id (a : NumaNode) (l : List NumaNode) (h : NoDupNodes l) (h2 : ∀ x ∈ l, x.nid ≠ a.nid) : NoDupNodes (l ++ [a]) := by
  rw [NoDupNodes_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem decNode_nid_s_hh (nid : Nat) (l : List NumaNode) : ((decNode nid l).map (·.nid)).Sublist (l.map (·.nid)) := by
  induction l with
  | nil => simp [decNode]
  | cons a0 t ih =>
    simp only [decNode, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNodes_decNode_id (nid : Nat) (l : List NumaNode) (h : NoDupNodes l) : NoDupNodes (decNode nid l) := by
  rw [NoDupNodes_n_hh] at h ⊢; exact h.sublist (decNode_nid_s_hh nid l)
theorem incNode_nid_s_hh (nid : Nat) (l : List NumaNode) : ((incNode nid l).map (·.nid)).Sublist (l.map (·.nid)) := by
  induction l with
  | nil => simp [incNode]
  | cons a0 t ih =>
    simp only [incNode, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNodes_incNode_id (nid : Nat) (l : List NumaNode) (h : NoDupNodes l) : NoDupNodes (incNode nid l) := by
  rw [NoDupNodes_n_hh] at h ⊢; exact h.sublist (incNode_nid_s_hh nid l)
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
theorem noDupBool_NumaNode_nid_uq_hh (l : List NumaNode) (hn : noDupBool (l.map (·.nid)) = true) (x y : NumaNode) (hx : x ∈ l) (hy : y ∈ l) (e : x.nid = y.nid) : x = y := by
  rw [noDupBool_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem noDupBool_NumaNode_nid_ax_hh (l : List NumaNode) (a : NumaNode) (hn : noDupBool (l.map (·.nid)) = true) (h : ∀ y ∈ l, y.nid ≠ a.nid) : noDupBool ((l ++ [a]).map (·.nid)) = true := by
  rw [noDupBool_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNodes_NumaNode_nid_uq_hh (l : List NumaNode) (hn : NoDupNodes l) (x y : NumaNode) (hx : x ∈ l) (hy : y ∈ l) (e : x.nid = y.nid) : x = y := by
  rw [NoDupNodes_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem decNode_yw (nid0 : Nat) (l : List NumaNode) (x : NumaNode) (h : x ∈ decNode nid0 l) : x ∈ l ∨ ∃ y ∈ l, y.nid = nid0 ∧ x = (fun w1 : NumaNode => { w1 with freePages := w1.freePages - 1 }) y := by
  induction l with
  | nil => simp [decNode] at h
  | cons a0 t ih => simp only [decNode] at h; grind
theorem decNode_yz_hh (nid0 : Nat) (l : List NumaNode) (h : ∀ y ∈ l, y.nid ≠ nid0) : decNode nid0 l = l := by
  induction l with
  | nil => simp [decNode]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [decNode, *]
theorem decNode_nid_yk_hh (nid0 : Nat) (l : List NumaNode) (hf : ∀ y, ((fun w1 : NumaNode => { w1 with freePages := w1.freePages - 1 }) y).nid = y.nid) (hn : (l.map (·.nid)).Nodup) (x : NumaNode) (h : x ∈ decNode nid0 l) : (x ∈ l ∧ x.nid ≠ nid0) ∨ ∃ y ∈ l, y.nid = nid0 ∧ x = (fun w1 : NumaNode => { w1 with freePages := w1.freePages - 1 }) y := by
  induction l with
  | nil => simp [decNode] at h
  | cons a0 t ih => have hz := decNode_yz_hh nid0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [decNode] at h; grind
theorem decNode_noDupBool_yi_hh (nid0 : Nat) (l : List NumaNode) (y : NumaNode) (hn : noDupBool (l.map (·.nid)) = true) (h : y ∈ l) : (y ∈ decNode nid0 l ∧ y.nid ≠ nid0) ∨ ((fun w1 : NumaNode => { w1 with freePages := w1.freePages - 1 }) y ∈ decNode nid0 l ∧ y.nid = nid0) := by
  rw [noDupBool_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := decNode_yz_hh nid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.nid = nid0
      · exact Or.inr ⟨by simp [decNode, c], c⟩
      · exact Or.inl ⟨by simp [decNode, c], c⟩
    · by_cases c : a0.nid = nid0
      · have e : y.nid ≠ nid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [decNode, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [decNode, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [decNode, c, q.1], q.2⟩
grind_pattern decNode_noDupBool_yi_hh => decNode nid0 l, y ∈ l
theorem decNode_NoDupNodes_yi_hh (nid0 : Nat) (l : List NumaNode) (y : NumaNode) (hn : NoDupNodes l) (h : y ∈ l) : (y ∈ decNode nid0 l ∧ y.nid ≠ nid0) ∨ ((fun w1 : NumaNode => { w1 with freePages := w1.freePages - 1 }) y ∈ decNode nid0 l ∧ y.nid = nid0) := by
  rw [NoDupNodes_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := decNode_yz_hh nid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.nid = nid0
      · exact Or.inr ⟨by simp [decNode, c], c⟩
      · exact Or.inl ⟨by simp [decNode, c], c⟩
    · by_cases c : a0.nid = nid0
      · have e : y.nid ≠ nid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [decNode, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [decNode, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [decNode, c, q.1], q.2⟩
grind_pattern decNode_NoDupNodes_yi_hh => decNode nid0 l, y ∈ l
theorem decNode_noDupBool_ye_hh (nid0 : Nat) (l : List NumaNode) (e x : NumaNode) (hf : ∀ y, ((fun w1 : NumaNode => { w1 with freePages := w1.freePages - 1 }) y).nid = y.nid) (hn : noDupBool (l.map (·.nid)) = true) (hm : e ∈ l) (hk : e.nid = nid0) (h : x ∈ decNode nid0 l) : (x ∈ l ∧ x.nid ≠ nid0) ∨ x = (fun w1 : NumaNode => { w1 with freePages := w1.freePages - 1 }) e := by
  have q := hn; rw [noDupBool_n_hh] at q
  rcases decNode_nid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, noDupBool_NumaNode_nid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern decNode_noDupBool_ye_hh => x ∈ decNode nid0 l, e ∈ l
theorem decNode_NoDupNodes_ye_hh (nid0 : Nat) (l : List NumaNode) (e x : NumaNode) (hf : ∀ y, ((fun w1 : NumaNode => { w1 with freePages := w1.freePages - 1 }) y).nid = y.nid) (hn : NoDupNodes l) (hm : e ∈ l) (hk : e.nid = nid0) (h : x ∈ decNode nid0 l) : (x ∈ l ∧ x.nid ≠ nid0) ∨ x = (fun w1 : NumaNode => { w1 with freePages := w1.freePages - 1 }) e := by
  have q := hn; rw [NoDupNodes_n_hh] at q
  rcases decNode_nid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNodes_NumaNode_nid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern decNode_NoDupNodes_ye_hh => x ∈ decNode nid0 l, e ∈ l
theorem decNode_noDupBool_yk (nid0 : Nat) (l : List NumaNode) (hf : ∀ y, ((fun w1 : NumaNode => { w1 with freePages := w1.freePages - 1 }) y).nid = y.nid) (hn : noDupBool (l.map (·.nid)) = true) (x : NumaNode) (h : x ∈ decNode nid0 l) : (x ∈ l ∧ x.nid ≠ nid0) ∨ ∃ y ∈ l, y.nid = nid0 ∧ x = (fun w1 : NumaNode => { w1 with freePages := w1.freePages - 1 }) y := by
  rw [noDupBool_n_hh] at hn; exact decNode_nid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem decNode_NoDupNodes_yk (nid0 : Nat) (l : List NumaNode) (hf : ∀ y, ((fun w1 : NumaNode => { w1 with freePages := w1.freePages - 1 }) y).nid = y.nid) (hn : NoDupNodes l) (x : NumaNode) (h : x ∈ decNode nid0 l) : (x ∈ l ∧ x.nid ≠ nid0) ∨ ∃ y ∈ l, y.nid = nid0 ∧ x = (fun w1 : NumaNode => { w1 with freePages := w1.freePages - 1 }) y := by
  rw [NoDupNodes_n_hh] at hn; exact decNode_nid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem incNode_yw (nid0 : Nat) (l : List NumaNode) (x : NumaNode) (h : x ∈ incNode nid0 l) : x ∈ l ∨ ∃ y ∈ l, y.nid = nid0 ∧ x = (fun w1 : NumaNode => { w1 with freePages := w1.freePages + 1 }) y := by
  induction l with
  | nil => simp [incNode] at h
  | cons a0 t ih => simp only [incNode] at h; grind
theorem incNode_yz_hh (nid0 : Nat) (l : List NumaNode) (h : ∀ y ∈ l, y.nid ≠ nid0) : incNode nid0 l = l := by
  induction l with
  | nil => simp [incNode]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [incNode, *]
theorem incNode_nid_yk_hh (nid0 : Nat) (l : List NumaNode) (hf : ∀ y, ((fun w1 : NumaNode => { w1 with freePages := w1.freePages + 1 }) y).nid = y.nid) (hn : (l.map (·.nid)).Nodup) (x : NumaNode) (h : x ∈ incNode nid0 l) : (x ∈ l ∧ x.nid ≠ nid0) ∨ ∃ y ∈ l, y.nid = nid0 ∧ x = (fun w1 : NumaNode => { w1 with freePages := w1.freePages + 1 }) y := by
  induction l with
  | nil => simp [incNode] at h
  | cons a0 t ih => have hz := incNode_yz_hh nid0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [incNode] at h; grind
theorem incNode_noDupBool_yi_hh (nid0 : Nat) (l : List NumaNode) (y : NumaNode) (hn : noDupBool (l.map (·.nid)) = true) (h : y ∈ l) : (y ∈ incNode nid0 l ∧ y.nid ≠ nid0) ∨ ((fun w1 : NumaNode => { w1 with freePages := w1.freePages + 1 }) y ∈ incNode nid0 l ∧ y.nid = nid0) := by
  rw [noDupBool_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := incNode_yz_hh nid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.nid = nid0
      · exact Or.inr ⟨by simp [incNode, c], c⟩
      · exact Or.inl ⟨by simp [incNode, c], c⟩
    · by_cases c : a0.nid = nid0
      · have e : y.nid ≠ nid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [incNode, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [incNode, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [incNode, c, q.1], q.2⟩
grind_pattern incNode_noDupBool_yi_hh => incNode nid0 l, y ∈ l
theorem incNode_NoDupNodes_yi_hh (nid0 : Nat) (l : List NumaNode) (y : NumaNode) (hn : NoDupNodes l) (h : y ∈ l) : (y ∈ incNode nid0 l ∧ y.nid ≠ nid0) ∨ ((fun w1 : NumaNode => { w1 with freePages := w1.freePages + 1 }) y ∈ incNode nid0 l ∧ y.nid = nid0) := by
  rw [NoDupNodes_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := incNode_yz_hh nid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.nid = nid0
      · exact Or.inr ⟨by simp [incNode, c], c⟩
      · exact Or.inl ⟨by simp [incNode, c], c⟩
    · by_cases c : a0.nid = nid0
      · have e : y.nid ≠ nid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [incNode, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [incNode, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [incNode, c, q.1], q.2⟩
grind_pattern incNode_NoDupNodes_yi_hh => incNode nid0 l, y ∈ l
theorem incNode_noDupBool_ye_hh (nid0 : Nat) (l : List NumaNode) (e x : NumaNode) (hf : ∀ y, ((fun w1 : NumaNode => { w1 with freePages := w1.freePages + 1 }) y).nid = y.nid) (hn : noDupBool (l.map (·.nid)) = true) (hm : e ∈ l) (hk : e.nid = nid0) (h : x ∈ incNode nid0 l) : (x ∈ l ∧ x.nid ≠ nid0) ∨ x = (fun w1 : NumaNode => { w1 with freePages := w1.freePages + 1 }) e := by
  have q := hn; rw [noDupBool_n_hh] at q
  rcases incNode_nid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, noDupBool_NumaNode_nid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern incNode_noDupBool_ye_hh => x ∈ incNode nid0 l, e ∈ l
theorem incNode_NoDupNodes_ye_hh (nid0 : Nat) (l : List NumaNode) (e x : NumaNode) (hf : ∀ y, ((fun w1 : NumaNode => { w1 with freePages := w1.freePages + 1 }) y).nid = y.nid) (hn : NoDupNodes l) (hm : e ∈ l) (hk : e.nid = nid0) (h : x ∈ incNode nid0 l) : (x ∈ l ∧ x.nid ≠ nid0) ∨ x = (fun w1 : NumaNode => { w1 with freePages := w1.freePages + 1 }) e := by
  have q := hn; rw [NoDupNodes_n_hh] at q
  rcases incNode_nid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNodes_NumaNode_nid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern incNode_NoDupNodes_ye_hh => x ∈ incNode nid0 l, e ∈ l
theorem incNode_noDupBool_yk (nid0 : Nat) (l : List NumaNode) (hf : ∀ y, ((fun w1 : NumaNode => { w1 with freePages := w1.freePages + 1 }) y).nid = y.nid) (hn : noDupBool (l.map (·.nid)) = true) (x : NumaNode) (h : x ∈ incNode nid0 l) : (x ∈ l ∧ x.nid ≠ nid0) ∨ ∃ y ∈ l, y.nid = nid0 ∧ x = (fun w1 : NumaNode => { w1 with freePages := w1.freePages + 1 }) y := by
  rw [noDupBool_n_hh] at hn; exact incNode_nid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem incNode_NoDupNodes_yk (nid0 : Nat) (l : List NumaNode) (hf : ∀ y, ((fun w1 : NumaNode => { w1 with freePages := w1.freePages + 1 }) y).nid = y.nid) (hn : NoDupNodes l) (x : NumaNode) (h : x ∈ incNode nid0 l) : (x ∈ l ∧ x.nid ≠ nid0) ∨ ∃ y ∈ l, y.nid = nid0 ∧ x = (fun w1 : NumaNode => { w1 with freePages := w1.freePages + 1 }) y := by
  rw [NoDupNodes_n_hh] at hn; exact incNode_nid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem firstAvailInMask_pk_hh (nodes0 : List NumaNode) (l : List Nat) (e : Nat) (h : firstAvailInMask nodes0 l = some e) : e ∈ l ∧ (0 < freeOf e nodes0) := by
  induction l generalizing e with
  | nil => simp [firstAvailInMask] at h
  | cons a0 t ih => first | grind [firstAvailInMask] | (simp only [firstAvailInMask] at h; (repeat' split at h) <;> grind)
grind_pattern firstAvailInMask_pk_hh => firstAvailInMask nodes0 l, some e
theorem firstAvailInMask_pk (nodes0 : List NumaNode) (l : List Nat) (e : Nat) (h : firstAvailInMask nodes0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [firstAvailInMask] at h
  | cons a0 t ih => first | grind [firstAvailInMask] | (simp only [firstAvailInMask] at h; (repeat' split at h) <;> grind)
theorem NoDupNodes_pw_hh (l : List NumaNode) : NoDupNodes l ↔ l.Pairwise (fun uu vv => uu.nid ≠ vv.nid) := by
  induction l with
  | nil => simp [NoDupNodes]
  | cons a t ih => first | (simp only [NoDupNodes, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupNodes]
    | cons c u =>
      simp only [NoDupNodes] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupNodes_sl_hh (l m : List NumaNode) (h : m.Sublist l) (h2 : NoDupNodes l) : NoDupNodes m := by
  rw [NoDupNodes_pw_hh] at *; exact h2.sublist h
theorem NoDupNodes_tail_sq (l : List NumaNode) (h : NoDupNodes l) : NoDupNodes l.tail := NoDupNodes_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupNodes_dropLast_sq (l : List NumaNode) (h : NoDupNodes l) : NoDupNodes l.dropLast := NoDupNodes_sl_hh _ _ (List.dropLast_sublist _) h
--auto
theorem od (x k : Nat) (l : List NumaNode) : isOnline x (decNode k l) = isOnline x l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [decNode]; split
                   · rfl
                   · simp only [isOnline, ih]
theorem fd (x k : Nat) (l : List NumaNode) (n : ¬x = k) : freeOf x (decNode k l) = freeOf x l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [decNode]; split
                   · rename_i c; have c' : a.nid = k := by simpa using c
                     have d : (a.nid == x) = false := by rw [c']; simpa using (fun q => n q.symm)
                     simp only [freeOf, d]; rfl
                   · simp only [freeOf, ih]
theorem fo (x : Nat) (l : List NumaNode) (h : 0 < freeOf x l) : isOnline x l = true := by
  induction l with
  | nil => simp [freeOf] at h
  | cons a t ih => simp only [freeOf] at h; simp only [isOnline]; split at h
                   · rename_i c; rw [if_pos c]
                   · rename_i c; rw [if_neg c]; exact ih h
theorem ao (x : Nat) (l : List NumaNode) (h : firstAvailAny l = some x) : isOnline x l = true := by
  induction l with
  | nil => simp [firstAvailAny] at h
  | cons a t ih => simp only [firstAvailAny] at h; simp only [isOnline]; split at h
                   · cases h; simp
                   · split
                     · rfl
                     · exact ih h
theorem im (n : List NumaNode) (l : List Nat) (x : Nat) (h : firstAvailInMask n l = some x) : x ∈ l := by
  induction l with
  | nil => simp [firstAvailInMask] at h
  | cons a t ih => simp only [firstAvailInMask] at h; split at h
                   · cases h; simp
                   · exact List.mem_cons_of_mem _ (ih h)
theorem nb (l : List Nat) : noDupBool l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupBool]
  | cons a t ih => simp [noDupBool, ih, List.nodup_cons]
theorem s1 (s : MemPolicyState) (m : s.mode = .mpolInterleave) (f : 0 < freeOf (s.allowedNodes.getD (s.ilNext % s.allowedNodes.length) 0) s.nodes) : stepMemPolicy s .allocPage = { s with nodes := decNode (s.allowedNodes.getD (s.ilNext % s.allowedNodes.length) 0) s.nodes, ilNext := s.ilNext + 1, allocLog := s.allowedNodes.getD (s.ilNext % s.allowedNodes.length) 0 :: s.allocLog } := by
  simp only [stepMemPolicy, m]; rw [if_pos f]
def tg (A : List Nat) (i : Nat) : Nat := A.getD (i % A.length) 0
def lg (A : List Nat) (i : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => lg A (i + 1) k ++ [tg A i]
theorem ll (A : List Nat) (k : Nat) : ∀ i, (lg A i k).length = k := by
  induction k with
  | zero => intro i; rfl
  | succ k ih => intro i; simp [lg, ih]
theorem run (k : Nat) : ∀ s : MemPolicyState, s.mode = .mpolInterleave → (∀ j, j < k → 0 < freeOf (tg s.allowedNodes (s.ilNext + j)) s.nodes) → (∀ a b, a < k → b < k → a ≠ b → tg s.allowedNodes (s.ilNext + a) ≠ tg s.allowedNodes (s.ilNext + b)) → (allocN s k).allocLog = lg s.allowedNodes s.ilNext k ++ s.allocLog ∧ (allocN s k).ilNext = s.ilNext + k ∧ (allocN s k).fallbackCount = s.fallbackCount := by
  induction k with
  | zero => intro s _ _ _; exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    intro s m f d
    have e := s1 s m (f 0 (by omega))
    simp only [allocN]; rw [e]
    have q := ih { s with nodes := decNode (tg s.allowedNodes s.ilNext) s.nodes, ilNext := s.ilNext + 1, allocLog := tg s.allowedNodes s.ilNext :: s.allocLog } m (fun j hj => by
      show 0 < freeOf (tg s.allowedNodes (s.ilNext + 1 + j)) (decNode (tg s.allowedNodes s.ilNext) s.nodes)
      have z := f (j + 1) (by omega); have y : _ ≠ tg s.allowedNodes s.ilNext := d (j + 1) 0 (by omega) (by omega) (by omega)
      have w : s.ilNext + (j + 1) = s.ilNext + 1 + j := by omega
      rw [w] at z y; rw [fd _ _ _ y]; exact z) (fun a b ha hb n => by
      show tg s.allowedNodes (s.ilNext + 1 + a) ≠ tg s.allowedNodes (s.ilNext + 1 + b)
      have y := d (a + 1) (b + 1) (by omega) (by omega) (by omega)
      have w : s.ilNext + (a + 1) = s.ilNext + 1 + a := by omega
      have w2 : s.ilNext + (b + 1) = s.ilNext + 1 + b := by omega
      rw [w, w2] at y; exact y)
    refine ⟨q.1.trans ?_, q.2.1.trans ?_, q.2.2⟩
    · simp [lg]
    · show s.ilNext + 1 + k = _; omega
theorem gm (A : List Nat) (i : Nat) (h : 0 < A.length) : tg A i ∈ A := by
  have z := Nat.mod_lt i h; simp only [tg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem z, Option.getD_some]; exact List.getElem_mem z
theorem md (n i a b : Nat) (ha : a < n) (hb : b < n) (h : (i + a) % n = (i + b) % n) : a = b := by
  have p := Nat.div_add_mod (i + a) n; have q := Nat.div_add_mod (i + b) n; rw [h] at p
  rcases Nat.lt_trichotomy ((i + a) / n) ((i + b) / n) with c | c | c
  · have := Nat.mul_le_mul_left n c; rw [Nat.mul_succ] at this; omega
  · rw [c] at p; omega
  · have := Nat.mul_le_mul_left n c; rw [Nat.mul_succ] at this; omega
theorem gd (A : List Nat) (h : A.Nodup) (i a b : Nat) (ha : a < A.length) (hb : b < A.length) (n : a ≠ b) : tg A (i + a) ≠ tg A (i + b) := by
  have z := Nat.mod_lt (i + a) (by omega : 0 < A.length); have y := Nat.mod_lt (i + b) (by omega : 0 < A.length)
  simp only [tg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem z, List.getElem?_eq_getElem y, Option.getD_some]
  intro e; exact n (md _ i a b ha hb ((List.getElem_inj h).1 e))
theorem lm (A : List Nat) (k : Nat) : ∀ i x, x ∈ lg A i k ↔ ∃ j, j < k ∧ x = tg A (i + j) := by
  induction k with
  | zero => intro i x; simp [lg]
  | succ k ih =>
    intro i x; simp only [lg, List.mem_append, List.mem_singleton, ih]; constructor
    · rintro (⟨j, h1, h2⟩ | h)
      · exact ⟨j + 1, by omega, by rw [h2]; congr 1; omega⟩
      · exact ⟨0, by omega, h⟩
    · rintro ⟨j, h1, h2⟩
      cases j with
      | zero => exact Or.inr h2
      | succ j => exact Or.inl ⟨j, by omega, by rw [h2]; congr 1; omega⟩
theorem ln (A : List Nat) (k : Nat) : ∀ i, (∀ a b, a < k → b < k → a ≠ b → tg A (i + a) ≠ tg A (i + b)) → (lg A i k).Nodup := by
  induction k with
  | zero => intro i _; simp [lg]
  | succ k ih =>
    intro i d; simp only [lg]; rw [List.nodup_append]; refine ⟨ih _ (fun a b ha hb n => ?_), by simp, ?_⟩
    · have y := d (a + 1) (b + 1) (by omega) (by omega) (by omega)
      have w : i + (a + 1) = i + 1 + a := by omega
      have w2 : i + (b + 1) = i + 1 + b := by omega
      rw [w, w2] at y; exact y
    · intro x hx y hy; obtain ⟨j, h1, h2⟩ := (lm _ _ _ _).1 hx; rw [List.mem_singleton.1 hy, h2]
      have z := d (j + 1) 0 (by omega) (by omega) (by omega); have w : i + (j + 1) = i + 1 + j := by omega
      rw [w] at z; exact z
theorem co (x : Nat) (l : List Nat) : countOccurrences x l = l.count x := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [countOccurrences, ih, List.count_cons]; omega
theorem sb (B : List Nat) : ∀ A : List Nat, B.Nodup → (∀ x ∈ B, x ∈ A) → A.length ≤ B.length → ∀ x ∈ A, x ∈ B := by
  induction B with
  | nil => intro A _ _ l x hx; have := List.length_pos_of_mem hx; rw [List.length_nil] at l; omega
  | cons b t ih =>
    intro A n s l x hx; rw [List.nodup_cons] at n
    by_cases c : x = b
    · simp [c]
    · have m := s b (by simp); have q := List.length_erase_of_mem m; have p := List.length_pos_of_mem m; simp only [List.length_cons] at l
      refine List.mem_cons_of_mem _ (ih (A.erase b) n.2 (fun y hy => ?_) (by omega) x ((List.mem_erase_of_ne c).2 hx))
      exact (List.mem_erase_of_ne (fun e => n.1 (by rw [← e]; exact hy))).2 (s y (by simp [hy]))
theorem al (s : MemPolicyState) (v : ValidMemPolicy s) (m : s.mode = .mpolInterleave) (f : ∀ x, x ∈ s.allowedNodes → 1 ≤ freeOf x s.nodes) : (allocN s s.allowedNodes.length).allocLog = lg s.allowedNodes s.ilNext s.allowedNodes.length ++ s.allocLog ∧ (allocN s s.allowedNodes.length).ilNext = s.ilNext + s.allowedNodes.length ∧ (allocN s s.allowedNodes.length).fallbackCount = s.fallbackCount :=
  run _ s m (fun j _ => f _ (gm _ _ v.2.1)) (fun a b ha hb n => gd _ ((nb _).1 v.2.2.1) _ a b ha hb n)
--nohint od
--nohint fd
--nohint fo
--nohint ao
--nohint im
--nohint nb
--nohint s1
--nohint tg
--nohint lg
--nohint ll
--nohint run
--nohint gm
--nohint md
--nohint gd
--nohint lm
--nohint ln
--nohint co
--nohint sb
--nohint al

set_option maxHeartbeats 0 in
theorem step_ok (s : MemPolicyState) (op : MemPolicyOp) (h : ValidMemPolicy s) : ValidMemPolicy (stepMemPolicy s op) := by
  have hv0 := h
  simp only [ValidMemPolicy] at h
  cases op <;> (try simp only [stepMemPolicy]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMemPolicy]); (repeat' apply And.intro)))
  · grind [decNode, firstAvailInMask, NoDupNodes, NoDupNodes_append, decNode_len_le, decNode_len_eq, decNode_key, NoDupNodes_decNode_p, NoDupNodes_cat_nid, decNode_idn, NoDupNodes_ap_id, NoDupNodes_decNode_id, decNode_yw, decNode_NoDupNodes_yk, firstAvailInMask_pk, NoDupNodes_tail_sq, NoDupNodes_dropLast_sq]
  · omega
  · grind [firstAvailInMask, noDupBool, firstAvailInMask_pk]
  · grind [isOnline, decNode, firstAvailInMask, decNode_len_le, decNode_len_eq, decNode_key, isOnline_ex_nid, isOnline_gx, isOnline_app_or, isOnline_nf, decNode_idn, decNode_yw, firstAvailInMask_pk]
  · grind [isOnline, decNode, firstAvailInMask, decNode_len_le, decNode_len_eq, decNode_key, isOnline_ex_nid, isOnline_gx, isOnline_app_or, isOnline_nf, decNode_idn, decNode_yw, firstAvailInMask_pk]
  · grind [freeOf, decNode, NoDupNodes, NoDupNodes_append, decNode_len_le, decNode_len_eq, decNode_key, NoDupNodes_decNode_p, NoDupNodes_cat_nid, decNode_idn, NoDupNodes_ap_id, NoDupNodes_decNode_id, decNode_yw, decNode_NoDupNodes_yk, NoDupNodes_tail_sq, NoDupNodes_dropLast_sq]
  · omega
  · grind [freeOf, noDupBool]
  · grind [freeOf, isOnline, decNode, decNode_len_le, decNode_len_eq, decNode_key, isOnline_ex_nid, isOnline_gx, isOnline_app_or, isOnline_nf, decNode_idn, decNode_yw]
  · rename_i c; intro x hx; rw [od]; rcases List.mem_cons.1 hx with g | g
    · rw [g]; exact fo _ _ c
    · exact h.2.2.2.2 x g
  · grind [freeOf, decNode, firstAvailInMask, NoDupNodes, NoDupNodes_append, decNode_len_le, decNode_len_eq, decNode_key, NoDupNodes_decNode_p, NoDupNodes_cat_nid, firstAvailInMask_gs, firstAvailInMask_gn, decNode_idn, NoDupNodes_ap_id, NoDupNodes_decNode_id, decNode_yw, decNode_NoDupNodes_yk, firstAvailInMask_pk, NoDupNodes_tail_sq, NoDupNodes_dropLast_sq]
  · omega
  · grind [freeOf, firstAvailInMask, noDupBool, firstAvailInMask_gs, firstAvailInMask_gn, firstAvailInMask_pk]
  · grind [freeOf, isOnline, decNode, firstAvailInMask, decNode_len_le, decNode_len_eq, decNode_key, isOnline_ex_nid, isOnline_gx, firstAvailInMask_gs, firstAvailInMask_gn, isOnline_app_or, isOnline_nf, decNode_idn, decNode_yw, firstAvailInMask_pk]
  · grind [freeOf, isOnline, decNode, firstAvailInMask, decNode_len_le, decNode_len_eq, decNode_key, isOnline_ex_nid, isOnline_gx, firstAvailInMask_gs, firstAvailInMask_gn, isOnline_app_or, isOnline_nf, decNode_idn, decNode_yw, firstAvailInMask_pk]
  · grind [freeOf, decNode, firstAvailInMask, firstAvailAny, NoDupNodes, NoDupNodes_append, decNode_len_le, decNode_len_eq, decNode_key, NoDupNodes_decNode_p, NoDupNodes_cat_nid, firstAvailInMask_gs, firstAvailInMask_gn, decNode_idn, NoDupNodes_ap_id, NoDupNodes_decNode_id, decNode_yw, decNode_NoDupNodes_yk, firstAvailInMask_pk, NoDupNodes_tail_sq, NoDupNodes_dropLast_sq]
  · omega
  · grind [freeOf, firstAvailInMask, firstAvailAny, noDupBool, firstAvailInMask_gs, firstAvailInMask_gn, firstAvailInMask_pk]
  · grind [freeOf, isOnline, decNode, firstAvailInMask, firstAvailAny, decNode_len_le, decNode_len_eq, decNode_key, isOnline_ex_nid, isOnline_gx, firstAvailInMask_gs, firstAvailInMask_gn, isOnline_app_or, isOnline_nf, decNode_idn, decNode_yw, firstAvailInMask_pk]
  · intro x hx; rw [od]; rcases List.mem_cons.1 hx with g | g
    · rw [g]; exact ao _ _ (by assumption)
    · exact h.2.2.2.2 x g
  · grind [decNode, firstAvailInMask, NoDupNodes, NoDupNodes_append, decNode_len_le, decNode_len_eq, decNode_key, NoDupNodes_decNode_p, NoDupNodes_cat_nid, decNode_idn, NoDupNodes_ap_id, NoDupNodes_decNode_id, decNode_yw, decNode_NoDupNodes_yk, firstAvailInMask_pk, NoDupNodes_tail_sq, NoDupNodes_dropLast_sq]
  · omega
  · grind [firstAvailInMask, noDupBool, firstAvailInMask_pk]
  · grind [isOnline, decNode, firstAvailInMask, decNode_len_le, decNode_len_eq, decNode_key, isOnline_ex_nid, isOnline_gx, isOnline_app_or, isOnline_nf, decNode_idn, decNode_yw, firstAvailInMask_pk]
  · grind [isOnline, decNode, firstAvailInMask, decNode_len_le, decNode_len_eq, decNode_key, isOnline_ex_nid, isOnline_gx, isOnline_app_or, isOnline_nf, decNode_idn, decNode_yw, firstAvailInMask_pk]
  · grind [decNode, firstAvailInMask, firstAvailAny, NoDupNodes, NoDupNodes_append, decNode_len_le, decNode_len_eq, decNode_key, NoDupNodes_decNode_p, NoDupNodes_cat_nid, decNode_idn, NoDupNodes_ap_id, NoDupNodes_decNode_id, decNode_yw, decNode_NoDupNodes_yk, firstAvailInMask_pk, NoDupNodes_tail_sq, NoDupNodes_dropLast_sq]
  · omega
  · grind [firstAvailInMask, firstAvailAny, noDupBool, firstAvailInMask_pk]
  · grind [isOnline, decNode, firstAvailInMask, firstAvailAny, decNode_len_le, decNode_len_eq, decNode_key, isOnline_ex_nid, isOnline_gx, isOnline_app_or, isOnline_nf, decNode_idn, decNode_yw, firstAvailInMask_pk]
  · intro x hx; rw [od]; rcases List.mem_cons.1 hx with g | g
    · rw [g]; exact ao _ _ (by assumption)
    · exact h.2.2.2.2 x g
  · grind [isOnline, incNode, NoDupNodes, NoDupNodes_append, incNode_len_le, incNode_len_eq, incNode_key, NoDupNodes_incNode_p, NoDupNodes_cat_nid, isOnline_ex_nid, isOnline_gx, isOnline_app_or, isOnline_nf, NoDupNodes_isOnline_ap, incNode_idn, NoDupNodes_ap_id, NoDupNodes_incNode_id, incNode_yw, incNode_NoDupNodes_yk, NoDupNodes_tail_sq, NoDupNodes_dropLast_sq]
  · omega
  · grind [isOnline, noDupBool, isOnline_ex_nid, isOnline_gx, isOnline_app_or, isOnline_nf]
  · grind [isOnline, incNode, incNode_len_le, incNode_len_eq, incNode_key, isOnline_ex_nid, isOnline_gx, isOnline_app_or, isOnline_nf, incNode_idn, incNode_yw]
  · grind [isOnline, incNode, incNode_len_le, incNode_len_eq, incNode_key, isOnline_ex_nid, isOnline_gx, isOnline_app_or, isOnline_nf, incNode_idn, incNode_yw]
  · grind [noDupBool, allOnline, NoDupNodes, NoDupNodes_append, NoDupNodes_cat_nid, allOnline_app_and, NoDupNodes_ap_id, NoDupNodes_tail_sq, NoDupNodes_dropLast_sq]
  · grind [noDupBool, allOnline, allOnline_app_and]
  · grind [noDupBool, allOnline, allOnline_app_and]
  · grind [isOnline, noDupBool, allOnline, isOnline_ex_nid, isOnline_gx, allOnline_ga, isOnline_app_or, allOnline_app_and, isOnline_nf]
  · grind [isOnline, noDupBool, allOnline, isOnline_ex_nid, isOnline_gx, allOnline_ga, isOnline_app_or, allOnline_app_and, isOnline_nf]
theorem run_ok (ops : List MemPolicyOp) : ∀ s, ValidMemPolicy s → ValidMemPolicy (runMemPolicy s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidMemPolicy (initWitnessPolicy ) := by
  first | (simp [ValidMemPolicy, initWitnessPolicy, freeOf, isOnline, decNode, incNode, firstAvailInMask, firstAvailAny, noDupBool, allOnline, countOccurrences, allocN, NoDupNodes, NoDupNodes_append, decNode_len_le, decNode_len_eq, decNode_key, NoDupNodes_decNode_p, incNode_len_le, incNode_len_eq, incNode_key, NoDupNodes_incNode_p, NoDupNodes_cat_nid, isOnline_ex_nid, isOnline_gx, firstAvailInMask_gs, firstAvailInMask_gn, allOnline_ga, isOnline_app_or, allOnline_app_and, countOccurrences_app_add, isOnline_nf, NoDupNodes_isOnline_ap, decNode_idn, incNode_idn, NoDupNodes_ap_id, NoDupNodes_decNode_id, NoDupNodes_incNode_id, decNode_yw, decNode_noDupBool_yk, decNode_NoDupNodes_yk, incNode_yw, incNode_noDupBool_yk, incNode_NoDupNodes_yk, firstAvailInMask_pk, NoDupNodes_tail_sq, NoDupNodes_dropLast_sq]; done) | grind [ValidMemPolicy, initWitnessPolicy, freeOf, isOnline, decNode, incNode, firstAvailInMask, firstAvailAny, noDupBool, allOnline, countOccurrences, allocN, NoDupNodes, NoDupNodes_append, decNode_len_le, decNode_len_eq, decNode_key, NoDupNodes_decNode_p, incNode_len_le, incNode_len_eq, incNode_key, NoDupNodes_incNode_p, NoDupNodes_cat_nid, isOnline_ex_nid, isOnline_gx, firstAvailInMask_gs, firstAvailInMask_gn, allOnline_ga, isOnline_app_or, allOnline_app_and, countOccurrences_app_add, isOnline_nf, NoDupNodes_isOnline_ap, decNode_idn, incNode_idn, NoDupNodes_ap_id, NoDupNodes_decNode_id, NoDupNodes_incNode_id, decNode_yw, decNode_noDupBool_yk, decNode_NoDupNodes_yk, incNode_yw, incNode_noDupBool_yk, incNode_NoDupNodes_yk, firstAvailInMask_pk, NoDupNodes_tail_sq, NoDupNodes_dropLast_sq] | (simp [ValidMemPolicy, initWitnessPolicy, freeOf, isOnline, decNode, incNode, firstAvailInMask, firstAvailAny, noDupBool, allOnline, countOccurrences, allocN, NoDupNodes, NoDupNodes_append, decNode_len_le, decNode_len_eq, decNode_key, NoDupNodes_decNode_p, incNode_len_le, incNode_len_eq, incNode_key, NoDupNodes_incNode_p, NoDupNodes_cat_nid, isOnline_ex_nid, isOnline_gx, firstAvailInMask_gs, firstAvailInMask_gn, allOnline_ga, isOnline_app_or, allOnline_app_and, countOccurrences_app_add, isOnline_nf, NoDupNodes_isOnline_ap, decNode_idn, incNode_idn, NoDupNodes_ap_id, NoDupNodes_decNode_id, NoDupNodes_incNode_id, decNode_yw, decNode_noDupBool_yk, decNode_NoDupNodes_yk, incNode_yw, incNode_noDupBool_yk, incNode_NoDupNodes_yk, firstAvailInMask_pk, NoDupNodes_tail_sq, NoDupNodes_dropLast_sq]; omega)
theorem reach_ok  (ops : List MemPolicyOp) : ValidMemPolicy (runMemPolicy (initWitnessPolicy ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runMemPolicy (initWitnessPolicy ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMemPolicy, initWitnessPolicy, freeOf, isOnline, decNode, incNode, firstAvailInMask, firstAvailAny, noDupBool, allOnline, countOccurrences, allocN, NoDupNodes, NoDupNodes_append, decNode_len_le, decNode_len_eq, decNode_key, NoDupNodes_decNode_p, incNode_len_le, incNode_len_eq, incNode_key, NoDupNodes_incNode_p, NoDupNodes_cat_nid, isOnline_ex_nid, isOnline_gx, firstAvailInMask_gs, firstAvailInMask_gn, allOnline_ga, isOnline_app_or, allOnline_app_and, countOccurrences_app_add, isOnline_nf, NoDupNodes_isOnline_ap, decNode_idn, incNode_idn, NoDupNodes_ap_id, NoDupNodes_decNode_id, NoDupNodes_incNode_id, decNode_yw, decNode_noDupBool_yk, decNode_NoDupNodes_yk, incNode_yw, incNode_noDupBool_yk, incNode_NoDupNodes_yk, firstAvailInMask_pk, NoDupNodes_tail_sq, NoDupNodes_dropLast_sq]; done) | grind [ValidMemPolicy, initWitnessPolicy, freeOf, isOnline, decNode, incNode, firstAvailInMask, firstAvailAny, noDupBool, allOnline, countOccurrences, allocN, NoDupNodes, NoDupNodes_append, decNode_len_le, decNode_len_eq, decNode_key, NoDupNodes_decNode_p, incNode_len_le, incNode_len_eq, incNode_key, NoDupNodes_incNode_p, NoDupNodes_cat_nid, isOnline_ex_nid, isOnline_gx, firstAvailInMask_gs, firstAvailInMask_gn, allOnline_ga, isOnline_app_or, allOnline_app_and, countOccurrences_app_add, isOnline_nf, NoDupNodes_isOnline_ap, decNode_idn, incNode_idn, NoDupNodes_ap_id, NoDupNodes_decNode_id, NoDupNodes_incNode_id, decNode_yw, decNode_noDupBool_yk, decNode_NoDupNodes_yk, incNode_yw, incNode_noDupBool_yk, incNode_NoDupNodes_yk, firstAvailInMask_pk, NoDupNodes_tail_sq, NoDupNodes_dropLast_sq] | (simp [ValidMemPolicy, initWitnessPolicy, freeOf, isOnline, decNode, incNode, firstAvailInMask, firstAvailAny, noDupBool, allOnline, countOccurrences, allocN, NoDupNodes, NoDupNodes_append, decNode_len_le, decNode_len_eq, decNode_key, NoDupNodes_decNode_p, incNode_len_le, incNode_len_eq, incNode_key, NoDupNodes_incNode_p, NoDupNodes_cat_nid, isOnline_ex_nid, isOnline_gx, firstAvailInMask_gs, firstAvailInMask_gn, allOnline_ga, isOnline_app_or, allOnline_app_and, countOccurrences_app_add, isOnline_nf, NoDupNodes_isOnline_ap, decNode_idn, incNode_idn, NoDupNodes_ap_id, NoDupNodes_decNode_id, NoDupNodes_incNode_id, decNode_yw, decNode_noDupBool_yk, decNode_NoDupNodes_yk, incNode_yw, incNode_noDupBool_yk, incNode_NoDupNodes_yk, firstAvailInMask_pk, NoDupNodes_tail_sq, NoDupNodes_dropLast_sq]; omega))
  · grind [ValidMemPolicy, stepMemPolicy, freeOf, isOnline, decNode, incNode, firstAvailInMask, firstAvailAny, noDupBool, allOnline, countOccurrences, allocN, NoDupNodes, NoDupNodes_append, decNode_len_le, decNode_len_eq, decNode_key, NoDupNodes_decNode_p, incNode_len_le, incNode_len_eq, incNode_key, NoDupNodes_incNode_p, NoDupNodes_cat_nid, isOnline_ex_nid, isOnline_gx, firstAvailInMask_gs, firstAvailInMask_gn, allOnline_ga, isOnline_app_or, allOnline_app_and, countOccurrences_app_add, isOnline_nf, NoDupNodes_isOnline_ap, decNode_idn, incNode_idn, NoDupNodes_ap_id, NoDupNodes_decNode_id, NoDupNodes_incNode_id, decNode_yw, decNode_noDupBool_yk, decNode_NoDupNodes_yk, incNode_yw, incNode_noDupBool_yk, incNode_NoDupNodes_yk, firstAvailInMask_pk, NoDupNodes_tail_sq, NoDupNodes_dropLast_sq]
  · grind [ValidMemPolicy, stepMemPolicy, freeOf, isOnline, decNode, incNode, firstAvailInMask, firstAvailAny, noDupBool, allOnline, countOccurrences, allocN, NoDupNodes, NoDupNodes_append, decNode_len_le, decNode_len_eq, decNode_key, NoDupNodes_decNode_p, incNode_len_le, incNode_len_eq, incNode_key, NoDupNodes_incNode_p, NoDupNodes_cat_nid, isOnline_ex_nid, isOnline_gx, firstAvailInMask_gs, firstAvailInMask_gn, allOnline_ga, isOnline_app_or, allOnline_app_and, countOccurrences_app_add, isOnline_nf, NoDupNodes_isOnline_ap, decNode_idn, incNode_idn, NoDupNodes_ap_id, NoDupNodes_decNode_id, NoDupNodes_incNode_id, decNode_yw, decNode_noDupBool_yk, decNode_NoDupNodes_yk, incNode_yw, incNode_noDupBool_yk, incNode_NoDupNodes_yk, firstAvailInMask_pk, NoDupNodes_tail_sq, NoDupNodes_dropLast_sq]
  · grind [ValidMemPolicy, stepMemPolicy, freeOf, isOnline, decNode, incNode, firstAvailInMask, firstAvailAny, noDupBool, allOnline, countOccurrences, allocN, NoDupNodes, NoDupNodes_append, decNode_len_le, decNode_len_eq, decNode_key, NoDupNodes_decNode_p, incNode_len_le, incNode_len_eq, incNode_key, NoDupNodes_incNode_p, NoDupNodes_cat_nid, isOnline_ex_nid, isOnline_gx, firstAvailInMask_gs, firstAvailInMask_gn, allOnline_ga, isOnline_app_or, allOnline_app_and, countOccurrences_app_add, isOnline_nf, NoDupNodes_isOnline_ap, decNode_idn, incNode_idn, NoDupNodes_ap_id, NoDupNodes_decNode_id, NoDupNodes_incNode_id, decNode_yw, decNode_noDupBool_yk, decNode_NoDupNodes_yk, incNode_yw, incNode_noDupBool_yk, incNode_NoDupNodes_yk, firstAvailInMask_pk, NoDupNodes_tail_sq, NoDupNodes_dropLast_sq]
  · rename_i s v m n e; simp only [stepMemPolicy, m] at e; split at e
    · rename_i z; have q := (List.cons.inj e).1; rw [← q]; exact im _ _ _ z
    · have q := congrArg List.length e; simp at q
  · ((try simp only [ValidMemPolicy, stepMemPolicy] at *); (repeat' split) <;> grind [Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, freeOf, isOnline, decNode, incNode, firstAvailInMask, firstAvailAny, noDupBool, allOnline, countOccurrences, allocN, NoDupNodes, NoDupNodes_append, decNode_len_le, decNode_len_eq, decNode_key, NoDupNodes_decNode_p, incNode_len_le, incNode_len_eq, incNode_key, NoDupNodes_incNode_p, NoDupNodes_cat_nid, isOnline_ex_nid, isOnline_gx, firstAvailInMask_gs, firstAvailInMask_gn, allOnline_ga, isOnline_app_or, allOnline_app_and, countOccurrences_app_add, isOnline_nf, NoDupNodes_isOnline_ap, decNode_idn, incNode_idn, NoDupNodes_ap_id, NoDupNodes_decNode_id, NoDupNodes_incNode_id, decNode_yw, decNode_noDupBool_yk, decNode_NoDupNodes_yk, incNode_yw, incNode_noDupBool_yk, incNode_NoDupNodes_yk, firstAvailInMask_pk, NoDupNodes_tail_sq, NoDupNodes_dropLast_sq, cases MemPolicyMode])
  · grind [ValidMemPolicy, stepMemPolicy, freeOf, isOnline, decNode, incNode, firstAvailInMask, firstAvailAny, noDupBool, allOnline, countOccurrences, allocN, NoDupNodes, NoDupNodes_append, decNode_len_le, decNode_len_eq, decNode_key, NoDupNodes_decNode_p, incNode_len_le, incNode_len_eq, incNode_key, NoDupNodes_incNode_p, NoDupNodes_cat_nid, isOnline_ex_nid, isOnline_gx, firstAvailInMask_gs, firstAvailInMask_gn, allOnline_ga, isOnline_app_or, allOnline_app_and, countOccurrences_app_add, isOnline_nf, NoDupNodes_isOnline_ap, decNode_idn, incNode_idn, NoDupNodes_ap_id, NoDupNodes_decNode_id, NoDupNodes_incNode_id, decNode_yw, decNode_noDupBool_yk, decNode_NoDupNodes_yk, incNode_yw, incNode_noDupBool_yk, incNode_NoDupNodes_yk, firstAvailInMask_pk, NoDupNodes_tail_sq, NoDupNodes_dropLast_sq]
  · rename_i s v m f; exact (al s v m f).2.1
  · rename_i s v m f; exact (al s v m f).2.2
  · rename_i s v m f n hn
    have L := ll s.allowedNodes s.allowedNodes.length s.ilNext
    have N := ln s.allowedNodes s.allowedNodes.length s.ilNext (fun a b ha hb n => gd _ ((nb _).1 v.2.2.1) _ a b ha hb n)
    rw [(al s v m f).1, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), co]
    have w := List.count_pos_iff.2 (sb _ _ N (fun x hx => by obtain ⟨j, _, h2⟩ := (lm _ _ _ _).1 hx; rw [h2]; exact gm _ _ v.2.1) (by omega) n hn)
    have u := List.nodup_iff_count.1 N n; omega
  · grind [ValidMemPolicy, stepMemPolicy, freeOf, isOnline, decNode, incNode, firstAvailInMask, firstAvailAny, noDupBool, allOnline, countOccurrences, allocN, NoDupNodes, NoDupNodes_append, decNode_len_le, decNode_len_eq, decNode_key, NoDupNodes_decNode_p, incNode_len_le, incNode_len_eq, incNode_key, NoDupNodes_incNode_p, NoDupNodes_cat_nid, isOnline_ex_nid, isOnline_gx, firstAvailInMask_gs, firstAvailInMask_gn, allOnline_ga, isOnline_app_or, allOnline_app_and, countOccurrences_app_add, isOnline_nf, NoDupNodes_isOnline_ap, decNode_idn, incNode_idn, NoDupNodes_ap_id, NoDupNodes_decNode_id, NoDupNodes_incNode_id, decNode_yw, decNode_noDupBool_yk, decNode_NoDupNodes_yk, incNode_yw, incNode_noDupBool_yk, incNode_NoDupNodes_yk, firstAvailInMask_pk, NoDupNodes_tail_sq, NoDupNodes_dropLast_sq]
  · grind [ValidMemPolicy, stepMemPolicy, freeOf, isOnline, decNode, incNode, firstAvailInMask, firstAvailAny, noDupBool, allOnline, countOccurrences, allocN, NoDupNodes, NoDupNodes_append, decNode_len_le, decNode_len_eq, decNode_key, NoDupNodes_decNode_p, incNode_len_le, incNode_len_eq, incNode_key, NoDupNodes_incNode_p, NoDupNodes_cat_nid, isOnline_ex_nid, isOnline_gx, firstAvailInMask_gs, firstAvailInMask_gn, allOnline_ga, isOnline_app_or, allOnline_app_and, countOccurrences_app_add, isOnline_nf, NoDupNodes_isOnline_ap, decNode_idn, incNode_idn, NoDupNodes_ap_id, NoDupNodes_decNode_id, NoDupNodes_incNode_id, decNode_yw, decNode_noDupBool_yk, decNode_NoDupNodes_yk, incNode_yw, incNode_noDupBool_yk, incNode_NoDupNodes_yk, firstAvailInMask_pk, NoDupNodes_tail_sq, NoDupNodes_dropLast_sq]
  · decide +kernel
  · decide +kernel
  · decide +kernel
