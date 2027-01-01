/-
  AutoPrize (autoprize.org), problem linux-bpf-lru-three-list-rotate-fsm
  Accepted 2026-12-31, proof id 60194, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem removeNode_mem (k : Nat) (l : List LruNode) (x : LruNode) (h : x ∈ removeNode k l) : x ∈ l := by
  induction l <;> first | grind [removeNode] | grind (splits := 20) [removeNode, Option.isSome]
theorem hasId_iff (k : Nat) (l : List Nat) : hasId k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem hasId_f (k : Nat) (l : List Nat) (h : hasId k l = false) : k ∉ l := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem hasId_app (k : Nat) (l m : List Nat) : hasId k (l ++ m) = (hasId k l || hasId k m) := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem markNodeRef_len_le (nid : Nat) (l : List LruNode) : (markNodeRef nid l).length ≤ l.length := by
  induction l <;> first | grind [markNodeRef] | grind (splits := 20) [markNodeRef, Option.isSome]
theorem markNodeRef_len_eq (nid : Nat) (l : List LruNode) : (markNodeRef nid l).length = l.length := by
  induction l <;> first | grind [markNodeRef] | grind (splits := 20) [markNodeRef, Option.isSome]
theorem noDupNat_cat (l m : List Nat) : noDupNat (l ++ m) ↔ noDupNat l ∧ noDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDupNat, hasId_iff] | grind (splits := 20) [noDupNat, hasId_iff, Option.isSome]
theorem hasNode_ex_nid (k : Nat) (l : List LruNode) : hasNode k l = true ↔ ∃ e ∈ l, e.nid = k := by
  induction l <;> first | grind [hasNode] | grind (splits := 20) [hasNode, Option.isSome]
theorem allLt_cat (k : Nat) (l m : List Nat) : allLt k (l ++ m) ↔ allLt k l ∧ allLt k m := by
  induction l <;> first | grind [allLt] | grind (splits := 20) [allLt, Option.isSome]
theorem allLt_mono (k j : Nat) (l : List Nat) (h : allLt k l) (hj : k ≤ j) : allLt j l := by
  induction l <;> first | grind [allLt] | grind (splits := 20) [allLt, Option.isSome]
theorem allLt_lt (k : Nat) (l : List Nat) (e : Nat) (h : allLt k l) (hm : e ∈ l) : e < k := by
  induction l <;> first | grind [allLt] | grind (splits := 20) [allLt, Option.isSome]
theorem allLt_gp (n : Nat) (l : List Nat) : allLt n l ↔ ∀ x ∈ l, (x < n) := by
  induction l <;> first | grind [allLt] | grind (splits := 20) [allLt, Option.isSome]
theorem hasNode_gx (nid : Nat) (l : List LruNode) : hasNode nid l = true ↔ ∃ x ∈ l, (x.nid == nid) := by
  induction l <;> first | grind [hasNode] | grind (splits := 20) [hasNode, Option.isSome]
theorem removeNode_gm (nid : Nat) (l : List LruNode) (x : LruNode) (h : x ∈ removeNode nid l) : x ∈ l := by
  induction l <;> first | grind [removeNode] | grind (splits := 20) [removeNode, Option.isSome]
theorem removeNode_gk (nid : Nat) (l : List LruNode) (x : LruNode) (h : x ∈ l) (hc : ¬(x.nid == nid)) : x ∈ removeNode nid l := by
  induction l <;> first | grind [removeNode] | grind (splits := 20) [removeNode, Option.isSome]
theorem removeNode_hasNode_gl (nid : Nat) (l : List LruNode) (h : hasNode nid l = true) : (removeNode nid l).length + 1 = l.length := by
  induction l <;> first | grind [removeNode, hasNode] | grind (splits := 20) [removeNode, hasNode, Option.isSome]
theorem hasId_mt (k : Nat) (l : List Nat) : hasId k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem hasId_app_or (x : Nat) (l m : List Nat) : hasId x (l ++ m) = (hasId x l || hasId x m) := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem hasNode_app_or (nid : Nat) (l m : List LruNode) : hasNode nid (l ++ m) = (hasNode nid l || hasNode nid m) := by
  induction l <;> first | grind [hasNode] | grind (splits := 20) [hasNode, Option.isSome]
theorem hasId_m_hh (k : Nat) (l : List Nat) : hasId k l = false ↔ k ∉ l := by
  induction l with
  | nil => simp [hasId]
  | cons a0 t ih => simp only [hasId]; first | grind | (split <;> grind)
theorem noDupNat_n_hh (l : List Nat) : (noDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons a0 t ih => first | (simp only [noDupNat, List.nodup_cons, ih, hasId_m_hh]; done) | grind [noDupNat, List.nodup_cons, hasId_m_hh]
theorem nodeIds_i_hh (l : List LruNode) : nodeIds l = l.map (·.nid) := by
  induction l <;> simp_all [nodeIds]
theorem noDupNat_nodeIds_ap_id (a : LruNode) (l : List LruNode) (h : noDupNat (nodeIds l)) (h2 : ∀ x ∈ l, x.nid ≠ a.nid) : noDupNat (nodeIds (l ++ [a])) := by
  rw [nodeIds_i_hh] at h ⊢; rw [noDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeNode_nid_s_hh (nid : Nat) (l : List LruNode) : ((removeNode nid l).map (·.nid)).Sublist (l.map (·.nid)) := by
  induction l with
  | nil => simp [removeNode]
  | cons a0 t ih =>
    simp only [removeNode, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupNat_nodeIds_removeNode_id (nid : Nat) (l : List LruNode) (h : noDupNat (nodeIds l)) : noDupNat (nodeIds (removeNode nid l)) := by
  rw [nodeIds_i_hh] at h ⊢; rw [noDupNat_n_hh] at h ⊢; exact h.sublist (removeNode_nid_s_hh nid l)
theorem markNodeRef_nid_s_hh (nid : Nat) (l : List LruNode) : ((markNodeRef nid l).map (·.nid)).Sublist (l.map (·.nid)) := by
  induction l with
  | nil => simp [markNodeRef]
  | cons a0 t ih =>
    simp only [markNodeRef, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupNat_nodeIds_markNodeRef_id (nid : Nat) (l : List LruNode) (h : noDupNat (nodeIds l)) : noDupNat (nodeIds (markNodeRef nid l)) := by
  rw [nodeIds_i_hh] at h ⊢; rw [noDupNat_n_hh] at h ⊢; exact h.sublist (markNodeRef_nid_s_hh nid l)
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
theorem noDupNat_LruNode_nid_uq_hh (l : List LruNode) (hn : noDupNat (l.map (·.nid))) (x y : LruNode) (hx : x ∈ l) (hy : y ∈ l) (e : x.nid = y.nid) : x = y := by
  rw [noDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem noDupNat_LruNode_nid_ax_hh (l : List LruNode) (a : LruNode) (hn : noDupNat (l.map (·.nid))) (h : ∀ y ∈ l, y.nid ≠ a.nid) : noDupNat ((l ++ [a]).map (·.nid)) := by
  rw [noDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem markNodeRef_yw (nid0 : Nat) (l : List LruNode) (x : LruNode) (h : x ∈ markNodeRef nid0 l) : x ∈ l ∨ ∃ y ∈ l, y.nid = nid0 ∧ x = (fun w1 : LruNode => { w1 with refbit := true }) y := by
  induction l with
  | nil => simp [markNodeRef] at h
  | cons a0 t ih => simp only [markNodeRef] at h; grind
theorem markNodeRef_yz_hh (nid0 : Nat) (l : List LruNode) (h : ∀ y ∈ l, y.nid ≠ nid0) : markNodeRef nid0 l = l := by
  induction l with
  | nil => simp [markNodeRef]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [markNodeRef, *]
theorem markNodeRef_nid_yk_hh (nid0 : Nat) (l : List LruNode) (hf : ∀ y, ((fun w1 : LruNode => { w1 with refbit := true }) y).nid = y.nid) (hn : (l.map (·.nid)).Nodup) (x : LruNode) (h : x ∈ markNodeRef nid0 l) : (x ∈ l ∧ x.nid ≠ nid0) ∨ ∃ y ∈ l, y.nid = nid0 ∧ x = (fun w1 : LruNode => { w1 with refbit := true }) y := by
  induction l with
  | nil => simp [markNodeRef] at h
  | cons a0 t ih => have hz := markNodeRef_yz_hh nid0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [markNodeRef] at h; grind
theorem markNodeRef_noDupNat_yi_hh (nid0 : Nat) (l : List LruNode) (y : LruNode) (hn : noDupNat (l.map (·.nid))) (h : y ∈ l) : (y ∈ markNodeRef nid0 l ∧ y.nid ≠ nid0) ∨ ((fun w1 : LruNode => { w1 with refbit := true }) y ∈ markNodeRef nid0 l ∧ y.nid = nid0) := by
  rw [noDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := markNodeRef_yz_hh nid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.nid = nid0
      · exact Or.inr ⟨by simp [markNodeRef, c], c⟩
      · exact Or.inl ⟨by simp [markNodeRef, c], c⟩
    · by_cases c : a0.nid = nid0
      · have e : y.nid ≠ nid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [markNodeRef, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [markNodeRef, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [markNodeRef, c, q.1], q.2⟩
grind_pattern markNodeRef_noDupNat_yi_hh => markNodeRef nid0 l, y ∈ l
theorem markNodeRef_noDupNat_ye_hh (nid0 : Nat) (l : List LruNode) (e x : LruNode) (hf : ∀ y, ((fun w1 : LruNode => { w1 with refbit := true }) y).nid = y.nid) (hn : noDupNat (l.map (·.nid))) (hm : e ∈ l) (hk : e.nid = nid0) (h : x ∈ markNodeRef nid0 l) : (x ∈ l ∧ x.nid ≠ nid0) ∨ x = (fun w1 : LruNode => { w1 with refbit := true }) e := by
  have q := hn; rw [noDupNat_n_hh] at q
  rcases markNodeRef_nid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, noDupNat_LruNode_nid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern markNodeRef_noDupNat_ye_hh => x ∈ markNodeRef nid0 l, e ∈ l
theorem markNodeRef_noDupNat_yk (nid0 : Nat) (l : List LruNode) (hf : ∀ y, ((fun w1 : LruNode => { w1 with refbit := true }) y).nid = y.nid) (hn : noDupNat (l.map (·.nid))) (x : LruNode) (h : x ∈ markNodeRef nid0 l) : (x ∈ l ∧ x.nid ≠ nid0) ∨ ∃ y ∈ l, y.nid = nid0 ∧ x = (fun w1 : LruNode => { w1 with refbit := true }) y := by
  rw [noDupNat_n_hh] at hn; exact markNodeRef_nid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem removeNode_rz_hh (nid0 : Nat) (l : List LruNode) (h : ∀ y ∈ l, y.nid ≠ nid0) : removeNode nid0 l = l := by
  induction l with
  | nil => simp [removeNode]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeNode, *]
theorem removeNode_rk_hh (nid0 : Nat) (l : List LruNode) (hn : (l.map (·.nid)).Nodup) (x : LruNode) : x ∈ removeNode nid0 l ↔ x ∈ l ∧ x.nid ≠ nid0 := by
  induction l with
  | nil => simp [removeNode]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeNode_rz_hh nid0 t; have hm : ∀ y ∈ t, y.nid ≠ a0.nid := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.nid = nid0
    · have w := hz (by rw [← c]; exact hm); simp [removeNode, c, w]; grind
    · simp [removeNode, c, i]; grind
theorem List_length_removeNode_rm_hh  (nid0 : Nat) (l : List LruNode) (e : LruNode) (hn : (l.map (·.nid)).Nodup) (hm : e ∈ l) (hk : e.nid = nid0) : List.length  (removeNode nid0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeNode_rz_hh nid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeNode, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.nid = nid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeNode, List.length_cons, c] at *; omega
theorem removeNode_noDupNat_ri (nid0 : Nat) (l : List LruNode) (hn : noDupNat (l.map (·.nid))) (x : LruNode) (h : x ∈ removeNode nid0 l) : x ∈ l ∧ x.nid ≠ nid0 := by
  rw [noDupNat_n_hh] at hn; exact (removeNode_rk_hh _ l hn x).1 h
theorem List_length_removeNode_noDupNat_rp_hh  (nid0 : Nat) (l : List LruNode) (e : LruNode) (hn : noDupNat (l.map (·.nid))) (hm : e ∈ l) (hk : e.nid = nid0) : List.length  (removeNode nid0 l) + List.length  [e] = List.length  l := by
  rw [noDupNat_n_hh] at hn; exact List_length_removeNode_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeNode_noDupNat_rp_hh => List.length  (removeNode nid0 l), e ∈ l
--auto
theorem hm (x : Nat) (l : List Nat) : hasId x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [hasId]
  | cons a t ih => simp only [hasId, List.mem_cons]; split
                   · rename_i c; have c : a = x := by simpa using c
                     simp [c]
                   · rename_i c; have c : ¬ a = x := by simpa using c
                     rw [ih]; exact ⟨Or.inr, fun z => z.resolve_left (fun e => c e.symm)⟩
theorem nn (l : List Nat) : noDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons a t ih => simp only [noDupNat, List.nodup_cons, ih, ← hm, Bool.not_eq_true]
theorem lt (n : Nat) (l : List Nat) : allLt n l ↔ ∀ x ∈ l, x < n := by
  induction l with
  | nil => simp [allLt]
  | cons a t ih => simp only [allLt, ih, List.forall_mem_cons]
theorem ni (l : List LruNode) : nodeIds l = l.map (·.nid) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [nodeIds, ih, List.map_cons]
theorem cp (l m : List Nat) (h : ∀ a, l.count a = m.count a) : l.Perm m := List.perm_iff_count.2 h
theorem tr (s : LruState) (h : ValidLru s) (l : List Nat) (p : l.Perm (allLruIds s)) : noDupNat l ∧ allLt s.totalNodes l :=
  ⟨(nn _).2 (p.nodup_iff.2 ((nn _).1 h.2.2.1)), (lt _ _).2 (fun x m => (lt _ _).1 h.2.2.2 x (p.mem_iff.1 m))⟩
theorem rn (n : Nat) (l : List LruNode) (h : hasNode n l = true) : (l.map (·.nid)).Perm (n :: (removeNode n l).map (·.nid)) := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [hasNode] at h; simp only [removeNode]; split at h
                   · rename_i c; rw [if_pos c]; have c : a.nid = n := by simpa using c
                     rw [List.map_cons, c]
                   · rename_i c; rw [if_neg c]; exact ((ih h).cons a.nid).trans (List.Perm.swap _ _ _)
theorem mk (n : Nat) (l : List LruNode) : (markNodeRef n l).map (·.nid) = l.map (·.nid) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [markNodeRef]; split
                   · rfl
                   · simp only [List.map_cons, ih]
theorem ra (k : Nat) : ∀ s, rangeNatAux s k = List.range' s k := by
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih => intro s; simp only [rangeNatAux, ih]; rfl
theorem ii (n : Nat) : ValidLru (initLru n) := by
  refine ⟨by simp only [initLru]; omega, ?_, ?_, ?_⟩
  · simp [initLru, rangeNat, ra]
  · show noDupNat (rangeNatAux 0 (max 1 n)); rw [nn, ra]; exact List.nodup_range'
  · show allLt (max 1 n) (rangeNatAux 0 (max 1 n)); rw [lt, ra]; intro x m; have := List.mem_range'_1.1 m; omega
--nohint hm
--nohint nn
--nohint lt
--nohint ni
--nohint cp
--nohint tr
--nohint rn
--nohint mk
--nohint ra
--nohint ii

set_option maxHeartbeats 0 in
theorem step_ok (s : LruState) (op : LruOp) (h : ValidLru s) : ValidLru (stepLru s op) := by
  have hv0 := h
  simp only [ValidLru] at h
  cases op <;> (try simp only [stepLru]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidLru]); (repeat' apply And.intro)))
  · omega
  · grind []
  · rename_i e; exact (tr s h _ (cp _ _ (fun a => by simp only [allLruIds, ni, e, List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons, List.count_nil]; omega))).1
  · rename_i e; exact (tr s h _ (cp _ _ (fun a => by simp only [allLruIds, ni, e, List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons, List.count_nil]; omega))).2
  · omega
  · grind []
  · rename_i e; exact (tr s h _ (cp _ _ (fun a => by simp only [allLruIds, ni, e, List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons, List.count_nil]; omega))).1
  · rename_i e; exact (tr s h _ (cp _ _ (fun a => by simp only [allLruIds, ni, e, List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons, List.count_nil]; omega))).2
  · omega
  · grind []
  · rename_i e; exact (tr s h _ (cp _ _ (fun a => by simp only [allLruIds, ni, e, List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons, List.count_nil]; omega))).1
  · rename_i e; exact (tr s h _ (cp _ _ (fun a => by simp only [allLruIds, ni, e, List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons, List.count_nil]; omega))).2
  · omega
  · grind [hasNode, removeNode, removeNode_mem, hasNode_ex_nid, hasNode_gx, removeNode_gm, removeNode_gk, removeNode_hasNode_gl, hasNode_app_or]
  · exact (tr s h _ (cp _ _ (fun a => by have q := (rn _ s.active (by assumption)).count_eq a; simp only [allLruIds, ni, List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons, List.count_nil] at q ⊢; omega))).1
  · exact (tr s h _ (cp _ _ (fun a => by have q := (rn _ s.active (by assumption)).count_eq a; simp only [allLruIds, ni, List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons, List.count_nil] at q ⊢; omega))).2
  · omega
  · grind [hasNode, removeNode, removeNode_mem, hasNode_ex_nid, hasNode_gx, removeNode_gm, removeNode_gk, removeNode_hasNode_gl, hasNode_app_or]
  · exact (tr s h _ (cp _ _ (fun a => by have q := (rn _ s.inactive (by assumption)).count_eq a; simp only [allLruIds, ni, List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons, List.count_nil] at q ⊢; omega))).1
  · exact (tr s h _ (cp _ _ (fun a => by have q := (rn _ s.inactive (by assumption)).count_eq a; simp only [allLruIds, ni, List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons, List.count_nil] at q ⊢; omega))).2
  · omega
  · grind [hasNode, markNodeRef, markNodeRef_len_le, markNodeRef_len_eq, hasNode_ex_nid, hasNode_gx, hasNode_app_or, markNodeRef_yw]
  · exact (tr s h _ (cp _ _ (fun a => by simp only [allLruIds, ni, mk]))).1
  · exact (tr s h _ (cp _ _ (fun a => by simp only [allLruIds, ni, mk]))).2
  · omega
  · grind [hasNode, removeNode, removeNode_mem, hasNode_ex_nid, hasNode_gx, removeNode_gm, removeNode_gk, removeNode_hasNode_gl, hasNode_app_or]
  · exact (tr s h _ (cp _ _ (fun a => by have q := (rn _ s.inactive (by assumption)).count_eq a; simp only [allLruIds, ni, List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons, List.count_nil] at q ⊢; omega))).1
  · exact (tr s h _ (cp _ _ (fun a => by have q := (rn _ s.inactive (by assumption)).count_eq a; simp only [allLruIds, ni, List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons, List.count_nil] at q ⊢; omega))).2
  · omega
  · grind []
  · rename_i e _; exact (tr s h _ (cp _ _ (fun a => by simp only [allLruIds, ni, e, List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons, List.count_nil]; omega))).1
  · rename_i e _; exact (tr s h _ (cp _ _ (fun a => by simp only [allLruIds, ni, e, List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons, List.count_nil]; omega))).2
  · omega
  · grind []
  · rename_i e _; exact (tr s h _ (cp _ _ (fun a => by simp only [allLruIds, ni, e, List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons, List.count_nil]; omega))).1
  · rename_i e _; exact (tr s h _ (cp _ _ (fun a => by simp only [allLruIds, ni, e, List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons, List.count_nil]; omega))).2
theorem run_ok (ops : List LruOp) : ∀ s, ValidLru s → ValidLru (runLru s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ (ii _)
  · grind [ValidLru, stepLru, hasId, noDupNat, allLt, nodeIds, hasNode, removeNode, markNodeRef, rangeNatAux, rangeNat, allLruIds, removeNode_mem, hasId_iff, hasId_f, hasId_app, markNodeRef_len_le, markNodeRef_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasNode_gx, removeNode_gm, removeNode_gk, removeNode_hasNode_gl, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, noDupNat_nodeIds_removeNode_id, noDupNat_nodeIds_markNodeRef_id, markNodeRef_yw, markNodeRef_noDupNat_yk, removeNode_noDupNat_ri]
  · grind [ValidLru, stepLru, hasId, noDupNat, allLt, nodeIds, hasNode, removeNode, markNodeRef, rangeNatAux, rangeNat, allLruIds, removeNode_mem, hasId_iff, hasId_f, hasId_app, markNodeRef_len_le, markNodeRef_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasNode_gx, removeNode_gm, removeNode_gk, removeNode_hasNode_gl, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, noDupNat_nodeIds_removeNode_id, noDupNat_nodeIds_markNodeRef_id, markNodeRef_yw, markNodeRef_noDupNat_yk, removeNode_noDupNat_ri]
  · (simp_all [hasId, noDupNat, allLt, nodeIds, hasNode, removeNode, markNodeRef, rangeNatAux, rangeNat, initLru, stepLru, runLru, allLruIds, ValidLru, lruWitnessOps, removeNode_mem, hasId_iff, hasId_f, hasId_app, markNodeRef_len_le, markNodeRef_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasNode_gx, removeNode_gm, removeNode_gk, removeNode_hasNode_gl, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, noDupNat_nodeIds_removeNode_id, noDupNat_nodeIds_markNodeRef_id, markNodeRef_yw, markNodeRef_noDupNat_yk, removeNode_noDupNat_ri]; done)
  · (simp_all [hasId, noDupNat, allLt, nodeIds, hasNode, removeNode, markNodeRef, rangeNatAux, rangeNat, initLru, stepLru, runLru, allLruIds, ValidLru, lruWitnessOps, removeNode_mem, hasId_iff, hasId_f, hasId_app, markNodeRef_len_le, markNodeRef_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasNode_gx, removeNode_gm, removeNode_gk, removeNode_hasNode_gl, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, noDupNat_nodeIds_removeNode_id, noDupNat_nodeIds_markNodeRef_id, markNodeRef_yw, markNodeRef_noDupNat_yk, removeNode_noDupNat_ri]; done)
  · (simp_all [hasId, noDupNat, allLt, nodeIds, hasNode, removeNode, markNodeRef, rangeNatAux, rangeNat, initLru, stepLru, runLru, allLruIds, ValidLru, lruWitnessOps, removeNode_mem, hasId_iff, hasId_f, hasId_app, markNodeRef_len_le, markNodeRef_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasNode_gx, removeNode_gm, removeNode_gk, removeNode_hasNode_gl, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, noDupNat_nodeIds_removeNode_id, noDupNat_nodeIds_markNodeRef_id, markNodeRef_yw, markNodeRef_noDupNat_yk, removeNode_noDupNat_ri]; done)
  · grind [ValidLru, stepLru, hasId, noDupNat, allLt, nodeIds, hasNode, removeNode, markNodeRef, rangeNatAux, rangeNat, allLruIds, removeNode_mem, hasId_iff, hasId_f, hasId_app, markNodeRef_len_le, markNodeRef_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasNode_gx, removeNode_gm, removeNode_gk, removeNode_hasNode_gl, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, noDupNat_nodeIds_removeNode_id, noDupNat_nodeIds_markNodeRef_id, markNodeRef_yw, markNodeRef_noDupNat_yk, removeNode_noDupNat_ri]
  · (simp_all [hasId, noDupNat, allLt, nodeIds, hasNode, removeNode, markNodeRef, rangeNatAux, rangeNat, initLru, stepLru, runLru, allLruIds, ValidLru, lruWitnessOps, removeNode_mem, hasId_iff, hasId_f, hasId_app, markNodeRef_len_le, markNodeRef_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasNode_gx, removeNode_gm, removeNode_gk, removeNode_hasNode_gl, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, noDupNat_nodeIds_removeNode_id, noDupNat_nodeIds_markNodeRef_id, markNodeRef_yw, markNodeRef_noDupNat_yk, removeNode_noDupNat_ri]; done)
  · (simp_all [hasId, noDupNat, allLt, nodeIds, hasNode, removeNode, markNodeRef, rangeNatAux, rangeNat, initLru, stepLru, runLru, allLruIds, ValidLru, lruWitnessOps, removeNode_mem, hasId_iff, hasId_f, hasId_app, markNodeRef_len_le, markNodeRef_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasNode_gx, removeNode_gm, removeNode_gk, removeNode_hasNode_gl, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, noDupNat_nodeIds_removeNode_id, noDupNat_nodeIds_markNodeRef_id, markNodeRef_yw, markNodeRef_noDupNat_yk, removeNode_noDupNat_ri]; done)
  · (simp_all [hasId, noDupNat, allLt, nodeIds, hasNode, removeNode, markNodeRef, rangeNatAux, rangeNat, initLru, stepLru, runLru, allLruIds, ValidLru, lruWitnessOps, removeNode_mem, hasId_iff, hasId_f, hasId_app, markNodeRef_len_le, markNodeRef_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasNode_gx, removeNode_gm, removeNode_gk, removeNode_hasNode_gl, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, noDupNat_nodeIds_removeNode_id, noDupNat_nodeIds_markNodeRef_id, markNodeRef_yw, markNodeRef_noDupNat_yk, removeNode_noDupNat_ri]; done)
  · (simp_all [hasId, noDupNat, allLt, nodeIds, hasNode, removeNode, markNodeRef, rangeNatAux, rangeNat, initLru, stepLru, runLru, allLruIds, ValidLru, lruWitnessOps, removeNode_mem, hasId_iff, hasId_f, hasId_app, markNodeRef_len_le, markNodeRef_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasNode_gx, removeNode_gm, removeNode_gk, removeNode_hasNode_gl, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, noDupNat_nodeIds_removeNode_id, noDupNat_nodeIds_markNodeRef_id, markNodeRef_yw, markNodeRef_noDupNat_yk, removeNode_noDupNat_ri]; done)
  · (simp_all [hasId, noDupNat, allLt, nodeIds, hasNode, removeNode, markNodeRef, rangeNatAux, rangeNat, initLru, stepLru, runLru, allLruIds, ValidLru, lruWitnessOps, removeNode_mem, hasId_iff, hasId_f, hasId_app, markNodeRef_len_le, markNodeRef_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasNode_gx, removeNode_gm, removeNode_gk, removeNode_hasNode_gl, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, noDupNat_nodeIds_removeNode_id, noDupNat_nodeIds_markNodeRef_id, markNodeRef_yw, markNodeRef_noDupNat_yk, removeNode_noDupNat_ri]; done)
  · (simp_all [hasId, noDupNat, allLt, nodeIds, hasNode, removeNode, markNodeRef, rangeNatAux, rangeNat, initLru, stepLru, runLru, allLruIds, ValidLru, lruWitnessOps, removeNode_mem, hasId_iff, hasId_f, hasId_app, markNodeRef_len_le, markNodeRef_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasNode_gx, removeNode_gm, removeNode_gk, removeNode_hasNode_gl, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, noDupNat_nodeIds_removeNode_id, noDupNat_nodeIds_markNodeRef_id, markNodeRef_yw, markNodeRef_noDupNat_yk, removeNode_noDupNat_ri]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLru]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, allLt, nodeIds, hasNode, removeNode, markNodeRef, rangeNatAux, rangeNat, allLruIds, removeNode_mem, hasId_iff, hasId_f, hasId_app, markNodeRef_len_le, markNodeRef_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasNode_gx, removeNode_gm, removeNode_gk, removeNode_hasNode_gl, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, noDupNat_nodeIds_removeNode_id, noDupNat_nodeIds_markNodeRef_id, markNodeRef_yw, markNodeRef_noDupNat_yk, removeNode_noDupNat_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLru]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, allLt, nodeIds, hasNode, removeNode, markNodeRef, rangeNatAux, rangeNat, allLruIds, removeNode_mem, hasId_iff, hasId_f, hasId_app, markNodeRef_len_le, markNodeRef_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasNode_gx, removeNode_gm, removeNode_gk, removeNode_hasNode_gl, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, noDupNat_nodeIds_removeNode_id, noDupNat_nodeIds_markNodeRef_id, markNodeRef_yw, markNodeRef_noDupNat_yk, removeNode_noDupNat_ri]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLru]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, allLt, nodeIds, hasNode, removeNode, markNodeRef, rangeNatAux, rangeNat, allLruIds, removeNode_mem, hasId_iff, hasId_f, hasId_app, markNodeRef_len_le, markNodeRef_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasNode_gx, removeNode_gm, removeNode_gk, removeNode_hasNode_gl, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, noDupNat_nodeIds_removeNode_id, noDupNat_nodeIds_markNodeRef_id, markNodeRef_yw, markNodeRef_noDupNat_yk, removeNode_noDupNat_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLru]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, allLt, nodeIds, hasNode, removeNode, markNodeRef, rangeNatAux, rangeNat, allLruIds, removeNode_mem, hasId_iff, hasId_f, hasId_app, markNodeRef_len_le, markNodeRef_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasNode_gx, removeNode_gm, removeNode_gk, removeNode_hasNode_gl, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, noDupNat_nodeIds_removeNode_id, noDupNat_nodeIds_markNodeRef_id, markNodeRef_yw, markNodeRef_noDupNat_yk, removeNode_noDupNat_ri]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLru]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, allLt, nodeIds, hasNode, removeNode, markNodeRef, rangeNatAux, rangeNat, allLruIds, removeNode_mem, hasId_iff, hasId_f, hasId_app, markNodeRef_len_le, markNodeRef_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasNode_gx, removeNode_gm, removeNode_gk, removeNode_hasNode_gl, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, noDupNat_nodeIds_removeNode_id, noDupNat_nodeIds_markNodeRef_id, markNodeRef_yw, markNodeRef_noDupNat_yk, removeNode_noDupNat_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLru]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, allLt, nodeIds, hasNode, removeNode, markNodeRef, rangeNatAux, rangeNat, allLruIds, removeNode_mem, hasId_iff, hasId_f, hasId_app, markNodeRef_len_le, markNodeRef_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasNode_gx, removeNode_gm, removeNode_gk, removeNode_hasNode_gl, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, noDupNat_nodeIds_removeNode_id, noDupNat_nodeIds_markNodeRef_id, markNodeRef_yw, markNodeRef_noDupNat_yk, removeNode_noDupNat_ri]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLru]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, allLt, nodeIds, hasNode, removeNode, markNodeRef, rangeNatAux, rangeNat, allLruIds, removeNode_mem, hasId_iff, hasId_f, hasId_app, markNodeRef_len_le, markNodeRef_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasNode_gx, removeNode_gm, removeNode_gk, removeNode_hasNode_gl, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, noDupNat_nodeIds_removeNode_id, noDupNat_nodeIds_markNodeRef_id, markNodeRef_yw, markNodeRef_noDupNat_yk, removeNode_noDupNat_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLru]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, allLt, nodeIds, hasNode, removeNode, markNodeRef, rangeNatAux, rangeNat, allLruIds, removeNode_mem, hasId_iff, hasId_f, hasId_app, markNodeRef_len_le, markNodeRef_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasNode_gx, removeNode_gm, removeNode_gk, removeNode_hasNode_gl, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, noDupNat_nodeIds_removeNode_id, noDupNat_nodeIds_markNodeRef_id, markNodeRef_yw, markNodeRef_noDupNat_yk, removeNode_noDupNat_ri]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLru]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, allLt, nodeIds, hasNode, removeNode, markNodeRef, rangeNatAux, rangeNat, allLruIds, removeNode_mem, hasId_iff, hasId_f, hasId_app, markNodeRef_len_le, markNodeRef_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasNode_gx, removeNode_gm, removeNode_gk, removeNode_hasNode_gl, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, noDupNat_nodeIds_removeNode_id, noDupNat_nodeIds_markNodeRef_id, markNodeRef_yw, markNodeRef_noDupNat_yk, removeNode_noDupNat_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLru]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, allLt, nodeIds, hasNode, removeNode, markNodeRef, rangeNatAux, rangeNat, allLruIds, removeNode_mem, hasId_iff, hasId_f, hasId_app, markNodeRef_len_le, markNodeRef_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasNode_gx, removeNode_gm, removeNode_gk, removeNode_hasNode_gl, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, noDupNat_nodeIds_removeNode_id, noDupNat_nodeIds_markNodeRef_id, markNodeRef_yw, markNodeRef_noDupNat_yk, removeNode_noDupNat_ri]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLru]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, allLt, nodeIds, hasNode, removeNode, markNodeRef, rangeNatAux, rangeNat, allLruIds, removeNode_mem, hasId_iff, hasId_f, hasId_app, markNodeRef_len_le, markNodeRef_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasNode_gx, removeNode_gm, removeNode_gk, removeNode_hasNode_gl, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, noDupNat_nodeIds_removeNode_id, noDupNat_nodeIds_markNodeRef_id, markNodeRef_yw, markNodeRef_noDupNat_yk, removeNode_noDupNat_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLru]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, allLt, nodeIds, hasNode, removeNode, markNodeRef, rangeNatAux, rangeNat, allLruIds, removeNode_mem, hasId_iff, hasId_f, hasId_app, markNodeRef_len_le, markNodeRef_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasNode_gx, removeNode_gm, removeNode_gk, removeNode_hasNode_gl, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, noDupNat_nodeIds_removeNode_id, noDupNat_nodeIds_markNodeRef_id, markNodeRef_yw, markNodeRef_noDupNat_yk, removeNode_noDupNat_ri]))
  · (with_reducible apply run_ok; first | (simp [ValidLru, initLru, hasId, noDupNat, allLt, nodeIds, hasNode, removeNode, markNodeRef, rangeNatAux, rangeNat, allLruIds, removeNode_mem, hasId_iff, hasId_f, hasId_app, markNodeRef_len_le, markNodeRef_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasNode_gx, removeNode_gm, removeNode_gk, removeNode_hasNode_gl, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, noDupNat_nodeIds_removeNode_id, noDupNat_nodeIds_markNodeRef_id, markNodeRef_yw, markNodeRef_noDupNat_yk, removeNode_noDupNat_ri]; done) | grind [ValidLru, initLru, hasId, noDupNat, allLt, nodeIds, hasNode, removeNode, markNodeRef, rangeNatAux, rangeNat, allLruIds, removeNode_mem, hasId_iff, hasId_f, hasId_app, markNodeRef_len_le, markNodeRef_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasNode_gx, removeNode_gm, removeNode_gk, removeNode_hasNode_gl, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, noDupNat_nodeIds_removeNode_id, noDupNat_nodeIds_markNodeRef_id, markNodeRef_yw, markNodeRef_noDupNat_yk, removeNode_noDupNat_ri] | (simp [ValidLru, initLru, hasId, noDupNat, allLt, nodeIds, hasNode, removeNode, markNodeRef, rangeNatAux, rangeNat, allLruIds, removeNode_mem, hasId_iff, hasId_f, hasId_app, markNodeRef_len_le, markNodeRef_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasNode_gx, removeNode_gm, removeNode_gk, removeNode_hasNode_gl, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, noDupNat_nodeIds_removeNode_id, noDupNat_nodeIds_markNodeRef_id, markNodeRef_yw, markNodeRef_noDupNat_yk, removeNode_noDupNat_ri]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
