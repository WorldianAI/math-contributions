/-
  AutoPrize (autoprize.org), problem linux-rcu-stall-gp-timeout-qsmask
  Accepted 2026-12-31, proof id 61219, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getNode_mem (k : Nat) (l : List RcuNode) (e : RcuNode) (h : getNode k l = some e) : e ∈ l ∧ e.rnpId = k := by
  induction l <;> first | grind [getNode] | grind (splits := 20) [getNode, Option.isSome]
theorem getNode_none (k : Nat) (l : List RcuNode) (h : getNode k l = none) : ∀ e ∈ l, e.rnpId ≠ k := by
  induction l <;> first | grind [getNode] | grind (splits := 20) [getNode, Option.isSome]
theorem getNode_isNone (k : Nat) (l : List RcuNode) (h : (getNode k l).isSome = false) : getNode k l = none := by
  induction l <;> first | grind [getNode, Option.isSome] | grind (splits := 20) [getNode, Option.isSome, Option.isSome]
theorem removeNat_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeNat k l) : x ∈ l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removeNat k l).length + 1 = l.length := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removeNat k l = l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removeNat k l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem NoDupNat_removeNat (k : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (removeNat k l) := by
  induction l <;> first | grind [removeNat, NoDupNat, removeNat_mem] | grind (splits := 20) [removeNat, NoDupNat, removeNat_mem, Option.isSome]
theorem removeNat_not (k : Nat) (l : List Nat) (h : NoDupNat l) : k ∉ removeNat k l := by
  induction l <;> first | grind [removeNat, NoDupNat, removeNat_mem] | grind (splits := 20) [removeNat, NoDupNat, removeNat_mem, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem setNode_len_le (id : Nat) (f : RcuNode → RcuNode) (l : List RcuNode) : (setNode id f l).length ≤ l.length := by
  induction l <;> first | grind [setNode] | grind (splits := 20) [setNode, Option.isSome]
theorem setNode_len_eq (id : Nat) (f : RcuNode → RcuNode) (l : List RcuNode) : (setNode id f l).length = l.length := by
  induction l <;> first | grind [setNode] | grind (splits := 20) [setNode, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getNode_gs (id : Nat) (l : List RcuNode) (x : RcuNode) (h : getNode id l = some x) : x ∈ l ∧ (x.rnpId == id) := by
  induction l <;> first | grind [getNode] | grind (splits := 20) [getNode, Option.isSome]
theorem getNode_gn (id : Nat) (l : List RcuNode) (h : getNode id l = none) : ∀ x ∈ l, ¬(x.rnpId == id) := by
  induction l <;> first | grind [getNode] | grind (splits := 20) [getNode, Option.isSome]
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
theorem noDupBool_n_hh (l : List Nat) : (noDupBool l = true) ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupBool]
  | cons a0 t ih => first | (simp only [noDupBool, List.nodup_cons, ih]; done) | grind [noDupBool, List.nodup_cons]
theorem NoDupNat_rnpId_ap_id (a : RcuNode) (l : List RcuNode) (h : NoDupNat (l.map (·.rnpId))) (h2 : ∀ x ∈ l, x.rnpId ≠ a.rnpId) : NoDupNat ((l ++ [a]).map (·.rnpId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem setNode_rnpId_s_hh (id : Nat) (f : RcuNode → RcuNode) (l : List RcuNode) (hf_f : ∀ x, (f x).rnpId = x.rnpId) : ((setNode id f l).map (·.rnpId)).Sublist (l.map (·.rnpId)) := by
  induction l with
  | nil => simp [setNode]
  | cons a0 t ih =>
    simp only [setNode, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_rnpId_setNode_id (id : Nat) (f : RcuNode → RcuNode) (l : List RcuNode) (hf_f : ∀ x, (f x).rnpId = x.rnpId) (h : NoDupNat (l.map (·.rnpId))) : NoDupNat ((setNode id f l).map (·.rnpId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (setNode_rnpId_s_hh id f l hf_f)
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
theorem NoDupNat_RcuNode_rnpId_uq_hh (l : List RcuNode) (hn : NoDupNat (l.map (·.rnpId))) (x y : RcuNode) (hx : x ∈ l) (hy : y ∈ l) (e : x.rnpId = y.rnpId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_RcuNode_rnpId_ax_hh (l : List RcuNode) (a : RcuNode) (hn : NoDupNat (l.map (·.rnpId))) (h : ∀ y ∈ l, y.rnpId ≠ a.rnpId) : NoDupNat ((l ++ [a]).map (·.rnpId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem noDupBool_RcuNode_rnpId_uq_hh (l : List RcuNode) (hn : noDupBool (l.map (·.rnpId)) = true) (x y : RcuNode) (hx : x ∈ l) (hy : y ∈ l) (e : x.rnpId = y.rnpId) : x = y := by
  rw [noDupBool_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem noDupBool_RcuNode_rnpId_ax_hh (l : List RcuNode) (a : RcuNode) (hn : noDupBool (l.map (·.rnpId)) = true) (h : ∀ y ∈ l, y.rnpId ≠ a.rnpId) : noDupBool ((l ++ [a]).map (·.rnpId)) = true := by
  rw [noDupBool_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem setNode_yw (id0 : Nat) (f0 : RcuNode → RcuNode) (l : List RcuNode) (x : RcuNode) (h : x ∈ setNode id0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.rnpId = id0 ∧ x = f0 y := by
  induction l with
  | nil => simp [setNode] at h
  | cons a0 t ih => simp only [setNode] at h; grind
theorem setNode_yz_hh (id0 : Nat) (f0 : RcuNode → RcuNode) (l : List RcuNode) (h : ∀ y ∈ l, y.rnpId ≠ id0) : setNode id0 f0 l = l := by
  induction l with
  | nil => simp [setNode]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [setNode, *]
theorem setNode_rnpId_yk_hh (id0 : Nat) (f0 : RcuNode → RcuNode) (l : List RcuNode) (hf : ∀ y, (f0 y).rnpId = y.rnpId) (hn : (l.map (·.rnpId)).Nodup) (x : RcuNode) (h : x ∈ setNode id0 f0 l) : (x ∈ l ∧ x.rnpId ≠ id0) ∨ ∃ y ∈ l, y.rnpId = id0 ∧ x = f0 y := by
  induction l with
  | nil => simp [setNode] at h
  | cons a0 t ih => have hz := setNode_yz_hh id0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [setNode] at h; grind
theorem setNode_getNode_fs (id0 : Nat) (f0 : RcuNode → RcuNode) (l : List RcuNode) (hf : ∀ y, (f0 y).rnpId = y.rnpId) : getNode id0 (setNode id0 f0 l) = (getNode id0 l).map f0 := by
  induction l with
  | nil => simp [setNode, getNode]
  | cons a0 t ih => by_cases c : a0.rnpId = id0 <;> simp [setNode, getNode, c, hf, ih]
theorem setNode_getNode_fo (id0 : Nat) (f0 : RcuNode → RcuNode) (l : List RcuNode) (j : Nat) (hf : ∀ y, (f0 y).rnpId = y.rnpId) (hj : j ≠ id0) : getNode j (setNode id0 f0 l) = getNode j l := by
  induction l with
  | nil => simp [setNode, getNode]
  | cons a0 t ih => by_cases c : a0.rnpId = id0 <;> by_cases c2 : a0.rnpId = j <;> first | (simp [setNode, getNode, c, c2, hf, ih]; done) | (simp [setNode, getNode, c, c2, hf, ih] <;> simp_all; done) | grind [setNode, getNode]
theorem setNode_NoDupNat_yi_hh (id0 : Nat) (f0 : RcuNode → RcuNode) (l : List RcuNode) (y : RcuNode) (hn : NoDupNat (l.map (·.rnpId))) (h : y ∈ l) : (y ∈ setNode id0 f0 l ∧ y.rnpId ≠ id0) ∨ (f0 y ∈ setNode id0 f0 l ∧ y.rnpId = id0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := setNode_yz_hh id0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.rnpId = id0
      · exact Or.inr ⟨by simp [setNode, c], c⟩
      · exact Or.inl ⟨by simp [setNode, c], c⟩
    · by_cases c : a0.rnpId = id0
      · have e : y.rnpId ≠ id0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [setNode, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [setNode, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [setNode, c, q.1], q.2⟩
grind_pattern setNode_NoDupNat_yi_hh => setNode id0 f0 l, y ∈ l
theorem setNode_noDupBool_yi_hh (id0 : Nat) (f0 : RcuNode → RcuNode) (l : List RcuNode) (y : RcuNode) (hn : noDupBool (l.map (·.rnpId)) = true) (h : y ∈ l) : (y ∈ setNode id0 f0 l ∧ y.rnpId ≠ id0) ∨ (f0 y ∈ setNode id0 f0 l ∧ y.rnpId = id0) := by
  rw [noDupBool_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := setNode_yz_hh id0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.rnpId = id0
      · exact Or.inr ⟨by simp [setNode, c], c⟩
      · exact Or.inl ⟨by simp [setNode, c], c⟩
    · by_cases c : a0.rnpId = id0
      · have e : y.rnpId ≠ id0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [setNode, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [setNode, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [setNode, c, q.1], q.2⟩
grind_pattern setNode_noDupBool_yi_hh => setNode id0 f0 l, y ∈ l
theorem setNode_NoDupNat_ye_hh (id0 : Nat) (f0 : RcuNode → RcuNode) (l : List RcuNode) (e x : RcuNode) (hf : ∀ y, (f0 y).rnpId = y.rnpId) (hn : NoDupNat (l.map (·.rnpId))) (hm : e ∈ l) (hk : e.rnpId = id0) (h : x ∈ setNode id0 f0 l) : (x ∈ l ∧ x.rnpId ≠ id0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases setNode_rnpId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_RcuNode_rnpId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern setNode_NoDupNat_ye_hh => x ∈ setNode id0 f0 l, e ∈ l
theorem setNode_noDupBool_ye_hh (id0 : Nat) (f0 : RcuNode → RcuNode) (l : List RcuNode) (e x : RcuNode) (hf : ∀ y, (f0 y).rnpId = y.rnpId) (hn : noDupBool (l.map (·.rnpId)) = true) (hm : e ∈ l) (hk : e.rnpId = id0) (h : x ∈ setNode id0 f0 l) : (x ∈ l ∧ x.rnpId ≠ id0) ∨ x = f0 e := by
  have q := hn; rw [noDupBool_n_hh] at q
  rcases setNode_rnpId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, noDupBool_RcuNode_rnpId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern setNode_noDupBool_ye_hh => x ∈ setNode id0 f0 l, e ∈ l
theorem setNode_NoDupNat_yk (id0 : Nat) (f0 : RcuNode → RcuNode) (l : List RcuNode) (hf : ∀ y, (f0 y).rnpId = y.rnpId) (hn : NoDupNat (l.map (·.rnpId))) (x : RcuNode) (h : x ∈ setNode id0 f0 l) : (x ∈ l ∧ x.rnpId ≠ id0) ∨ ∃ y ∈ l, y.rnpId = id0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact setNode_rnpId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem setNode_noDupBool_yk (id0 : Nat) (f0 : RcuNode → RcuNode) (l : List RcuNode) (hf : ∀ y, (f0 y).rnpId = y.rnpId) (hn : noDupBool (l.map (·.rnpId)) = true) (x : RcuNode) (h : x ∈ setNode id0 f0 l) : (x ∈ l ∧ x.rnpId ≠ id0) ∨ ∃ y ∈ l, y.rnpId = id0 ∧ x = f0 y := by
  rw [noDupBool_n_hh] at hn; exact setNode_rnpId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getNode_pk_hh (id0 : Nat) (l : List RcuNode) (e : RcuNode) (h : getNode id0 l = some e) : e ∈ l ∧ (e.rnpId == id0) := by
  induction l generalizing e with
  | nil => simp [getNode] at h
  | cons a0 t ih => first | grind [getNode] | (simp only [getNode] at h; (repeat' split at h) <;> grind)
grind_pattern getNode_pk_hh => getNode id0 l, some e
theorem getNode_pk (id0 : Nat) (l : List RcuNode) (e : RcuNode) (h : getNode id0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getNode] at h
  | cons a0 t ih => first | grind [getNode] | (simp only [getNode] at h; (repeat' split at h) <;> grind)
theorem setNode_mp_hh (id0 : Nat) (f0 : RcuNode → RcuNode) (l : List RcuNode) : setNode id0 f0 l = l.map (fun y => (if y.rnpId == id0 then f0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [setNode, List.map_cons, ih]
theorem setNode_mp_e_hh (id0 : Nat) (f0 : RcuNode → RcuNode) (l : List RcuNode) (x : RcuNode) (h : x ∈ setNode id0 f0 l) : ∃ y ∈ l, x = (if y.rnpId == id0 then f0 y else y) := by
  rw [setNode_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern setNode_mp_e_hh => x ∈ setNode id0 f0 l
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
def cn (g : RcuNode → Nat) : List RcuNode → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : RcuNode → Nat) (l : List RcuNode) (x : RcuNode) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem uo (i : Nat) (f : RcuNode → RcuNode) (l : List RcuNode) (h : i ∉ l.map (·.rnpId)) : setNode i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [setNode]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem ku (i : Nat) (f : RcuNode → RcuNode) (l : List RcuNode) (p : RcuNode) (h : getNode i l = some p) (n : NoDupNat (l.map (·.rnpId))) (hk : (f p).rnpId = p.rnpId) : (p ∈ l ∧ p.rnpId = i) ∧ (setNode i f l).map (·.rnpId) = l.map (·.rnpId) ∧ (∀ x ∈ setNode i f l, x = f p ∨ (x ∈ l ∧ x.rnpId ≠ i)) ∧ (∀ g : RcuNode → Nat, cn g (setNode i f l) + g p = cn g l + g (f p)) ∧ getNode i (setNode i f l) = some (f p) ∧ f p ∈ setNode i f l ∧ ∀ y ∈ l, y.rnpId ≠ i → y ∈ setNode i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getNode] at h; simp only [setNode]; split at h
    · rename_i z; cases h; have z' : p.rnpId = i := by simpa using z
      rw [if_pos z, uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [getNode]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.rnpId ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [getNode]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem gn (i : Nat) (l : List RcuNode) (h : getNode i l = none) : ∀ r ∈ l, r.rnpId ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getNode] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List RcuNode) (h : getNode i l = none) : i ∉ l.map (·.rnpId) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem aq (l : List RcuNode) (a : List Nat) : l.foldl (fun acc n => acc ++ n.qsmask) a = [] ↔ a = [] ∧ ∀ n ∈ l, n.qsmask = [] := by
  induction l generalizing a with
  | nil => simp
  | cons b t ih => simp only [List.foldl_cons, ih, List.append_eq_nil_iff, List.mem_cons, forall_eq_or_imp, and_assoc]
theorem aq0 (l : List RcuNode) : allQsCpus l = [] ↔ ∀ n ∈ l, n.qsmask = [] := (aq l []).trans ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
theorem rn (x : Nat) (l : List Nat) : (removeNat x l).Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a t ih => simp only [removeNat]; split
                   · exact List.sublist_cons_self _ _
                   · exact ih.cons₂ _
theorem nb (l : List Nat) (h : noDupBool l = true) : NoDupNat l := by
  induction l with
  | nil => trivial
  | cons a t ih => simp only [noDupBool, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h; exact ⟨fun m => h.1 a m rfl, ih h.2⟩
theorem step_ok (s : RcuStallState) (o : RcuStallOp) (h : ValidRcuStall s) : ValidRcuStall (stepRcuStall s o) := by
  have ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases o with
  | addNode i c =>
    simp only [stepRcuStall]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false, List.isEmpty_iff] at z; obtain ⟨⟨⟨z1, z2⟩, z3⟩, z4⟩ := z
      refine ⟨h1, by (try dsimp only); rw [List.map_append]; exact na _ _ h2 (gk _ _ (oi _ (Bool.eq_false_iff.2 z2))), fun x m => ?_, h4, fun k x m => ?_, h6⟩ <;> rcases List.mem_append.1 m with m | m
      · exact h3 x m
      · rw [List.mem_singleton.1 m]; exact ⟨z3, nb _ z4, trivial, fun c m => (by cases m)⟩
      · exact h5 k x m
      · rw [List.mem_singleton.1 m]
  | startGp =>
    simp only [stepRcuStall]; split
    · exact h
    · refine ⟨h1, by (try dsimp only); rw [List.map_map]; exact h2, fun x m => ?_, fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩, fun k => (by cases k), h6⟩
      obtain ⟨y, m, q⟩ := List.mem_map.1 m; rw [← q]; have w := h3 y m; exact ⟨w.1, w.2.1, w.2.1, fun c m => m⟩
  | reportQs i c =>
    simp only [stepRcuStall]; split
    · exact h
    · rename_i r; split
      · exact h
      · rename_i n e; split
        · exact h
        · obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku i (fun x => { x with qsmask := removeNat c x.qsmask }) _ n e h2 rfl
          refine ⟨h1, by (try dsimp only); rw [a2]; exact h2, fun x m => ?_, h4, fun k => absurd (by rw [show s.gpRunning = false from k]; rfl) r, h6⟩
          rcases a3 x m with q | q
          · rw [q]; have w := h3 n a1; exact ⟨w.1, w.2.1, ns _ _ w.2.2.1 (rn _ _), fun d m => w.2.2.2 d ((rn _ _).subset m)⟩
          · exact h3 x q.1
  | advanceJiffies d => exact ⟨h1, h2, h3, fun k => ⟨Nat.le_trans (h4 k).1 (Nat.le_add_right _ _), (h4 k).2⟩, h5, h6⟩
  | checkCpuStall =>
    simp only [stepRcuStall]; split
    · exact h
    · rename_i r; have r : s.gpRunning = true := by simpa using r
      have w := h4 r; split
      · exact h
      · split
        · exact h
        · rename_i z y; refine ⟨h1, h2, h3, fun _ => ⟨w.1, by (try dsimp only); omega⟩, h5, fun x m => ?_⟩
          rcases List.mem_append.1 m with m | m
          · exact h6 x m
          · rw [List.mem_singleton.1 m]; exact ⟨fun e => y (by have e : allQsCpus s.nodes = [] := e; rw [e]; rfl), by (try dsimp only); omega⟩
  | completeGp =>
    simp only [stepRcuStall]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false, List.isEmpty_iff] at z
      exact ⟨h1, h2, h3, fun k => (by cases k), fun _ => (aq0 _).1 z.2, h6⟩
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint cn
--nohint ca
--nohint uo
--nohint ku
--nohint gn
--nohint gk
--nohint aq
--nohint aq0
--nohint rn
--nohint nb



theorem run_ok (ops : List RcuStallOp) : ∀ s, ValidRcuStall s → ValidRcuStall (runRcuStall s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRcuStall, initRcuStall, NoDupNat, noDupBool, removeNat, getNode, setNode, allQsCpus, rejStall, getNode_mem, getNode_none, getNode_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setNode_len_le, setNode_len_eq, NoDupNat_app, NoDupNat_cat, getNode_gs, getNode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_rnpId_ap_id, NoDupNat_rnpId_setNode_id, setNode_yw, setNode_getNode_fs, setNode_getNode_fo, setNode_NoDupNat_yk, setNode_noDupBool_yk, getNode_pk]; done) | grind [ValidRcuStall, initRcuStall, NoDupNat, noDupBool, removeNat, getNode, setNode, allQsCpus, rejStall, getNode_mem, getNode_none, getNode_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setNode_len_le, setNode_len_eq, NoDupNat_app, NoDupNat_cat, getNode_gs, getNode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_rnpId_ap_id, NoDupNat_rnpId_setNode_id, setNode_yw, setNode_getNode_fs, setNode_getNode_fo, setNode_NoDupNat_yk, setNode_noDupBool_yk, getNode_pk] | (simp [ValidRcuStall, initRcuStall, NoDupNat, noDupBool, removeNat, getNode, setNode, allQsCpus, rejStall, getNode_mem, getNode_none, getNode_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setNode_len_le, setNode_len_eq, NoDupNat_app, NoDupNat_cat, getNode_gs, getNode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_rnpId_ap_id, NoDupNat_rnpId_setNode_id, setNode_yw, setNode_getNode_fs, setNode_getNode_fo, setNode_NoDupNat_yk, setNode_noDupBool_yk, getNode_pk]; omega))
  · grind [ValidRcuStall, stepRcuStall, NoDupNat, noDupBool, removeNat, getNode, setNode, allQsCpus, rejStall, getNode_mem, getNode_none, getNode_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setNode_len_le, setNode_len_eq, NoDupNat_app, NoDupNat_cat, getNode_gs, getNode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_rnpId_ap_id, NoDupNat_rnpId_setNode_id, setNode_yw, setNode_getNode_fs, setNode_getNode_fo, setNode_NoDupNat_yk, setNode_noDupBool_yk, getNode_pk]
  · (simp_all [NoDupNat, noDupBool, removeNat, getNode, setNode, allQsCpus, initRcuStall, rejStall, stepRcuStall, runRcuStall, ValidRcuStall, rcuStallWitness, getNode_mem, getNode_none, getNode_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setNode_len_le, setNode_len_eq, NoDupNat_app, NoDupNat_cat, getNode_gs, getNode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_rnpId_ap_id, NoDupNat_rnpId_setNode_id, setNode_yw, setNode_getNode_fs, setNode_getNode_fo, setNode_NoDupNat_yk, setNode_noDupBool_yk, getNode_pk]; done)
  · (simp_all [NoDupNat, noDupBool, removeNat, getNode, setNode, allQsCpus, initRcuStall, rejStall, stepRcuStall, runRcuStall, ValidRcuStall, rcuStallWitness, getNode_mem, getNode_none, getNode_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setNode_len_le, setNode_len_eq, NoDupNat_app, NoDupNat_cat, getNode_gs, getNode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_rnpId_ap_id, NoDupNat_rnpId_setNode_id, setNode_yw, setNode_getNode_fs, setNode_getNode_fo, setNode_NoDupNat_yk, setNode_noDupBool_yk, getNode_pk]; done)
  · (simp_all [NoDupNat, noDupBool, removeNat, getNode, setNode, allQsCpus, initRcuStall, rejStall, stepRcuStall, runRcuStall, ValidRcuStall, rcuStallWitness, getNode_mem, getNode_none, getNode_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setNode_len_le, setNode_len_eq, NoDupNat_app, NoDupNat_cat, getNode_gs, getNode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_rnpId_ap_id, NoDupNat_rnpId_setNode_id, setNode_yw, setNode_getNode_fs, setNode_getNode_fo, setNode_NoDupNat_yk, setNode_noDupBool_yk, getNode_pk]; done)
  · rename_i h r m q; simp only [stepRcuStall]; rw [if_pos (by simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.isEmpty_iff]; exact Or.inr fun e => q ((aq0 _).1 e _ m))]; exact r
  · rename_i h r m q; simp only [stepRcuStall]; rw [if_pos (by simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.isEmpty_iff]; exact Or.inr fun e => q ((aq0 _).1 e _ m))]; rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
