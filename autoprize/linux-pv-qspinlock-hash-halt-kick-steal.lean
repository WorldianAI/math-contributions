/-
  AutoPrize (autoprize.org), problem linux-pv-qspinlock-hash-halt-kick-steal
  Accepted 2026-12-31, proof id 61196, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getNode_mem (k : Nat) (l : List PvNode) (e : PvNode) (h : getNode k l = some e) : e ∈ l ∧ e.cpu = k := by
  induction l <;> first | grind [getNode] | grind (splits := 20) [getNode, Option.isSome]
theorem getNode_none (k : Nat) (l : List PvNode) (h : getNode k l = none) : ∀ e ∈ l, e.cpu ≠ k := by
  induction l <;> first | grind [getNode] | grind (splits := 20) [getNode, Option.isSome]
theorem getNode_isNone (k : Nat) (l : List PvNode) (h : (getNode k l).isSome = false) : getNode k l = none := by
  induction l <;> first | grind [getNode, Option.isSome] | grind (splits := 20) [getNode, Option.isSome, Option.isSome]
theorem removeCid_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeCid k l) : x ∈ l := by
  induction l <;> first | grind [removeCid] | grind (splits := 20) [removeCid, Option.isSome]
theorem removeCid_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removeCid k l).length + 1 = l.length := by
  induction l <;> first | grind [removeCid] | grind (splits := 20) [removeCid, Option.isSome]
theorem removeCid_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removeCid k l = l := by
  induction l <;> first | grind [removeCid] | grind (splits := 20) [removeCid, Option.isSome]
theorem removeCid_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removeCid k l := by
  induction l <;> first | grind [removeCid] | grind (splits := 20) [removeCid, Option.isSome]
theorem NoDupNat_removeCid (k : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (removeCid k l) := by
  induction l <;> first | grind [removeCid, NoDupNat, removeCid_mem] | grind (splits := 20) [removeCid, NoDupNat, removeCid_mem, Option.isSome]
theorem removeCid_not (k : Nat) (l : List Nat) (h : NoDupNat l) : k ∉ removeCid k l := by
  induction l <;> first | grind [removeCid, NoDupNat, removeCid_mem] | grind (splits := 20) [removeCid, NoDupNat, removeCid_mem, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem setNodeSt_len_le (cid : Nat) (st : PvState) (l : List PvNode) : (setNodeSt cid st l).length ≤ l.length := by
  induction l <;> first | grind [setNodeSt] | grind (splits := 20) [setNodeSt, Option.isSome]
theorem setNodeSt_len_eq (cid : Nat) (st : PvState) (l : List PvNode) : (setNodeSt cid st l).length = l.length := by
  induction l <;> first | grind [setNodeSt] | grind (splits := 20) [setNodeSt, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getNode_gs (cid : Nat) (l : List PvNode) (x : PvNode) (h : getNode cid l = some x) : x ∈ l ∧ (x.cpu == cid) := by
  induction l <;> first | grind [getNode] | grind (splits := 20) [getNode, Option.isSome]
theorem getNode_gn (cid : Nat) (l : List PvNode) (h : getNode cid l = none) : ∀ x ∈ l, ¬(x.cpu == cid) := by
  induction l <;> first | grind [getNode] | grind (splits := 20) [getNode, Option.isSome]
theorem removeCid_gm (cid : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeCid cid l) : x ∈ l := by
  induction l <;> first | grind [removeCid] | grind (splits := 20) [removeCid, Option.isSome]
theorem removeCid_gk (cid : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hc : ¬(x == cid)) : x ∈ removeCid cid l := by
  induction l <;> first | grind [removeCid] | grind (splits := 20) [removeCid, Option.isSome]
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
theorem NoDupNat_cpu_ap_id (a : PvNode) (l : List PvNode) (h : NoDupNat (l.map (·.cpu))) (h2 : ∀ x ∈ l, x.cpu ≠ a.cpu) : NoDupNat ((l ++ [a]).map (·.cpu)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem setNodeSt_cpu_s_hh (cid : Nat) (st : PvState) (l : List PvNode) : ((setNodeSt cid st l).map (·.cpu)).Sublist (l.map (·.cpu)) := by
  induction l with
  | nil => simp [setNodeSt]
  | cons a0 t ih =>
    simp only [setNodeSt, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_cpu_setNodeSt_id (cid : Nat) (st : PvState) (l : List PvNode) (h : NoDupNat (l.map (·.cpu))) : NoDupNat ((setNodeSt cid st l).map (·.cpu)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (setNodeSt_cpu_s_hh cid st l)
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
theorem NoDupNat_PvNode_cpu_uq_hh (l : List PvNode) (hn : NoDupNat (l.map (·.cpu))) (x y : PvNode) (hx : x ∈ l) (hy : y ∈ l) (e : x.cpu = y.cpu) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_PvNode_cpu_ax_hh (l : List PvNode) (a : PvNode) (hn : NoDupNat (l.map (·.cpu))) (h : ∀ y ∈ l, y.cpu ≠ a.cpu) : NoDupNat ((l ++ [a]).map (·.cpu)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem setNodeSt_yw (cid0 : Nat) (st0 : PvState) (l : List PvNode) (x : PvNode) (h : x ∈ setNodeSt cid0 st0 l) : x ∈ l ∨ ∃ y ∈ l, y.cpu = cid0 ∧ x = (fun w1 : PvNode => { w1 with st := st0 }) y := by
  induction l with
  | nil => simp [setNodeSt] at h
  | cons a0 t ih => simp only [setNodeSt] at h; grind
theorem setNodeSt_yz_hh (cid0 : Nat) (st0 : PvState) (l : List PvNode) (h : ∀ y ∈ l, y.cpu ≠ cid0) : setNodeSt cid0 st0 l = l := by
  induction l with
  | nil => simp [setNodeSt]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [setNodeSt, *]
theorem setNodeSt_cpu_yk_hh (cid0 : Nat) (st0 : PvState) (l : List PvNode) (hf : ∀ y, ((fun w1 : PvNode => { w1 with st := st0 }) y).cpu = y.cpu) (hn : (l.map (·.cpu)).Nodup) (x : PvNode) (h : x ∈ setNodeSt cid0 st0 l) : (x ∈ l ∧ x.cpu ≠ cid0) ∨ ∃ y ∈ l, y.cpu = cid0 ∧ x = (fun w1 : PvNode => { w1 with st := st0 }) y := by
  induction l with
  | nil => simp [setNodeSt] at h
  | cons a0 t ih => have hz := setNodeSt_yz_hh cid0 st0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [setNodeSt] at h; grind
theorem setNodeSt_getNode_fs (cid0 : Nat) (st0 : PvState) (l : List PvNode) (hf : ∀ y, ((fun w1 : PvNode => { w1 with st := st0 }) y).cpu = y.cpu) : getNode cid0 (setNodeSt cid0 st0 l) = (getNode cid0 l).map (fun w1 : PvNode => { w1 with st := st0 }) := by
  induction l with
  | nil => simp [setNodeSt, getNode]
  | cons a0 t ih => by_cases c : a0.cpu = cid0 <;> simp [setNodeSt, getNode, c, hf, ih]
theorem setNodeSt_getNode_fo (cid0 : Nat) (st0 : PvState) (l : List PvNode) (j : Nat) (hf : ∀ y, ((fun w1 : PvNode => { w1 with st := st0 }) y).cpu = y.cpu) (hj : j ≠ cid0) : getNode j (setNodeSt cid0 st0 l) = getNode j l := by
  induction l with
  | nil => simp [setNodeSt, getNode]
  | cons a0 t ih => by_cases c : a0.cpu = cid0 <;> by_cases c2 : a0.cpu = j <;> first | (simp [setNodeSt, getNode, c, c2, hf, ih]; done) | (simp [setNodeSt, getNode, c, c2, hf, ih] <;> simp_all; done) | grind [setNodeSt, getNode]
theorem setNodeSt_NoDupNat_yi_hh (cid0 : Nat) (st0 : PvState) (l : List PvNode) (y : PvNode) (hn : NoDupNat (l.map (·.cpu))) (h : y ∈ l) : (y ∈ setNodeSt cid0 st0 l ∧ y.cpu ≠ cid0) ∨ ((fun w1 : PvNode => { w1 with st := st0 }) y ∈ setNodeSt cid0 st0 l ∧ y.cpu = cid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := setNodeSt_yz_hh cid0 st0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.cpu = cid0
      · exact Or.inr ⟨by simp [setNodeSt, c], c⟩
      · exact Or.inl ⟨by simp [setNodeSt, c], c⟩
    · by_cases c : a0.cpu = cid0
      · have e : y.cpu ≠ cid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [setNodeSt, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [setNodeSt, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [setNodeSt, c, q.1], q.2⟩
grind_pattern setNodeSt_NoDupNat_yi_hh => setNodeSt cid0 st0 l, y ∈ l
theorem setNodeSt_NoDupNat_ye_hh (cid0 : Nat) (st0 : PvState) (l : List PvNode) (e x : PvNode) (hf : ∀ y, ((fun w1 : PvNode => { w1 with st := st0 }) y).cpu = y.cpu) (hn : NoDupNat (l.map (·.cpu))) (hm : e ∈ l) (hk : e.cpu = cid0) (h : x ∈ setNodeSt cid0 st0 l) : (x ∈ l ∧ x.cpu ≠ cid0) ∨ x = (fun w1 : PvNode => { w1 with st := st0 }) e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases setNodeSt_cpu_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_PvNode_cpu_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern setNodeSt_NoDupNat_ye_hh => x ∈ setNodeSt cid0 st0 l, e ∈ l
theorem setNodeSt_NoDupNat_yk (cid0 : Nat) (st0 : PvState) (l : List PvNode) (hf : ∀ y, ((fun w1 : PvNode => { w1 with st := st0 }) y).cpu = y.cpu) (hn : NoDupNat (l.map (·.cpu))) (x : PvNode) (h : x ∈ setNodeSt cid0 st0 l) : (x ∈ l ∧ x.cpu ≠ cid0) ∨ ∃ y ∈ l, y.cpu = cid0 ∧ x = (fun w1 : PvNode => { w1 with st := st0 }) y := by
  rw [NoDupNat_n_hh] at hn; exact setNodeSt_cpu_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getNode_pk_hh (cid0 : Nat) (l : List PvNode) (e : PvNode) (h : getNode cid0 l = some e) : e ∈ l ∧ (e.cpu == cid0) := by
  induction l generalizing e with
  | nil => simp [getNode] at h
  | cons a0 t ih => first | grind [getNode] | (simp only [getNode] at h; (repeat' split at h) <;> grind)
grind_pattern getNode_pk_hh => getNode cid0 l, some e
theorem getNode_pk (cid0 : Nat) (l : List PvNode) (e : PvNode) (h : getNode cid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getNode] at h
  | cons a0 t ih => first | grind [getNode] | (simp only [getNode] at h; (repeat' split at h) <;> grind)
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
theorem bq (a b : PvState) : (a == b) = decide (a = b) := by cases a <;> cases b <;> rfl
def UU (i : Nat) (f : PvNode → PvNode) : List PvNode → List PvNode | [] => [] | n :: ns => (if n.cpu == i then f n else n) :: UU i f ns
theorem su (i : Nat) (t : PvState) (l : List PvNode) : setNodeSt i t l = UU i (fun n => { n with st := t }) l := by
  induction l with
  | nil => rfl
  | cons a r ih => simp only [setNodeSt, UU, ih]
def cn (g : PvNode → Nat) : List PvNode → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : PvNode → Nat) (l : List PvNode) (x : PvNode) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem uo (i : Nat) (f : PvNode → PvNode) (l : List PvNode) (h : i ∉ l.map (·.cpu)) : UU i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [UU]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem ku (i : Nat) (f : PvNode → PvNode) (l : List PvNode) (p : PvNode) (h : getNode i l = some p) (n : NoDupNat (l.map (·.cpu))) (hk : (f p).cpu = p.cpu) : (p ∈ l ∧ p.cpu = i) ∧ (UU i f l).map (·.cpu) = l.map (·.cpu) ∧ (∀ x ∈ UU i f l, x = f p ∨ (x ∈ l ∧ x.cpu ≠ i)) ∧ (∀ g : PvNode → Nat, cn g (UU i f l) + g p = cn g l + g (f p)) ∧ getNode i (UU i f l) = some (f p) ∧ f p ∈ UU i f l ∧ ∀ y ∈ l, y.cpu ≠ i → y ∈ UU i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getNode] at h; simp only [UU]; split at h
    · rename_i z; cases h; have z' : p.cpu = i := by simpa using z
      rw [if_pos z, uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [getNode]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.cpu ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [getNode]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem gn (i : Nat) (l : List PvNode) (h : getNode i l = none) : ∀ r ∈ l, r.cpu ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getNode] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List PvNode) (h : getNode i l = none) : i ∉ l.map (·.cpu) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem mf (l : List PvNode) (h : NoDupNat (l.map (·.cpu))) (d : PvNode) (m : d ∈ l) : getNode d.cpu l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [getNode]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
theorem go (x i : Nat) (f : PvNode → PvNode) (hf : ∀ n, (f n).cpu = n.cpu) (l : List PvNode) (n : x ≠ i) : getNode x (UU i f l) = getNode x l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [getNode, UU]; by_cases z : a.cpu = i
                   · rw [if_pos (show (a.cpu == i) = true by simpa using z), if_neg (by simp only [hf, beq_iff_eq]; omega), if_neg (by simp only [beq_iff_eq]; omega)]; exact ih
                   · rw [if_neg (show ¬ (a.cpu == i) = true by simpa using z), ih]
def H1 (x : PvState) : Nat := if x == .holder then 1 else 0
theorem ch (l : List PvNode) : countHolders l = cn (fun n => H1 n.st) l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [countHolders, List.filter_cons, cn, H1] at *; cases e : (a.st == PvState.holder) <;> simp only [if_true, Bool.false_eq_true, if_false, List.length_cons] <;> omega
def K (s : PvQspinState) : Prop := ValidPvQspin s ∧ ∀ c ∈ s.waitQueue, ∃ n ∈ s.nodes, n.cpu = c
theorem mk (s : PvQspinState) (h : K s) (i : Nat) (p : PvNode) (e : getNode i s.nodes = some p) (t : PvState) (O : Option Nat) (Q H : List Nat) (nq : NoDupNat Q) (nh : NoDupNat H)
    (ct : (if O.isSome then 1 else 0) + H1 p.st = (if s.owner.isSome then 1 else 0) + H1 t)
    (ow : ∀ c, O = some c → c ∉ Q ∧ ((c = i ∧ t = .holder) ∨ (c ≠ i ∧ s.owner = some c)))
    (hh : ∀ c ∈ H, Q.head? = some c)
    (me : (t = .holder ↔ O = some i) ∧ (t = .pvHashed ↔ i ∈ H) ∧ (isQueuedSt t ↔ i ∈ Q))
    (ot : ∀ x, x ≠ i → (O = some x ↔ s.owner = some x) ∧ (x ∈ H ↔ x ∈ s.hashTable) ∧ (x ∈ Q ↔ x ∈ s.waitQueue)) (a b c d r : Nat) : K ⟨setNodeSt i t s.nodes, O, Q, H, a, b, c, d, r⟩ := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩ := h; obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku i (fun n => { n with st := t }) _ p e h1 rfl
  rw [su]; have c1 := a4 (fun n => H1 n.st); rw [ch] at h4; dsimp only at c1
  refine ⟨⟨by (try dsimp only); rw [a2]; exact h1, nq, nh, by (try dsimp only); rw [ch]; omega, fun c k => ⟨(ow c k).1, ?_⟩, hh, fun x m => ?_⟩, fun c m => ?_⟩
  · rcases (ow c k).2 with ⟨q1, q2⟩ | ⟨q1, q2⟩
    · exact ⟨_, a6, a0.trans q1.symm, q2⟩
    · obtain ⟨n, n1, n2, n3⟩ := (h5 c q2).2; exact ⟨n, a7 n n1 (by rw [n2]; exact q1), n2, n3⟩
  · rcases a3 x m with q | q
    · rw [q]; (try dsimp only); rw [a0]; exact me
    · have w := h7 x q.1; have o := ot _ q.2; exact ⟨w.1.trans o.1.symm, w.2.1.trans o.2.1.symm, w.2.2.trans o.2.2.symm⟩
  · by_cases z : c = i
    · exact ⟨_, a6, a0.trans z.symm⟩
    · obtain ⟨n, n1, n2⟩ := h8 c ((ot c z).2.2.1 m); exact ⟨n, a7 n n1 (by rw [n2]; exact z), n2⟩
theorem hq (s : PvQspinState) (h : ValidPvQspin s) (i : Nat) (z : s.waitQueue.head? = some i) (n : i ∉ s.hashTable) : s.hashTable = [] := by
  have h6 := h.2.2.2.2.2.1; cases e : s.hashTable with
  | nil => rfl
  | cons a t => have w := h6 a (by rw [e]; simp)
                rw [z] at w; cases w; exact absurd (by rw [e]; simp) n
theorem hs (s : PvQspinState) (h : ValidPvQspin s) (i : Nat) (z : s.waitQueue.head? = some i) (n : i ∈ s.hashTable) : s.hashTable = [i] := by
  have h6 := h.2.2.2.2.2.1; have h3 := h.2.2.1; cases e : s.hashTable with
  | nil => rw [e] at n; cases n
  | cons a t => have w := h6 a (by rw [e]; simp)
                rw [z] at w; cases w; cases t with
                | nil => rfl
                | cons b u => have w := h6 b (by rw [e]; simp)
                              rw [z] at w; cases w; rw [e] at h3; exact absurd (by simp) h3.1
theorem nf (s : PvQspinState) (h : ValidPvQspin s) (i : Nat) (p : PvNode) (e : getNode i s.nodes = some p) : (p.st = .holder ↔ s.owner = some i) ∧ (p.st = .pvHashed ↔ i ∈ s.hashTable) ∧ (isQueuedSt p.st ↔ i ∈ s.waitQueue) := by
  have m := (ku i id _ p e h.1 rfl).1; have w := h.2.2.2.2.2.2 p m.1; rw [m.2] at w; exact w
theorem nQ {t : PvState} (h : t = .idle ∨ t = .holder) : ¬ isQueuedSt t := by
  rintro (k | k | k | k) <;> rw [k] at h <;> rcases h with h | h <;> cases h
theorem tk (s : PvQspinState) (h : K s) (i : Nat) (p : PvNode) (e : getNode i s.nodes = some p) (z : p.st = .idle) (y : s.owner = none) (a b c d r : Nat) : K ⟨setNodeSt i .holder s.nodes, some i, s.waitQueue, s.hashTable, a, b, c, d, r⟩ := by
  have ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩ := h; have W := nf s h.1 i p e; rw [z] at W
  have W2 : i ∉ s.hashTable := fun k => (by cases W.2.1.2 k)
  have W3 : i ∉ s.waitQueue := fun k => nQ (Or.inl rfl) (W.2.2.2 k)
  exact mk s h i p e _ _ _ _ h2 h3 (by rw [y, z]; rfl) (fun c k => by cases k; exact ⟨W3, Or.inl ⟨rfl, rfl⟩⟩) h6 ⟨⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun k => (by cases k), fun k => absurd k W2⟩, ⟨fun k => absurd k (nQ (Or.inr rfl)), fun k => absurd k W3⟩⟩ (fun x n => ⟨by rw [y]; exact ⟨fun k => absurd (Option.some.inj k).symm n, fun k => (by cases k)⟩, Iff.rfl, Iff.rfl⟩) _ _ _ _ _
theorem sm (s : PvQspinState) (h : K s) (i : Nat) (p : PvNode) (e : getNode i s.nodes = some p) (z : p.st = .queuedSpin ∨ p.st = .pvKicked) (a b c d r : Nat) : K ⟨setNodeSt i .pvHalted s.nodes, s.owner, s.waitQueue, s.hashTable, a, b, c, d, r⟩ := by
  have ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩ := h; have W := nf s h.1 i p e
  have W1 : s.owner ≠ some i := fun k => by have := W.1.2 k; rw [this] at z; rcases z with z | z <;> cases z
  have W2 : i ∉ s.hashTable := fun k => by have := W.2.1.2 k; rw [this] at z; rcases z with z | z <;> cases z
  have W3 : i ∈ s.waitQueue := W.2.2.1 (z.elim Or.inl fun k => Or.inr (Or.inr (Or.inr k)))
  exact mk s h i p e _ _ _ _ h2 h3 (by rcases z with z | z <;> rw [z] <;> rfl) (fun c k => ⟨(h5 c k).1, Or.inr ⟨fun q => W1 (by rw [← q]; exact k), k⟩⟩) h6 ⟨⟨fun k => (by cases k), fun k => absurd k W1⟩, ⟨fun k => (by cases k), fun k => absurd k W2⟩, ⟨fun _ => W3, fun _ => Or.inr (Or.inl rfl)⟩⟩ (fun x n => ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩) _ _ _ _ _
theorem ul (s : PvQspinState) (h : K s) (i : Nat) (y : s.owner = some i) (a b c d r : Nat) : K ⟨setNodeSt i .idle s.nodes, none, s.waitQueue, s.hashTable, a, b, c, d, r⟩ := by
  have ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩ := h; obtain ⟨W3, p, p1, p2, p3⟩ := h5 i y; have e := mf _ h1 p p1; rw [p2] at e; have W := nf s h.1 i p e
  have W2 : i ∉ s.hashTable := fun k => by have := W.2.1.2 k; rw [p3] at this; cases this
  exact mk s h i p e _ _ _ _ h2 h3 (by rw [y, p3]; rfl) (fun c k => (by cases k)) h6 ⟨⟨fun k => (by cases k), fun k => (by cases k)⟩, ⟨fun k => (by cases k), fun k => absurd k W2⟩, ⟨fun k => absurd k (nQ (Or.inl rfl)), fun k => absurd k W3⟩⟩ (fun x n => ⟨by rw [y]; exact ⟨fun k => (by cases k), fun k => absurd (Option.some.inj k).symm n⟩, Iff.rfl, Iff.rfl⟩) _ _ _ _ _
theorem sk (s : PvQspinState) (o : PvQspinOp) (h : K s) : K (stepPvQspin s o) := by
  have ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩ := h
  cases o with
  | addCpu i =>
    simp only [stepPvQspin]; split
    · exact h
    · rename_i z; have g := gk _ _ (oi _ (Bool.eq_false_iff.2 z))
      have W3 : i ∉ s.waitQueue := fun k => by obtain ⟨n, n1, n2⟩ := h8 i k; exact g (List.mem_map.2 ⟨n, n1, n2⟩)
      have W2 : i ∉ s.hashTable := fun k => W3 (List.mem_of_mem_head? (h6 i k))
      have W1 : s.owner ≠ some i := fun k => by obtain ⟨-, n, n1, n2, -⟩ := h5 i k; exact g (List.mem_map.2 ⟨n, n1, n2⟩)
      refine ⟨⟨by (try dsimp only); rw [List.map_append]; exact na _ _ h1 g, h2, h3, by (try dsimp only); rw [ch, ca, ← ch, h4]; rfl, fun c k => ⟨(h5 c k).1, ?_⟩, h6, fun x m => ?_⟩, fun c k => ?_⟩
      · obtain ⟨n, n1, n2⟩ := (h5 c k).2; exact ⟨n, List.mem_append_left _ n1, n2⟩
      · rcases List.mem_append.1 m with m | m
        · exact h7 x m
        · rw [List.mem_singleton.1 m]; exact ⟨⟨fun k => (by cases k), fun k => absurd k W1⟩, ⟨fun k => (by cases k), fun k => absurd k W2⟩, ⟨fun k => absurd k (nQ (Or.inl rfl)), fun k => absurd k W3⟩⟩
      · obtain ⟨n, n1, n2⟩ := h8 c k; exact ⟨n, List.mem_append_left _ n1, n2⟩
  | enqueue i =>
    simp only [stepPvQspin]; split
    · exact h
    · rename_i p e; split
      · exact h
      · rename_i z; simp only [bne, bq, Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] at z
        split
        · rename_i y; simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at y; exact tk s h i p e z y.1 _ _ _ _ _
        · have W := nf s h.1 i p e; rw [z] at W
          have W1 : s.owner ≠ some i := fun k => (by cases W.1.2 k)
          have W2 : i ∉ s.hashTable := fun k => (by cases W.2.1.2 k)
          have W3 : i ∉ s.waitQueue := fun k => nQ (Or.inl rfl) (W.2.2.2 k)
          refine mk s h i p e _ _ _ _ (na _ _ h2 W3) h3 (by rw [z]; rfl) (fun c k => ?_) (fun c m => by rw [List.head?_append, h6 c m]; rfl) ⟨⟨fun k => (by cases k), fun k => absurd k W1⟩, ⟨fun k => (by cases k), fun k => absurd k W2⟩, ⟨fun _ => by simp, fun _ => Or.inl rfl⟩⟩ (fun x n => ⟨Iff.rfl, Iff.rfl, by simp [n]⟩) _ _ _ _ _
          have ci : c ≠ i := fun q => W1 (by rw [← q]; exact k)
          exact ⟨fun m => (List.mem_append.1 m).elim (h5 c k).1 fun m => ci (List.mem_singleton.1 m), Or.inr ⟨ci, k⟩⟩
  | tryStealLock i =>
    simp only [stepPvQspin]; split
    · exact h
    · rename_i p e; split
      · exact h
      · rename_i z; simp only [bne, bq, Bool.or_eq_true, not_or, Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] at z
        exact tk s h i p e z.1 (oi _ (Bool.eq_false_iff.2 z.2)) _ _ _ _ _
  | pvWaitNode i =>
    simp only [stepPvQspin]; split
    · exact h
    · rename_i p e; split
      · exact h
      · rename_i z; simp only [bne, bq, Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] at z
        exact sm s h i p e (Or.inl z) _ _ _ _ _
  | pvHashHead i =>
    simp only [stepPvQspin]; split
    · rename_i p x r e E; split
      · exact h
      · rename_i z; simp only [bne, bq, Bool.or_eq_true, not_or, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, decide_eq_false_iff_not, Decidable.not_not] at z
        obtain ⟨z1, z⟩ := z; rw [z1] at E; have W := nf s h.1 i p e; rw [z] at W
        have W1 : s.owner ≠ some i := fun k => (by cases W.1.2 k)
        have W2 : i ∉ s.hashTable := fun k => (by cases W.2.1.2 k)
        have T := hq s h.1 i (by rw [E]; rfl) W2
        exact mk s h i p e _ _ _ [i] h2 (show i ∉ [] ∧ True from ⟨by simp, trivial⟩) (by rw [z]; rfl) (fun c k => ⟨(h5 c k).1, Or.inr ⟨fun q => W1 (by rw [← q]; exact k), k⟩⟩) (fun c m => by rw [List.mem_singleton.1 m, E]; rfl) ⟨⟨fun k => (by cases k), fun k => absurd k W1⟩, ⟨fun _ => by simp, fun _ => rfl⟩, ⟨fun _ => by rw [E]; simp, fun _ => Or.inr (Or.inr (Or.inl rfl))⟩⟩ (fun x n => ⟨Iff.rfl, by rw [T]; simp [n], Iff.rfl⟩) _ _ _ _ _
    · exact h
  | unlock i =>
    simp only [stepPvQspin]; split
    · exact h
    · rename_i y; have y : s.owner = some i := by simpa using y
      split
      · rename_i x r E; split
        · rename_i q e; split
          · rename_i z; rw [bq] at z; have z : q.st = .pvHashed := by simpa using z
            have k1 := ul s h i y s.stealCount s.haltCount s.kickCount s.handoffCount s.rejectCount
            have W := nf _ k1.1 x q e; rw [z] at W; have T := hs s h.1 x (by rw [E]; rfl) (W.2.1.1 rfl)
            have T2 : removeCid x s.hashTable = [] := by rw [T]; simp [removeCid]
            rw [T2]
            refine mk _ k1 x q e _ _ _ [] h2 trivial (by rw [z]; rfl) (fun c k => (by cases k)) (fun c m => (by cases m)) ⟨⟨fun k => (by cases k), fun k => (by cases k)⟩, ⟨fun k => (by cases k), fun k => (by cases k)⟩, ⟨fun _ => by rw [E]; simp, fun _ => Or.inr (Or.inr (Or.inr rfl))⟩⟩ (fun u n => ⟨Iff.rfl, by (try dsimp only); rw [T]; simp [n], Iff.rfl⟩) _ _ _ _ _
          · exact ul s h i y _ _ _ _ _
        · exact ul s h i y _ _ _ _ _
      · exact ul s h i y _ _ _ _ _
  | kickedAcquire i =>
    simp only [stepPvQspin]; split
    · rename_i p x r e E; split
      · exact h
      · rename_i z; simp only [Bool.or_eq_true, not_or] at z; obtain ⟨⟨z0, z1⟩, z⟩ := z
        have z1 : x = i := by simpa using z1
        have y := oi _ (Bool.eq_false_iff.2 z0)
        have z : p.st = .pvKicked ∨ p.st = .queuedSpin := by
          cases q : p.st <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; revert z; simp [q, bne, bq])
        rw [z1] at E; have W := nf s h.1 i p e
        have W2 : i ∉ s.hashTable := fun k => by have := W.2.1.2 k; rw [this] at z; rcases z with z | z <;> cases z
        have T := hq s h.1 i (by rw [E]; rfl) W2; rw [E] at h2
        exact mk s h i p e _ _ _ _ h2.2 h3 (by rw [y]; rcases z with z | z <;> rw [z] <;> rfl) (fun c k => by cases k; exact ⟨h2.1, Or.inl ⟨rfl, rfl⟩⟩) (fun c m => by rw [T] at m; cases m) ⟨⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun k => (by cases k), fun k => absurd k W2⟩, ⟨fun k => absurd k (nQ (Or.inr rfl)), fun k => absurd k h2.1⟩⟩ (fun u n => ⟨by rw [y]; exact ⟨fun k => absurd (Option.some.inj k).symm n, fun k => (by cases k)⟩, Iff.rfl, by rw [E]; simp [n]⟩) _ _ _ _ _
    · exact h
  | kickedRehalt i =>
    simp only [stepPvQspin]; split
    · rename_i p x r e E; split
      · exact h
      · rename_i z; simp only [bne, bq, Bool.or_eq_true, not_or, Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] at z
        exact sm s h i p e (Or.inr z.2) _ _ _ _ _
    · exact h
theorem V (l : List PvQspinOp) (s : PvQspinState) (h : K s) : K (runPvQspin s l) := by
  induction l generalizing s with
  | nil => exact h
  | cons o r ih => exact ih _ (sk s o h)
theorem ini : K initPvQspin := ⟨⟨trivial, trivial, trivial, rfl, fun c k => (by cases k), fun c m => (by cases m), fun n m => (by cases m)⟩, fun c m => (by cases m)⟩
theorem c5 (s : PvQspinState) (o x : Nat) (r : List Nat) (q : PvNode) (h : ValidPvQspin s) (b : s.owner = some o) (c : s.waitQueue = x :: r) (d : getNode x s.nodes = some q) (e : q.st = .pvHashed) : (stepPvQspin s (.unlock o)).owner = none ∧ (stepPvQspin s (.unlock o)).hashTable = [] ∧ (getNode x (stepPvQspin s (.unlock o)).nodes).map (·.st) = some .pvKicked ∧ (stepPvQspin s (.unlock o)).kickCount = s.kickCount + 1 := by
  have n : x ≠ o := fun k => (h.2.2.2.2.1 o b).1 (by rw [c, ← k]; simp)
  have X : getNode x (setNodeSt o .idle s.nodes) = some q := by rw [su, go x o (fun n => { n with st := .idle }) (fun _ => rfl) _ n]; exact d
  have W := nf s h x q d; have T := hs s h x (by rw [c]; rfl) (W.2.1.1 e)
  have N : NoDupNat ((setNodeSt o .idle s.nodes).map (·.cpu)) := by
    obtain ⟨-, p, p1, p2, -⟩ := h.2.2.2.2.1 o b; have g := mf _ h.1 p p1; rw [p2] at g; rw [su, (ku o _ _ p g h.1 rfl).2.1]; exact h.1
  simp only [stepPvQspin, b, c, X, e, bne_self_eq_false, Bool.false_eq_true, if_false, bq, decide_true, if_true]
  refine ⟨trivial, by rw [T]; simp [removeCid], ?_, trivial⟩
  rw [su x, (ku x _ _ q X N rfl).2.2.2.2.1]; rfl
--nostep
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint bq
--nohint UU
--nohint su
--nohint cn
--nohint ca
--nohint uo
--nohint ku
--nohint gn
--nohint gk
--nohint mf
--nohint go
--nohint H1
--nohint ch
--nohint K
--nohint mk
--nohint hq
--nohint hs
--nohint nf
--nohint nQ
--nohint tk
--nohint sm
--nohint ul
--nohint sk
--nohint V
--nohint ini
--nohint c5



theorem run_ok (ops : List PvQspinOp) (s : PvQspinState) (h : ValidPvQspin s) (hf : False) : ValidPvQspin (runPvQspin s ops) := hf.elim

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact (V _ _ ini).1
  · grind [ValidPvQspin, stepPvQspin, NoDupNat, getNode, setNodeSt, removeCid, countHolders, rejPv, isQueuedSt, getNode_mem, getNode_none, getNode_isNone, removeCid_mem, removeCid_len, removeCid_len0, removeCid_memne, NoDupNat_removeCid, removeCid_not, NoDupNat_append, setNodeSt_len_le, setNodeSt_len_eq, NoDupNat_app, NoDupNat_cat, getNode_gs, getNode_gn, removeCid_gm, removeCid_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpu_ap_id, NoDupNat_cpu_setNodeSt_id, setNodeSt_yw, setNodeSt_getNode_fs, setNodeSt_getNode_fo, setNodeSt_NoDupNat_yk, getNode_pk]
  · grind [ValidPvQspin, stepPvQspin, NoDupNat, getNode, setNodeSt, removeCid, countHolders, rejPv, isQueuedSt, getNode_mem, getNode_none, getNode_isNone, removeCid_mem, removeCid_len, removeCid_len0, removeCid_memne, NoDupNat_removeCid, removeCid_not, NoDupNat_append, setNodeSt_len_le, setNodeSt_len_eq, NoDupNat_app, NoDupNat_cat, getNode_gs, getNode_gn, removeCid_gm, removeCid_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpu_ap_id, NoDupNat_cpu_setNodeSt_id, setNodeSt_yw, setNodeSt_getNode_fs, setNodeSt_getNode_fo, setNodeSt_NoDupNat_yk, getNode_pk]
  · grind [ValidPvQspin, stepPvQspin, NoDupNat, getNode, setNodeSt, removeCid, countHolders, rejPv, isQueuedSt, getNode_mem, getNode_none, getNode_isNone, removeCid_mem, removeCid_len, removeCid_len0, removeCid_memne, NoDupNat_removeCid, removeCid_not, NoDupNat_append, setNodeSt_len_le, setNodeSt_len_eq, NoDupNat_app, NoDupNat_cat, getNode_gs, getNode_gn, removeCid_gm, removeCid_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpu_ap_id, NoDupNat_cpu_setNodeSt_id, setNodeSt_yw, setNodeSt_getNode_fs, setNodeSt_getNode_fo, setNodeSt_NoDupNat_yk, getNode_pk]
  · grind [ValidPvQspin, stepPvQspin, NoDupNat, getNode, setNodeSt, removeCid, countHolders, rejPv, isQueuedSt, getNode_mem, getNode_none, getNode_isNone, removeCid_mem, removeCid_len, removeCid_len0, removeCid_memne, NoDupNat_removeCid, removeCid_not, NoDupNat_append, setNodeSt_len_le, setNodeSt_len_eq, NoDupNat_app, NoDupNat_cat, getNode_gs, getNode_gn, removeCid_gm, removeCid_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpu_ap_id, NoDupNat_cpu_setNodeSt_id, setNodeSt_yw, setNodeSt_getNode_fs, setNodeSt_getNode_fo, setNodeSt_NoDupNat_yk, getNode_pk]
  · rename_i a b c d e; have := c5 _ _ _ _ _ a b c d e; first | exact this.1 | exact this.2.1 | exact this.2.2.1 | exact this.2.2.2
  · grind [ValidPvQspin, stepPvQspin, NoDupNat, getNode, setNodeSt, removeCid, countHolders, rejPv, isQueuedSt, getNode_mem, getNode_none, getNode_isNone, removeCid_mem, removeCid_len, removeCid_len0, removeCid_memne, NoDupNat_removeCid, removeCid_not, NoDupNat_append, setNodeSt_len_le, setNodeSt_len_eq, NoDupNat_app, NoDupNat_cat, getNode_gs, getNode_gn, removeCid_gm, removeCid_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpu_ap_id, NoDupNat_cpu_setNodeSt_id, setNodeSt_yw, setNodeSt_getNode_fs, setNodeSt_getNode_fo, setNodeSt_NoDupNat_yk, getNode_pk]
  · grind [ValidPvQspin, stepPvQspin, NoDupNat, getNode, setNodeSt, removeCid, countHolders, rejPv, isQueuedSt, getNode_mem, getNode_none, getNode_isNone, removeCid_mem, removeCid_len, removeCid_len0, removeCid_memne, NoDupNat_removeCid, removeCid_not, NoDupNat_append, setNodeSt_len_le, setNodeSt_len_eq, NoDupNat_app, NoDupNat_cat, getNode_gs, getNode_gn, removeCid_gm, removeCid_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpu_ap_id, NoDupNat_cpu_setNodeSt_id, setNodeSt_yw, setNodeSt_getNode_fs, setNodeSt_getNode_fo, setNodeSt_NoDupNat_yk, getNode_pk]
  · (simp_all [NoDupNat, getNode, setNodeSt, removeCid, countHolders, initPvQspin, rejPv, stepPvQspin, runPvQspin, isQueuedSt, ValidPvQspin, pvQspinWitness, getNode_mem, getNode_none, getNode_isNone, removeCid_mem, removeCid_len, removeCid_len0, removeCid_memne, NoDupNat_removeCid, removeCid_not, NoDupNat_append, setNodeSt_len_le, setNodeSt_len_eq, NoDupNat_app, NoDupNat_cat, getNode_gs, getNode_gn, removeCid_gm, removeCid_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpu_ap_id, NoDupNat_cpu_setNodeSt_id, setNodeSt_yw, setNodeSt_getNode_fs, setNodeSt_getNode_fo, setNodeSt_NoDupNat_yk, getNode_pk]; done)
  · (simp_all [NoDupNat, getNode, setNodeSt, removeCid, countHolders, initPvQspin, rejPv, stepPvQspin, runPvQspin, isQueuedSt, ValidPvQspin, pvQspinWitness, getNode_mem, getNode_none, getNode_isNone, removeCid_mem, removeCid_len, removeCid_len0, removeCid_memne, NoDupNat_removeCid, removeCid_not, NoDupNat_append, setNodeSt_len_le, setNodeSt_len_eq, NoDupNat_app, NoDupNat_cat, getNode_gs, getNode_gn, removeCid_gm, removeCid_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpu_ap_id, NoDupNat_cpu_setNodeSt_id, setNodeSt_yw, setNodeSt_getNode_fs, setNodeSt_getNode_fo, setNodeSt_NoDupNat_yk, getNode_pk]; done)
  · (simp_all [NoDupNat, getNode, setNodeSt, removeCid, countHolders, initPvQspin, rejPv, stepPvQspin, runPvQspin, isQueuedSt, ValidPvQspin, pvQspinWitness, getNode_mem, getNode_none, getNode_isNone, removeCid_mem, removeCid_len, removeCid_len0, removeCid_memne, NoDupNat_removeCid, removeCid_not, NoDupNat_append, setNodeSt_len_le, setNodeSt_len_eq, NoDupNat_app, NoDupNat_cat, getNode_gs, getNode_gn, removeCid_gm, removeCid_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpu_ap_id, NoDupNat_cpu_setNodeSt_id, setNodeSt_yw, setNodeSt_getNode_fs, setNodeSt_getNode_fo, setNodeSt_NoDupNat_yk, getNode_pk]; done)
  · (simp_all [NoDupNat, getNode, setNodeSt, removeCid, countHolders, initPvQspin, rejPv, stepPvQspin, runPvQspin, isQueuedSt, ValidPvQspin, pvQspinWitness, getNode_mem, getNode_none, getNode_isNone, removeCid_mem, removeCid_len, removeCid_len0, removeCid_memne, NoDupNat_removeCid, removeCid_not, NoDupNat_append, setNodeSt_len_le, setNodeSt_len_eq, NoDupNat_app, NoDupNat_cat, getNode_gs, getNode_gn, removeCid_gm, removeCid_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpu_ap_id, NoDupNat_cpu_setNodeSt_id, setNodeSt_yw, setNodeSt_getNode_fs, setNodeSt_getNode_fo, setNodeSt_NoDupNat_yk, getNode_pk]; done)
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
  · decide +kernel
  · decide +kernel
