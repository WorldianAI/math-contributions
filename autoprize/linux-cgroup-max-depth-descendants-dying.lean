/-
  AutoPrize (autoprize.org), problem linux-cgroup-max-depth-descendants-dying
  Accepted 2026-12-31, proof id 60111, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findNode_mem (k : Nat) (l : List CgrpNode) (e : CgrpNode) (h : findNode k l = some e) : e ∈ l ∧ e.id = k := by
  induction l <;> first | grind [findNode] | grind (splits := 20) [findNode, Option.isSome]
theorem findNode_none (k : Nat) (l : List CgrpNode) (h : findNode k l = none) : ∀ e ∈ l, e.id ≠ k := by
  induction l <;> first | grind [findNode] | grind (splits := 20) [findNode, Option.isSome]
theorem findNode_isNone (k : Nat) (l : List CgrpNode) (h : (findNode k l).isSome = false) : findNode k l = none := by
  induction l <;> first | grind [findNode, Option.isSome] | grind (splits := 20) [findNode, Option.isSome, Option.isSome]
theorem findNode_gs (nid : Nat) (l : List CgrpNode) (x : CgrpNode) (h : findNode nid l = some x) : x ∈ l ∧ (x.id == nid) := by
  induction l <;> first | grind [findNode] | grind (splits := 20) [findNode, Option.isSome]
theorem findNode_gn (nid : Nat) (l : List CgrpNode) (h : findNode nid l = none) : ∀ x ∈ l, ¬(x.id == nid) := by
  induction l <;> first | grind [findNode] | grind (splits := 20) [findNode, Option.isSome]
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
theorem findNode_pk_hh (nid0 : Nat) (l : List CgrpNode) (e : CgrpNode) (h : findNode nid0 l = some e) : e ∈ l ∧ (e.id == nid0) := by
  induction l generalizing e with
  | nil => simp [findNode] at h
  | cons a0 t ih => first | grind [findNode] | (simp only [findNode] at h; (repeat' split at h) <;> grind)
grind_pattern findNode_pk_hh => findNode nid0 l, some e
theorem findNode_pk (nid0 : Nat) (l : List CgrpNode) (e : CgrpNode) (h : findNode nid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findNode] at h
  | cons a0 t ih => first | grind [findNode] | (simp only [findNode] at h; (repeat' split at h) <;> grind)
--auto
def F1 (u : List Nat) (n : CgrpNode) : CgrpNode := if u.contains n.id then { n with nrDesc := n.nrDesc + 1 } else n
def F2 (k : Nat) (u : List Nat) (m : CgrpNode) : CgrpNode := if m.id == k then { m with alive := false } else if u.contains m.id then { m with nrDesc := m.nrDesc - 1, nrDying := m.nrDying + 1 } else m
def F3 (u : List Nat) (m : CgrpNode) : CgrpNode := if u.contains m.id then { m with nrDying := m.nrDying - 1 } else m
theorem f1 (u : List Nat) (n : CgrpNode) : (F1 u n).id = n.id ∧ (F1 u n).depth = n.depth ∧ (F1 u n).ancestors = n.ancestors ∧ (F1 u n).alive = n.alive ∧ (F1 u n).maxDepth = n.maxDepth ∧ (F1 u n).maxDesc = n.maxDesc ∧ (F1 u n).nrDying = n.nrDying ∧ (F1 u n).nrDesc = n.nrDesc + if u.contains n.id then 1 else 0 := by
  unfold F1; split <;> simp
theorem f2 (k : Nat) (u : List Nat) (n : CgrpNode) : (F2 k u n).id = n.id ∧ (F2 k u n).depth = n.depth ∧ (F2 k u n).ancestors = n.ancestors ∧ (F2 k u n).maxDepth = n.maxDepth ∧ (F2 k u n).maxDesc = n.maxDesc ∧ (n.id ≠ k → (F2 k u n).alive = n.alive ∧ (F2 k u n).nrDying = (n.nrDying + if u.contains n.id then 1 else 0) ∧ (F2 k u n).nrDesc = n.nrDesc - if u.contains n.id then 1 else 0) ∧ (n.id = k → (F2 k u n).alive = false ∧ (F2 k u n).nrDying = n.nrDying ∧ (F2 k u n).nrDesc = n.nrDesc) := by
  unfold F2; split
  · rename_i c; simp at c; simp [c]
  · rename_i c; simp at c; split <;> simp [c]
theorem f3 (u : List Nat) (n : CgrpNode) : (F3 u n).id = n.id ∧ (F3 u n).depth = n.depth ∧ (F3 u n).ancestors = n.ancestors ∧ (F3 u n).alive = n.alive ∧ (F3 u n).maxDepth = n.maxDepth ∧ (F3 u n).maxDesc = n.maxDesc ∧ (F3 u n).nrDesc = n.nrDesc ∧ (F3 u n).nrDying = n.nrDying - if u.contains n.id then 1 else 0 := by
  unfold F3; split <;> simp
theorem lm (q : CgrpNode → Bool) (f : CgrpNode → CgrpNode) (h : ∀ x, q (f x) = q x) (l : List CgrpNode) : ((l.map f).filter q).length = (l.filter q).length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.filter_cons, h]; split <;> simp only [List.length_cons, ih]
theorem fs (k : Nat) (l : List CgrpNode) (c : CgrpNode) (h : findNode k l = some c) : c ∈ l ∧ c.id = k := by
  induction l with
  | nil => simp [findNode] at h
  | cons a t ih => simp only [findNode] at h; split at h
                   · cases h; rename_i d; simp at d; simp [d]
                   · have := ih h; simp [this]
theorem fo (q : CgrpNode → Bool) (f : CgrpNode → CgrpNode) (k : Nat) (h : ∀ x : CgrpNode, x.id ≠ k → q (f x) = q x) (l : List CgrpNode) (hn : (l.map (fun x => x.id)).Nodup) (p : CgrpNode) (hp : p ∈ l) (e : p.id = k) : ((l.map f).filter q).length + (if q p then 1 else 0) = (l.filter q).length + (if q (f p) then 1 else 0) := by
  induction l with
  | nil => simp at hp
  | cons a t ih =>
    simp only [List.map_cons, List.nodup_cons] at hn; rcases List.mem_cons.1 hp with g | g
    · subst g
      have z : ∀ m : List CgrpNode, (∀ x ∈ m, x.id ≠ k) → ((m.map f).filter q).length = (m.filter q).length := by
        intro m; induction m with
        | nil => intro _; rfl
        | cons b v iv => intro w; simp only [List.map_cons, List.filter_cons, h b (w b (by simp))]; have := iv (fun x hx => w x (by simp [hx])); split <;> simp only [List.length_cons, this]
      have y := z t (fun x hx c => hn.1 (by rw [e, ← c]; exact List.mem_map_of_mem (f := fun x => x.id) hx))
      simp only [List.map_cons, List.filter_cons]; cases q p <;> cases q (f p) <;> simp [y]
    · have ne : a.id ≠ k := fun c => hn.1 (by rw [c, ← e]; exact List.mem_map_of_mem (f := fun x => x.id) g)
      have := ih hn.2 g; simp only [List.map_cons, List.filter_cons, h a ne]; cases q a <;> simp <;> omega
theorem fr (q : CgrpNode → Bool) (k : Nat) (l : List CgrpNode) (hn : (l.map (fun x => x.id)).Nodup) (p : CgrpNode) (hp : p ∈ l) (e : p.id = k) : ((l.filter (fun m => m.id != k)).filter q).length + (if q p then 1 else 0) = (l.filter q).length := by
  induction l with
  | nil => simp at hp
  | cons a t ih =>
    simp only [List.map_cons, List.nodup_cons] at hn; rcases List.mem_cons.1 hp with g | g
    · subst g
      have y : t.filter (fun m => m.id != k) = t := List.filter_eq_self.2 (fun x hx => by simp; intro c; exact hn.1 (by rw [e, ← c]; exact List.mem_map_of_mem (f := fun x => x.id) hx))
      have w : (p.id != k) = false := by simp [e]
      simp only [List.filter_cons, w, y]; cases q p <;> simp
    · have ne : a.id ≠ k := fun c => hn.1 (by rw [c, ← e]; exact List.mem_map_of_mem (f := fun x => x.id) g)
      have w : (a.id != k) = true := by simp [ne]
      have := ih hn.2 g; simp only [List.filter_cons, w, if_true]; cases q a <;> simp only [if_true, Bool.false_eq_true, if_false, List.length_cons] <;> omega
theorem un (l : List CgrpNode) (hn : (l.map (fun x => x.id)).Nodup) (x y : CgrpNode) (hx : x ∈ l) (hy : y ∈ l) (e : x.id = y.id) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih => simp only [List.map_cons, List.nodup_cons] at hn; rcases List.mem_cons.1 hx with p | p <;> rcases List.mem_cons.1 hy with q | q
                   · rw [p, q]
                   · subst p; exact absurd (by rw [e]; exact List.mem_map_of_mem (f := fun x => x.id) q) hn.1
                   · subst q; exact absurd (by rw [← e]; exact List.mem_map_of_mem (f := fun x => x.id) p) hn.1
                   · exact ih hn.2 p q
def V2 (s : CgrpState) : Prop := ValidCgrp s ∧ (s.nodes.map (fun x => x.id)).Nodup ∧ ∀ n ∈ s.nodes, n.id < s.nextId ∧ ∀ a ∈ n.ancestors, a < n.id
theorem mi (f : CgrpNode → CgrpNode) (hf : ∀ x, (f x).id = x.id) (l : List CgrpNode) : (l.map f).map (fun x => x.id) = l.map (fun x => x.id) := by
  rw [List.map_map]; congr 1; funext x; exact hf x
theorem ma (s : CgrpState) (h : V2 s) (k d n : Nat) (p : CgrpNode) (e : findNode k s.nodes = some p) (c : ancestorsAllow s.nodes (p.id :: p.ancestors) (p.depth + 1) = true) :
    V2 { s with nodes := s.nodes.map (F1 (p.id :: p.ancestors)) ++ [{ id := s.nextId, depth := p.depth + 1, ancestors := p.id :: p.ancestors, alive := true, maxDepth := d, maxDesc := n, nrDesc := 0, nrDying := 0 }], nextId := s.nextId + 1, mkdirTotal := s.mkdirTotal + 1 } := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := h; have pm := (fs _ _ _ e).1; have p6 := h6 p pm
  have al : ∀ y ∈ s.nodes, (p.id :: p.ancestors).contains y.id = true → p.depth + 1 - y.depth ≤ y.maxDepth ∧ y.nrDesc < y.maxDesc := by
    intro y hy z; have := List.all_eq_true.1 c y hy; rw [if_pos z] at this; exact of_decide_eq_true this
  have nc : (p.id :: p.ancestors).contains s.nextId = false := by
    cases z : (p.id :: p.ancestors).contains s.nextId with
    | false => rfl
    | true => rw [List.contains_iff_mem] at z; rcases List.mem_cons.1 z with g | g
              · omega
              · have := p6.2 _ g; omega
  have yc : ∀ y ∈ s.nodes, y.ancestors.contains s.nextId = false := by
    intro y hy; cases z : y.ancestors.contains s.nextId with
    | false => rfl
    | true => rw [List.contains_iff_mem] at z; have := (h6 y hy).2 _ z; have := (h6 y hy).1; omega
  have CA : ∀ u, countAliveDesc (s.nodes.map (F1 (p.id :: p.ancestors)) ++ [{ id := s.nextId, depth := p.depth + 1, ancestors := p.id :: p.ancestors, alive := true, maxDepth := d, maxDesc := n, nrDesc := 0, nrDying := 0 }]) u = countAliveDesc s.nodes u + if (p.id :: p.ancestors).contains u then 1 else 0 := by
    intro u; simp only [countAliveDesc, List.filter_append, List.length_append]; rw [lm _ _ (fun x => by rw [(f1 _ x).2.2.1, (f1 _ x).2.2.2.1])]
    simp only [List.filter_cons, Bool.true_and, List.filter_nil]; split <;> rfl
  have CD : ∀ u, countDyingDesc (s.nodes.map (F1 (p.id :: p.ancestors)) ++ [{ id := s.nextId, depth := p.depth + 1, ancestors := p.id :: p.ancestors, alive := true, maxDepth := d, maxDesc := n, nrDesc := 0, nrDying := 0 }]) u = countDyingDesc s.nodes u := by
    intro u; simp only [countDyingDesc, List.filter_append, List.length_append]; rw [lm _ _ (fun x => by rw [(f1 _ x).2.2.1, (f1 _ x).2.2.2.1])]; rfl
  have z0 : ∀ q : CgrpNode → Bool, (∀ y ∈ s.nodes, q y = false) → (s.nodes.filter q).length = 0 := by
    intro q hq; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro a ha; rw [hq a ha]; simp
  refine ⟨⟨fun x hx => ?_, fun x hx a ha z => ?_, ?_, ?_⟩, ?_, fun x hx => ?_⟩
  · simp only [CA, CD]; rcases List.mem_append.1 hx with g | g
    · obtain ⟨y, y1, y2⟩ := List.mem_map.1 g; have v := h1 y y1; have w := f1 (p.id :: p.ancestors) y; have a1 := al y y1; subst y2
      rw [w.1, w.2.1, w.2.2.1, w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2]; refine ⟨by rw [v.1], v.2.1, ?_, v.2.2.2⟩
      split
      · rename_i t; have := a1 t; omega
      · have := v.2.2.1; omega
    · rw [List.mem_singleton.1 g]; simp only [nc]; refine ⟨?_, ?_, Nat.zero_le _, by simp [(h1 p pm).2.2.2]⟩
      · simp only [countAliveDesc]; rw [z0 _ (fun y hy => by rw [yc y hy, Bool.and_false])]; rfl
      · simp only [countDyingDesc]; rw [z0 _ (fun y hy => by rw [yc y hy, Bool.and_false])]
  · rcases List.mem_append.1 hx with g | g <;> rcases List.mem_append.1 ha with g2 | g2
    · obtain ⟨y, y1, y2⟩ := List.mem_map.1 g; obtain ⟨b, b1, b2⟩ := List.mem_map.1 g2; have w := f1 (p.id :: p.ancestors) y; have w2 := f1 (p.id :: p.ancestors) b; subst y2; subst b2
      rw [w.2.2.1, w2.1] at z; rw [w.2.1, w2.2.1, w2.2.2.2.2.1]; exact h2 y y1 b b1 z
    · obtain ⟨y, y1, y2⟩ := List.mem_map.1 g; have w := f1 (p.id :: p.ancestors) y; subst y2; rw [List.mem_singleton.1 g2, w.2.2.1] at z; simp only at z; rw [yc y y1] at z; cases z
    · obtain ⟨b, b1, b2⟩ := List.mem_map.1 g2; have w2 := f1 (p.id :: p.ancestors) b; subst b2; rw [List.mem_singleton.1 g, w2.1] at z; rw [List.mem_singleton.1 g, w2.2.1, w2.2.2.2.2.1]; exact (al b b1 z).1
    · rw [List.mem_singleton.1 g, List.mem_singleton.1 g2] at z; simp only at z; rw [nc] at z; cases z
  · simp only [countAlive, countDying, List.filter_append, List.length_append] at *; rw [lm _ _ (fun x => by rw [(f1 _ x).2.2.2.1]), lm _ _ (fun x => by rw [(f1 _ x).2.2.2.1])]; simp; omega
  · simp only [countAlive, countDying, List.filter_append, List.length_append] at *; rw [lm _ _ (fun x => by rw [(f1 _ x).2.2.2.1])]; simp; omega
  · simp only [List.map_append, mi _ (fun x => (f1 _ x).1), List.map_cons, List.map_nil]; rw [List.nodup_append]; refine ⟨h5, by simp, fun a ha b hb => ?_⟩
    obtain ⟨y, y1, y2⟩ := List.mem_map.1 ha; have := (h6 y y1).1; rw [List.mem_singleton.1 hb]; omega
  · rcases List.mem_append.1 hx with g | g
    · obtain ⟨y, y1, y2⟩ := List.mem_map.1 g; have v := h6 y y1; have w := f1 (p.id :: p.ancestors) y; subst y2; rw [w.1, w.2.2.1]; exact ⟨by simp only; omega, v.2⟩
    · rw [List.mem_singleton.1 g]; refine ⟨Nat.lt_succ_self _, fun a ha => ?_⟩; rcases List.mem_cons.1 ha with g3 | g3
      · rw [g3]; exact p6.1
      · have := p6.2 a g3; simp only; omega
theorem rd (s : CgrpState) (h : V2 s) (k : Nat) (p : CgrpNode) (e : findNode k s.nodes = some p) (c : p.alive = true) : V2 { s with nodes := s.nodes.map (F2 k p.ancestors), rmdirTotal := s.rmdirTotal + 1 } := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := h; have pm := fs _ _ _ e; have p6 := h6 p pm.1; have pp := f2 k p.ancestors p; have pa := (pp.2.2.2.2.2.2 pm.2).1
  have nc : p.ancestors.contains p.id = false := by
    cases z : p.ancestors.contains p.id with
    | false => rfl
    | true => rw [List.contains_iff_mem] at z; have := p6.2 _ z; omega
  have CA : ∀ u, countAliveDesc (s.nodes.map (F2 k p.ancestors)) u + (if p.ancestors.contains u then 1 else 0) = countAliveDesc s.nodes u := by
    intro u; have := fo (fun m => m.alive && m.ancestors.contains u) (F2 k p.ancestors) k (fun x hx => by have w := f2 k p.ancestors x; simp only [w.2.2.1, (w.2.2.2.2.2.1 hx).1]) _ h5 p pm.1 pm.2
    simp only [c, pa, Bool.true_and, Bool.false_and, Bool.false_eq_true, if_false] at this; exact this
  have CD : ∀ u, countDyingDesc (s.nodes.map (F2 k p.ancestors)) u = countDyingDesc s.nodes u + (if p.ancestors.contains u then 1 else 0) := by
    intro u; have := fo (fun m => !m.alive && m.ancestors.contains u) (F2 k p.ancestors) k (fun x hx => by have w := f2 k p.ancestors x; simp only [w.2.2.1, (w.2.2.2.2.2.1 hx).1]) _ h5 p pm.1 pm.2
    simp only [c, pa, pp.2.2.1, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true, if_false] at this; exact this
  have TA := fo (fun m => m.alive) (F2 k p.ancestors) k (fun x hx => ((f2 k p.ancestors x).2.2.2.2.2.1 hx).1) _ h5 p pm.1 pm.2
  have TD := fo (fun m => !m.alive) (F2 k p.ancestors) k (fun x hx => by simp only [((f2 k p.ancestors x).2.2.2.2.2.1 hx).1]) _ h5 p pm.1 pm.2
  simp only [c, pa, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true] at TA TD
  refine ⟨⟨fun x hx => ?_, fun x hx a ha z => ?_, ?_, ?_⟩, ?_, fun x hx => ?_⟩
  · obtain ⟨y, y1, y2⟩ := List.mem_map.1 hx; have v := h1 y y1; have w := f2 k p.ancestors y; subst y2; simp only; rw [w.1, w.2.1, w.2.2.1, w.2.2.2.2.1]
    have a := CA y.id; have b := CD y.id; by_cases g : y.id = k
    · have := un _ h5 y p y1 pm.1 (by rw [g, pm.2]); subst this; have w3 := w.2.2.2.2.2.2 g; rw [nc] at a b; simp only [Bool.false_eq_true, if_false] at a b; rw [w3.2.1, w3.2.2]; exact ⟨by omega, by omega, v.2.2.1, v.2.2.2⟩
    · have w3 := w.2.2.2.2.2.1 g; rw [w3.2.1, w3.2.2]; exact ⟨by omega, by omega, by omega, v.2.2.2⟩
  · obtain ⟨y, y1, y2⟩ := List.mem_map.1 hx; obtain ⟨b, b1, b2⟩ := List.mem_map.1 ha; have w := f2 k p.ancestors y; have w2 := f2 k p.ancestors b; subst y2; subst b2
    rw [w.2.2.1, w2.1] at z; rw [w.2.1, w2.2.1, w2.2.2.2.1]; exact h2 y y1 b b1 z
  · simp only [countAlive, countDying] at *; omega
  · simp only [countAlive, countDying] at *; omega
  · simp only [mi _ (fun x => (f2 _ _ x).1)]; exact h5
  · obtain ⟨y, y1, y2⟩ := List.mem_map.1 hx; have v := h6 y y1; have w := f2 k p.ancestors y; subst y2; rw [w.1, w.2.2.1]; exact v
theorem ra (s : CgrpState) (h : V2 s) (k : Nat) (p : CgrpNode) (e : findNode k s.nodes = some p) (c : p.alive = false) : V2 { s with nodes := (s.nodes.filter (fun m => m.id != k)).map (F3 p.ancestors), reapTotal := s.reapTotal + 1 } := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := h; have pm := fs _ _ _ e
  have CA : ∀ u, countAliveDesc ((s.nodes.filter (fun m => m.id != k)).map (F3 p.ancestors)) u = countAliveDesc s.nodes u := by
    intro u; simp only [countAliveDesc]; rw [lm _ _ (fun x => by rw [(f3 _ x).2.2.1, (f3 _ x).2.2.2.1])]
    have := fr (fun m => m.alive && m.ancestors.contains u) k _ h5 p pm.1 pm.2; simp only [c, Bool.false_and, Bool.false_eq_true, if_false] at this; exact this
  have CD : ∀ u, countDyingDesc ((s.nodes.filter (fun m => m.id != k)).map (F3 p.ancestors)) u + (if p.ancestors.contains u then 1 else 0) = countDyingDesc s.nodes u := by
    intro u; simp only [countDyingDesc]; rw [lm _ _ (fun x => by rw [(f3 _ x).2.2.1, (f3 _ x).2.2.2.1])]
    have := fr (fun m => !m.alive && m.ancestors.contains u) k _ h5 p pm.1 pm.2; simp only [c, Bool.not_false, Bool.true_and] at this; exact this
  have TA := fr (fun m => m.alive) k _ h5 p pm.1 pm.2
  have TD := fr (fun m => !m.alive) k _ h5 p pm.1 pm.2
  simp only [c, Bool.not_false, Bool.false_eq_true, if_false, if_true] at TA TD
  refine ⟨⟨fun x hx => ?_, fun x hx a ha z => ?_, ?_, ?_⟩, ?_, fun x hx => ?_⟩
  · obtain ⟨y, y1, y2⟩ := List.mem_map.1 hx; have v := h1 y (List.mem_filter.1 y1).1; have w := f3 p.ancestors y; subst y2; simp only; rw [w.1, w.2.1, w.2.2.1, w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2]
    have a := CA y.id; have b := CD y.id; exact ⟨by omega, by omega, v.2.2.1, v.2.2.2⟩
  · obtain ⟨y, y1, y2⟩ := List.mem_map.1 hx; obtain ⟨b, b1, b2⟩ := List.mem_map.1 ha; have w := f3 p.ancestors y; have w2 := f3 p.ancestors b; subst y2; subst b2
    rw [w.2.2.1, w2.1] at z; rw [w.2.1, w2.2.1, w2.2.2.2.2.1]; exact h2 y (List.mem_filter.1 y1).1 b (List.mem_filter.1 b1).1 z
  · simp only [countAlive, countDying] at *; rw [lm _ _ (fun x => by rw [(f3 _ x).2.2.2.1]), lm _ _ (fun x => by rw [(f3 _ x).2.2.2.1])]; omega
  · simp only [countAlive, countDying] at *; rw [lm _ _ (fun x => by rw [(f3 _ x).2.2.2.1])]; omega
  · simp only [mi _ (fun x => (f3 _ x).1)]; exact h5.sublist (List.filter_sublist.map _)
  · obtain ⟨y, y1, y2⟩ := List.mem_map.1 hx; have v := h6 y (List.mem_filter.1 y1).1; have w := f3 p.ancestors y; subst y2; rw [w.1, w.2.2.1]; exact v
theorem step_ok (s : CgrpState) (op : CgrpOp) (h : V2 s) : V2 (stepCgrp s op) := by
  cases op with
  | mkdir k d n => simp only [stepCgrp]; split
                   · rename_i p e; split
                     · split
                       · rename_i c; exact ma s h k d n p e c
                       · exact h
                     · exact h
                   · exact h
  | rmdir k => simp only [stepCgrp]; split
               · exact h
               · split
                 · rename_i p e; split
                   · rename_i c; split
                     · exact h
                     · exact rd s h k p e c
                   · exact h
                 · exact h
  | reapDying k => simp only [stepCgrp]; split
                   · rename_i p e; split
                     · rename_i c; simp at c; exact ra s h k p e c.1
                     · exact h
                   · exact h
theorem iv : V2 initCgrp := by
  refine ⟨⟨?_, ?_, rfl, rfl⟩, by simp [initCgrp], ?_⟩
  · intro n hn; rw [List.mem_singleton.1 hn]; exact ⟨rfl, rfl, by decide, rfl⟩
  · intro m hm a _ z; rw [List.mem_singleton.1 hm] at z; simp [rootNode] at z
  · intro n hn; rw [List.mem_singleton.1 hn]; exact ⟨by decide, fun a ha => by simp [rootNode] at ha⟩
--nohint F1
--nohint F2
--nohint F3
--nohint f1
--nohint f2
--nohint f3
--nohint lm
--nohint fs
--nohint fo
--nohint fr
--nohint un
--nohint V2
--nohint mi
--nohint ma
--nohint rd
--nohint ra
--nohint iv
--inv V2



theorem run_ok (ops : List CgrpOp) : ∀ s, V2 s → V2 (runCgrp s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : V2 (initCgrp ) := by
  first | (simp [V2, initCgrp, findNode, countAliveDesc, countDyingDesc, countAlive, countDying, ancestorsAllow, rootNode, ValidCgrp, findNode_mem, findNode_none, findNode_isNone, findNode_gs, findNode_gn, findNode_pk]; done) | grind [V2, initCgrp, findNode, countAliveDesc, countDyingDesc, countAlive, countDying, ancestorsAllow, rootNode, ValidCgrp, findNode_mem, findNode_none, findNode_isNone, findNode_gs, findNode_gn, findNode_pk] | (simp [V2, initCgrp, findNode, countAliveDesc, countDyingDesc, countAlive, countDying, ancestorsAllow, rootNode, ValidCgrp, findNode_mem, findNode_none, findNode_isNone, findNode_gs, findNode_gn, findNode_pk]; omega)
theorem reach_ok  (ops : List CgrpOp) : V2 (runCgrp (initCgrp ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runCgrp (initCgrp ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · grind [V2, stepCgrp, findNode, countAliveDesc, countDyingDesc, countAlive, countDying, ancestorsAllow, rootNode, ValidCgrp, findNode_mem, findNode_none, findNode_isNone, findNode_gs, findNode_gn, findNode_pk]
  · grind [V2, stepCgrp, findNode, countAliveDesc, countDyingDesc, countAlive, countDying, ancestorsAllow, rootNode, ValidCgrp, findNode_mem, findNode_none, findNode_isNone, findNode_gs, findNode_gn, findNode_pk]
  · grind [V2, stepCgrp, findNode, countAliveDesc, countDyingDesc, countAlive, countDying, ancestorsAllow, rootNode, ValidCgrp, findNode_mem, findNode_none, findNode_isNone, findNode_gs, findNode_gn, findNode_pk]
  · grind [V2, stepCgrp, findNode, countAliveDesc, countDyingDesc, countAlive, countDying, ancestorsAllow, rootNode, ValidCgrp, findNode_mem, findNode_none, findNode_isNone, findNode_gs, findNode_gn, findNode_pk]
  · grind [V2, stepCgrp, findNode, countAliveDesc, countDyingDesc, countAlive, countDying, ancestorsAllow, rootNode, ValidCgrp, findNode_mem, findNode_none, findNode_isNone, findNode_gs, findNode_gn, findNode_pk]
  · grind [V2, stepCgrp, findNode, countAliveDesc, countDyingDesc, countAlive, countDying, ancestorsAllow, rootNode, ValidCgrp, findNode_mem, findNode_none, findNode_isNone, findNode_gs, findNode_gn, findNode_pk]
  · grind [V2, stepCgrp, findNode, countAliveDesc, countDyingDesc, countAlive, countDying, ancestorsAllow, rootNode, ValidCgrp, findNode_mem, findNode_none, findNode_isNone, findNode_gs, findNode_gn, findNode_pk]
  · grind [V2, stepCgrp, findNode, countAliveDesc, countDyingDesc, countAlive, countDying, ancestorsAllow, rootNode, ValidCgrp, findNode_mem, findNode_none, findNode_isNone, findNode_gs, findNode_gn, findNode_pk]
  · grind [V2, stepCgrp, findNode, countAliveDesc, countDyingDesc, countAlive, countDying, ancestorsAllow, rootNode, ValidCgrp, findNode_mem, findNode_none, findNode_isNone, findNode_gs, findNode_gn, findNode_pk]
  · grind [V2, stepCgrp, findNode, countAliveDesc, countDyingDesc, countAlive, countDying, ancestorsAllow, rootNode, ValidCgrp, findNode_mem, findNode_none, findNode_isNone, findNode_gs, findNode_gn, findNode_pk]
  · (simp_all [findNode, countAliveDesc, countDyingDesc, countAlive, countDying, ancestorsAllow, rootNode, initCgrp, stepCgrp, runCgrp, ValidCgrp, cgrpWitnessTrace, findNode_mem, findNode_none, findNode_isNone, findNode_gs, findNode_gn, findNode_pk]; done)
  · (simp_all [findNode, countAliveDesc, countDyingDesc, countAlive, countDying, ancestorsAllow, rootNode, initCgrp, stepCgrp, runCgrp, ValidCgrp, cgrpWitnessTrace, findNode_mem, findNode_none, findNode_isNone, findNode_gs, findNode_gn, findNode_pk]; done)
  · (simp_all [findNode, countAliveDesc, countDyingDesc, countAlive, countDying, ancestorsAllow, rootNode, initCgrp, stepCgrp, runCgrp, ValidCgrp, cgrpWitnessTrace, findNode_mem, findNode_none, findNode_isNone, findNode_gs, findNode_gn, findNode_pk]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCgrp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findNode, countAliveDesc, countDyingDesc, countAlive, countDying, ancestorsAllow, rootNode, ValidCgrp, findNode_mem, findNode_none, findNode_isNone, findNode_gs, findNode_gn, findNode_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCgrp]) <;> (repeat' split) <;> first | rfl | grind [findNode, countAliveDesc, countDyingDesc, countAlive, countDying, ancestorsAllow, rootNode, ValidCgrp, findNode_mem, findNode_none, findNode_isNone, findNode_gs, findNode_gn, findNode_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCgrp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findNode, countAliveDesc, countDyingDesc, countAlive, countDying, ancestorsAllow, rootNode, ValidCgrp, findNode_mem, findNode_none, findNode_isNone, findNode_gs, findNode_gn, findNode_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCgrp]) <;> (repeat' split) <;> first | rfl | grind [findNode, countAliveDesc, countDyingDesc, countAlive, countDying, ancestorsAllow, rootNode, ValidCgrp, findNode_mem, findNode_none, findNode_isNone, findNode_gs, findNode_gn, findNode_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCgrp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findNode, countAliveDesc, countDyingDesc, countAlive, countDying, ancestorsAllow, rootNode, ValidCgrp, findNode_mem, findNode_none, findNode_isNone, findNode_gs, findNode_gn, findNode_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCgrp]) <;> (repeat' split) <;> first | rfl | grind [findNode, countAliveDesc, countDyingDesc, countAlive, countDying, ancestorsAllow, rootNode, ValidCgrp, findNode_mem, findNode_none, findNode_isNone, findNode_gs, findNode_gn, findNode_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCgrp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findNode, countAliveDesc, countDyingDesc, countAlive, countDying, ancestorsAllow, rootNode, ValidCgrp, findNode_mem, findNode_none, findNode_isNone, findNode_gs, findNode_gn, findNode_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCgrp]) <;> (repeat' split) <;> first | rfl | grind [findNode, countAliveDesc, countDyingDesc, countAlive, countDying, ancestorsAllow, rootNode, ValidCgrp, findNode_mem, findNode_none, findNode_isNone, findNode_gs, findNode_gn, findNode_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCgrp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findNode, countAliveDesc, countDyingDesc, countAlive, countDying, ancestorsAllow, rootNode, ValidCgrp, findNode_mem, findNode_none, findNode_isNone, findNode_gs, findNode_gn, findNode_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCgrp]) <;> (repeat' split) <;> first | rfl | grind [findNode, countAliveDesc, countDyingDesc, countAlive, countDying, ancestorsAllow, rootNode, ValidCgrp, findNode_mem, findNode_none, findNode_isNone, findNode_gs, findNode_gn, findNode_pk]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
