/-
  AutoPrize (autoprize.org), problem linux-irq-domain-hwirq-virq-bijection-dispose
  Accepted 2026-12-31, proof id 60211, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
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
--auto
--inv V2
def V2 (s : IrqDomState) : Prop := ValidIrqDom s ∧ 1 ≤ s.nextVirq
theorem v2 (s : IrqDomState) (h : V2 s) : ValidIrqDom s := h.1
theorem nn (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp only [NoDupNat, List.nodup_cons, ih]
theorem uq (f : Nat × Nat → Nat) (l : List (Nat × Nat)) (n : (l.map f).Nodup) (x y : Nat × Nat) (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at n; rcases List.mem_cons.1 hx with p | p <;> rcases List.mem_cons.1 hy with q | q
    · rw [p, q]
    · subst p; exact absurd (List.mem_map.2 ⟨y, q, e.symm⟩) n.1
    · subst q; exact absurd (List.mem_map.2 ⟨x, p, e⟩) n.1
    · exact ih n.2 p q
theorem ag (k : Nat) (l : List (Nat × Nat)) : (∀ v, assocGet k l = some v → (k, v) ∈ l) ∧ (assocGet k l = none → ∀ v, (k, v) ∉ l) := by
  induction l with
  | nil => exact ⟨fun v h => (by cases h), fun _ v m => (by cases m)⟩
  | cons a t ih =>
    obtain ⟨x, y⟩ := a; simp only [assocGet]; split
    · rename_i c; have c : x = k := by simpa using c
      subst c; exact ⟨fun v h => (by cases h; simp), fun h => (by cases h)⟩
    · rename_i c; have c : ¬ x = k := by simpa using c
      exact ⟨fun v h => List.mem_cons_of_mem _ (ih.1 v h), fun h v m => (List.mem_cons.1 m).elim (fun e => c (congrArg Prod.fst e).symm) (ih.2 h v)⟩
theorem rg (k : Nat) (l : List (Nat × Nat)) : (∀ v, assocRevGet k l = some v → (v, k) ∈ l) ∧ (assocRevGet k l = none → ∀ v, (v, k) ∉ l) := by
  induction l with
  | nil => exact ⟨fun v h => (by cases h), fun _ v m => (by cases m)⟩
  | cons a t ih =>
    obtain ⟨x, y⟩ := a; simp only [assocRevGet]; split
    · rename_i c; have c : y = k := by simpa using c
      subst c; exact ⟨fun v h => (by cases h; simp), fun h => (by cases h)⟩
    · rename_i c; have c : ¬ y = k := by simpa using c
      exact ⟨fun v h => List.mem_cons_of_mem _ (ih.1 v h), fun h v m => (List.mem_cons.1 m).elim (fun e => c (congrArg Prod.snd e).symm) (ih.2 h v)⟩
theorem hv (k : Nat) (l : List (Nat × Nat)) : assocHasVal k l = true ↔ k ∈ l.map Prod.snd := by
  induction l with
  | nil => simp [assocHasVal]
  | cons a t ih => obtain ⟨x, y⟩ := a; simp only [assocHasVal, Bool.or_eq_true, beq_iff_eq, ih, List.map_cons, List.mem_cons]; exact or_congr eq_comm Iff.rfl
theorem f1 (s : IrqDomState) (i v : Nat) (h : findMapping s i = some v) : (i, v) ∈ allMaps s := by
  simp only [findMapping] at h; split at h
  · exact List.mem_append.2 (Or.inl ((ag _ _).1 _ h))
  · exact List.mem_append.2 (Or.inr ((ag _ _).1 _ h))
theorem f2 (s : IrqDomState) (h : ValidIrqDom s) (i : Nat) (e : findMapping s i = none) : ∀ v, (i, v) ∉ allMaps s := by
  intro v m; simp only [findMapping] at e; split at e
  · rename_i c; rcases List.mem_append.1 m with g | g
    · exact (ag _ _).2 e v g
    · have := h.2.1 _ _ g; omega
  · rename_i c; rcases List.mem_append.1 m with g | g
    · exact c (h.1 _ _ g)
    · exact (ag _ _).2 e v g
theorem g1 (s : IrqDomState) (i v : Nat) (h : findHwirq s v = some i) : (i, v) ∈ allMaps s := by
  simp only [findHwirq] at h; split at h
  · rename_i e; cases h; exact List.mem_append.2 (Or.inl ((rg _ _).1 _ e))
  · exact List.mem_append.2 (Or.inr ((rg _ _).1 _ h))
theorem g2 (s : IrqDomState) (v : Nat) (h : findHwirq s v = none) : ∀ i, (i, v) ∉ allMaps s := by
  intro i m; simp only [findHwirq] at h; split at h
  · cases h
  · rename_i e; exact (List.mem_append.1 m).elim ((rg _ _).2 e i) ((rg _ _).2 h i)
theorem un (s : IrqDomState) (h : ValidIrqDom s) (i j v : Nat) (a : (i, v) ∈ allMaps s) (b : (j, v) ∈ allMaps s) : i = j := congrArg Prod.fst (uq Prod.snd _ ((nn _).1 h.2.2.2.1) _ _ a b rfl)
theorem um (s : IrqDomState) (h : ValidIrqDom s) (i v w : Nat) (a : (i, v) ∈ allMaps s) (b : (i, w) ∈ allMaps s) : v = w := congrArg Prod.snd (uq Prod.fst _ ((nn _).1 h.2.2.1) _ _ a b rfl)
theorem ff (s : IrqDomState) (h : ValidIrqDom s) (i v : Nat) : findMapping s i = some v ↔ findHwirq s v = some i := by
  constructor
  · intro e; have m := f1 _ _ _ e; cases q : findHwirq s v with
    | none => exact absurd m (g2 _ _ q i)
    | some j => rw [un s h _ _ _ m (g1 _ _ _ q)]
  · intro e; have m := g1 _ _ _ e; cases q : findMapping s i with
    | none => exact absurd m (f2 s h _ q v)
    | some j => rw [um s h _ _ _ m (f1 _ _ _ q)]
theorem fl (v : Nat) (l : List Nat) (n : l.Nodup) (m : v ∈ l) : (l.filter (· != v)).length + 1 = l.length := by
  induction l with
  | nil => cases m
  | cons a t ih =>
    rw [List.nodup_cons] at n; rw [List.filter_cons]; split
    · rename_i c; have c : ¬ a = v := by simpa using c
      exact congrArg (· + 1) (ih n.2 ((List.mem_cons.1 m).resolve_left (fun e => c e.symm)))
    · rename_i c; have c : a = v := by simpa using c
      subst c; rw [List.filter_eq_self.2 (fun x hx => by simp only [bne_iff_ne]; exact fun e => n.1 (e ▸ hx))]; rfl
theorem am (s : IrqDomState) (v : Nat) : allMaps (doDisposeVirq s v) = (allMaps s).filter (fun p => p.2 != v) := (List.filter_append _ _).symm
theorem dv (s : IrqDomState) (h : V2 s) (v : Nat) (m : v ∈ s.allocatedVirqs) : V2 (doDisposeVirq s v) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, h12⟩ := h
  refine ⟨⟨fun a b c => h1 a b (List.mem_filter.1 c).1, fun a b c => h2 a b (List.mem_filter.1 c).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun w c => h10 w (List.mem_filter.1 c).1, ?_⟩, h12⟩
  · rw [am, nn]; exact ((nn _).1 h3).sublist (List.filter_sublist.map _)
  · rw [am, nn]; exact ((nn _).1 h4).sublist (List.filter_sublist.map _)
  · exact (nn _).2 (((nn _).1 h5).sublist List.filter_sublist)
  · exact (nn _).2 (((nn _).1 h6).sublist (List.filter_sublist.map _))
  · exact (nn _).2 (((nn _).1 h7).sublist (List.filter_sublist.map _))
  · intro w; rw [am]; constructor
    · intro c; have c := List.mem_filter.1 c; obtain ⟨x, y⟩ := (h8 w).1 c.1; exact ⟨x, List.mem_filter.2 ⟨y, c.2⟩⟩
    · intro ⟨x, y⟩; have y := List.mem_filter.1 y; exact List.mem_filter.2 ⟨(h8 w).2 ⟨x, y.1⟩, y.2⟩
  · intro w; constructor
    · intro c; have c := List.mem_filter.1 c; obtain ⟨x, y⟩ := (h9 w).1 c.1; exact ⟨x, List.mem_filter.2 ⟨y, c.2⟩⟩
    · intro ⟨x, y⟩; have y := List.mem_filter.1 y; exact List.mem_filter.2 ⟨(h9 w).2 ⟨x, y.1⟩, y.2⟩
  · have := fl v _ ((nn _).1 h5) m; show (s.allocatedVirqs.filter (· != v)).length + (s.disposeCount + 1) = s.mapCount; omega
theorem pa (l : List (Nat × Nat)) (x : Nat × Nat) (f : Nat × Nat → Nat) (n : NoDupNat (l.map f)) (m : f x ∉ l.map f) : NoDupNat ((l ++ [x]).map f) := by
  rw [nn] at n ⊢; rw [List.map_append, List.map_cons, List.map_nil, (List.perm_append_singleton _ _).nodup_iff, List.nodup_cons]; exact ⟨m, n⟩
theorem cr (s : IrqDomState) (h : V2 s) (i p : Nat) (L R : List (Nat × Nat)) (P : (L ++ R).Perm (allMaps s ++ [(i, s.nextVirq)])) (hl : ∀ a b, (a, b) ∈ L → a < s.linearSize) (hr : ∀ a b, (a, b) ∈ R → s.linearSize ≤ a)
    (c1 : findMapping s i = none) (c2 : p ∉ s.parentMap.map Prod.snd) : V2 { s with linearMap := L, radixMap := R, parentMap := s.parentMap ++ [(s.nextVirq, p)], allocatedVirqs := s.allocatedVirqs ++ [s.nextVirq], nextVirq := s.nextVirq + 1, mapCount := s.mapCount + 1 } := by
  have h' := h.1; obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, h12⟩ := h
  have F : s.nextVirq ∉ s.allocatedVirqs := fun m => Nat.lt_irrefl _ (h10 _ m).2
  refine ⟨⟨hl, hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, Nat.le_succ_of_le h12⟩
  · show NoDupNat ((L ++ R).map Prod.fst); rw [nn, (P.map _).nodup_iff, ← nn]; refine pa _ _ _ h3 (fun m => ?_)
    obtain ⟨⟨a, b⟩, m1, m2⟩ := List.mem_map.1 m; have m2 : a = i := m2
    subst m2; exact f2 s h' _ c1 b m1
  · show NoDupNat ((L ++ R).map Prod.snd); rw [nn, (P.map _).nodup_iff, ← nn]; refine pa _ _ _ h4 (fun m => ?_)
    obtain ⟨⟨a, b⟩, m1, m2⟩ := List.mem_map.1 m; have m2 : b = s.nextVirq := m2
    subst m2; exact F ((h8 _).2 ⟨a, m1⟩)
  · rw [nn] at h5 ⊢; exact (List.perm_append_singleton _ _).nodup_iff.2 (List.nodup_cons.2 ⟨F, h5⟩)
  · refine pa _ _ _ h6 (fun m => ?_); obtain ⟨⟨a, b⟩, m1, m2⟩ := List.mem_map.1 m; have m2 : a = s.nextVirq := m2
    subst m2; exact F ((h9 _).2 ⟨b, m1⟩)
  · exact pa _ _ _ h7 c2
  · intro w; show w ∈ s.allocatedVirqs ++ [s.nextVirq] ↔ ∃ x, (x, w) ∈ L ++ R
    simp only [P.mem_iff, List.mem_append, List.mem_singleton, h8 w, Prod.mk.injEq]; constructor
    · rintro (⟨x, y⟩ | y)
      · exact ⟨x, Or.inl y⟩
      · exact ⟨i, Or.inr ⟨rfl, y⟩⟩
    · rintro ⟨x, y | y⟩
      · exact Or.inl ⟨x, y⟩
      · exact Or.inr y.2
  · intro w; show w ∈ s.allocatedVirqs ++ [s.nextVirq] ↔ ∃ x, (w, x) ∈ s.parentMap ++ [(s.nextVirq, p)]
    simp only [List.mem_append, List.mem_singleton, h9 w, Prod.mk.injEq]; constructor
    · rintro (⟨x, y⟩ | y)
      · exact ⟨x, Or.inl y⟩
      · exact ⟨p, Or.inr ⟨y, rfl⟩⟩
    · rintro ⟨x, y | y⟩
      · exact Or.inl ⟨x, y⟩
      · exact Or.inr y.1
  · intro w m; show 1 ≤ w ∧ w < s.nextVirq + 1; rcases List.mem_append.1 m with g | g
    · have := h10 w g; omega
    · have := List.mem_singleton.1 g; omega
  · show (s.allocatedVirqs ++ [s.nextVirq]).length + s.disposeCount = s.mapCount + 1; rw [List.length_append, List.length_singleton]; omega
theorem step_ok (s : IrqDomState) (op : IrqDomOp) (h : V2 s) : V2 (stepIrqDom s op) := by
  have R : V2 { s with rejectCount := s.rejectCount + 1 } := h
  cases op with
  | createMapping i p =>
    simp only [stepIrqDom]; split
    · exact R
    · rename_i c; rw [Bool.or_eq_true, not_or, hv] at c
      have c1 : findMapping s i = none := by cases e : findMapping s i with
        | none => rfl
        | some x => rw [e] at c; exact (c.1 rfl).elim
      by_cases l : i < s.linearSize
      · simp only [if_pos l]; refine cr s h i p _ _ ?_ (fun a b m => ?_) h.1.2.1 c1 c.2
        · simp only [allMaps, List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm
        · rcases List.mem_append.1 m with g | g
          · exact h.1.1 a b g
          · cases List.mem_singleton.1 g; exact l
      · simp only [if_neg l]; refine cr s h i p _ _ ?_ h.1.1 (fun a b m => ?_) c1 c.2
        · simp only [allMaps, List.append_assoc]; exact List.Perm.refl _
        · rcases List.mem_append.1 m with g | g
          · exact h.1.2.1 a b g
          · cases List.mem_singleton.1 g; omega
  | disposeMapping v =>
    simp only [stepIrqDom]; split
    · exact R
    · rename_i c; exact dv s h v (by simpa using c)
  | disposeByHwirq i =>
    simp only [stepIrqDom]; split
    · exact R
    · rename_i e; exact dv s h _ ((h.1.2.2.2.2.2.2.2.1 _).2 ⟨_, f1 _ _ _ e⟩)
theorem ii (n : Nat) : V2 (initIrqDom n) := ⟨⟨fun a b m => (by cases m), fun a b m => (by cases m), trivial, trivial, trivial, trivial, trivial, fun v => ⟨fun m => (by cases m), fun ⟨x, m⟩ => (by cases m)⟩, fun v => ⟨fun m => (by cases m), fun ⟨x, m⟩ => (by cases m)⟩, fun v m => (by cases m), rfl⟩, Nat.le_refl _⟩
theorem ds (s : IrqDomState) (h : ValidIrqDom s) (i v : Nat) (e : findMapping s i = some v) : stepIrqDom s (.disposeMapping v) = doDisposeVirq s v := by
  have m := (h.2.2.2.2.2.2.2.1 _).2 ⟨_, f1 _ _ _ e⟩; simp only [stepIrqDom]; rw [if_neg (by simpa using m)]
theorem d1 (s : IrqDomState) (h : ValidIrqDom s) (i v : Nat) (e : findMapping s i = some v) : findMapping (doDisposeVirq s v) i = none ∧ findHwirq (doDisposeVirq s v) v = none ∧ findParent (doDisposeVirq s v) v = none := by
  refine ⟨?_, ?_, ?_⟩
  · cases q : findMapping (doDisposeVirq s v) i with
    | none => rfl
    | some w => have m := f1 _ _ _ q; rw [am] at m; have m := List.mem_filter.1 m
                have := um s h _ _ _ (f1 _ _ _ e) m.1; subst this; simp at m
  · cases q : findHwirq (doDisposeVirq s v) v with
    | none => rfl
    | some w => have m := g1 _ _ _ q; rw [am] at m; have m := List.mem_filter.1 m; simp at m
  · cases q : findParent (doDisposeVirq s v) v with
    | none => rfl
    | some w => have m := (ag _ _).1 _ q; have m := List.mem_filter.1 m; simp at m
--nohint V2
--nohint v2
--nohint nn
--nohint uq
--nohint ag
--nohint rg
--nohint hv
--nohint f1
--nohint f2
--nohint g1
--nohint g2
--nohint un
--nohint um
--nohint ff
--nohint fl
--nohint am
--nohint dv
--nohint pa
--nohint cr
--nohint ii
--nohint ds
--nohint d1
--nohint



theorem run_ok (ops : List IrqDomOp) : ∀ s, V2 s → V2 (runIrqDom s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (linSize : Nat) : V2 (initIrqDom linSize) := by
  first | (simp [V2, initIrqDom, NoDupNat, assocGet, assocRevGet, assocHasVal, allMaps, findMapping, findHwirq, findParent, doDisposeVirq, ValidIrqDom, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done) | grind [V2, initIrqDom, NoDupNat, assocGet, assocRevGet, assocHasVal, allMaps, findMapping, findHwirq, findParent, doDisposeVirq, ValidIrqDom, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl] | (simp [V2, initIrqDom, NoDupNat, assocGet, assocRevGet, assocHasVal, allMaps, findMapping, findHwirq, findParent, doDisposeVirq, ValidIrqDom, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; omega)
theorem reach_ok (linSize : Nat) (ops : List IrqDomOp) : V2 (runIrqDom (initIrqDom linSize) ops) := run_ok ops _ (init_ok linSize)
grind_pattern reach_ok => runIrqDom (initIrqDom linSize) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · grind [V2, stepIrqDom, NoDupNat, assocGet, assocRevGet, assocHasVal, allMaps, findMapping, findHwirq, findParent, doDisposeVirq, ValidIrqDom, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [V2, stepIrqDom, NoDupNat, assocGet, assocRevGet, assocHasVal, allMaps, findMapping, findHwirq, findParent, doDisposeVirq, ValidIrqDom, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [V2, stepIrqDom, NoDupNat, assocGet, assocRevGet, assocHasVal, allMaps, findMapping, findHwirq, findParent, doDisposeVirq, ValidIrqDom, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [V2, stepIrqDom, NoDupNat, assocGet, assocRevGet, assocHasVal, allMaps, findMapping, findHwirq, findParent, doDisposeVirq, ValidIrqDom, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [V2, stepIrqDom, NoDupNat, assocGet, assocRevGet, assocHasVal, allMaps, findMapping, findHwirq, findParent, doDisposeVirq, ValidIrqDom, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [V2, stepIrqDom, NoDupNat, assocGet, assocRevGet, assocHasVal, allMaps, findMapping, findHwirq, findParent, doDisposeVirq, ValidIrqDom, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [V2, stepIrqDom, NoDupNat, assocGet, assocRevGet, assocHasVal, allMaps, findMapping, findHwirq, findParent, doDisposeVirq, ValidIrqDom, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [V2, stepIrqDom, NoDupNat, assocGet, assocRevGet, assocHasVal, allMaps, findMapping, findHwirq, findParent, doDisposeVirq, ValidIrqDom, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [V2, stepIrqDom, NoDupNat, assocGet, assocRevGet, assocHasVal, allMaps, findMapping, findHwirq, findParent, doDisposeVirq, ValidIrqDom, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [V2, stepIrqDom, NoDupNat, assocGet, assocRevGet, assocHasVal, allMaps, findMapping, findHwirq, findParent, doDisposeVirq, ValidIrqDom, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [V2, stepIrqDom, NoDupNat, assocGet, assocRevGet, assocHasVal, allMaps, findMapping, findHwirq, findParent, doDisposeVirq, ValidIrqDom, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [V2, stepIrqDom, NoDupNat, assocGet, assocRevGet, assocHasVal, allMaps, findMapping, findHwirq, findParent, doDisposeVirq, ValidIrqDom, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · exact ff _ (by assumption) _ _
  · exact un _ (by assumption) _ _ _ (by assumption) (by assumption)
  · grind [V2, stepIrqDom, NoDupNat, assocGet, assocRevGet, assocHasVal, allMaps, findMapping, findHwirq, findParent, doDisposeVirq, ValidIrqDom, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · rename_i s i v h e; rw [ds s h i v e]; exact (d1 s h i v e).1
  · rename_i s i v h e; rw [ds s h i v e]; exact (d1 s h i v e).2.1
  · rename_i s i v h e; rw [ds s h i v e]; exact (d1 s h i v e).2.2
  · rename_i s i v h e; rw [ds s h i v e]; rfl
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
