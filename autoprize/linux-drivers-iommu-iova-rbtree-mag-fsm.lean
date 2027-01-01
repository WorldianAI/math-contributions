/-
  AutoPrize (autoprize.org), problem linux-drivers-iommu-iova-rbtree-mag-fsm
  Accepted 2026-12-31, proof id 60006, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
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
theorem findRemoveByLo_xs_hh (lo0 : Nat) (l : List IovaNode) (x : IovaNode) (r : List IovaNode) (h : (findRemoveByLo lo0 l) = some (x, r)) : ∃ a b, l = a ++ x :: b ∧ r = a ++ b ∧ (x.pfnLo == lo0) := by
  induction l generalizing r with
  | nil => simp [findRemoveByLo] at h
  | cons a0 t ih =>
    simp only [findRemoveByLo] at h ⊢
    first
    | (split at h
       · rename_i c; first | (cases h; exact ⟨[], t, rfl, by simp_all, by simp_all⟩) | exact ⟨a0, [], t, rfl, by simp_all, by simp_all⟩ | (simp_all; done)
       · rename_i c
         first
         | (obtain ⟨a, b, h1, h2, h3⟩ := ih h; exact ⟨a0 :: a, b, by rw [h1]; rfl, by simp_all, h3⟩)
         | (obtain ⟨y, a, b, h1, h2, h3⟩ := ih h; exact ⟨y, a0 :: a, b, by rw [h1]; rfl, by simp_all, h3⟩)
         | (split at h
            · cases h
            · rename_i e; cases h; obtain ⟨a, b, h1, h2, h3⟩ := ih _ e; exact ⟨a0 :: a, b, by rw [h1]; rfl, by rw [h2]; rfl, h3⟩)
         | (simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h; obtain ⟨⟨u, v⟩, e, e1, e2⟩ := h; subst e1; subst e2; obtain ⟨a, b, h1, h2, h3⟩ := ih _ e; exact ⟨a0 :: a, b, by rw [h1]; rfl, by rw [h2]; rfl, h3⟩))
    | grind
theorem findRemoveByLo_xl (lo0 : Nat) (l : List IovaNode) (x : IovaNode) (r : List IovaNode) (h : (findRemoveByLo lo0 l) = some (x, r)) : r.length + 1 = l.length := by
  obtain ⟨a, b, h1, h2, h3⟩ := findRemoveByLo_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem findRemoveByLo_xm (lo0 : Nat) (l : List IovaNode) (x : IovaNode) (r : List IovaNode) (h : (findRemoveByLo lo0 l) = some (x, r)) : x ∈ l ∧ (x.pfnLo == lo0) := by
  obtain ⟨a, b, h1, h2, h3⟩ := findRemoveByLo_xs_hh (h := h)
  exact ⟨by rw [h1]; simp, h3⟩
theorem findRemoveByLo_xu (lo0 : Nat) (l : List IovaNode) (x : IovaNode) (r : List IovaNode) (h : (findRemoveByLo lo0 l) = some (x, r)) (y : IovaNode) (hy : y ∈ r) : y ∈ l := by
  obtain ⟨a, b, h1, h2, h3⟩ := findRemoveByLo_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem pairwiseDisjoint_dm_hh (a : List IovaNode) (x : IovaNode) (b : List IovaNode) (h : pairwiseDisjoint (a ++ x :: b)) : pairwiseDisjoint (a ++ b) := by
  induction a with
  | nil => simp only [List.nil_append] at *; first | (simp only [pairwiseDisjoint] at h; exact h.2) | (cases b <;> grind [pairwiseDisjoint]) | grind [pairwiseDisjoint]
  | cons c a ih => simp only [List.cons_append] at *; first | (simp only [pairwiseDisjoint] at h ⊢; exact ⟨fun y hy => h.1 y (by simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]), ih h.2⟩) | (cases a <;> cases b <;> simp only [List.nil_append, List.cons_append, pairwiseDisjoint] at * <;> grind [pairwiseDisjoint]) | grind [pairwiseDisjoint]
theorem pairwiseDisjoint_findRemoveByLo_xq (lo0 : Nat) (l : List IovaNode) (x : IovaNode) (r : List IovaNode) (h : (findRemoveByLo lo0 l) = some (x, r)) (hn : pairwiseDisjoint l) : pairwiseDisjoint r := by
  obtain ⟨a, b, h1, h2, h3⟩ := findRemoveByLo_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact pairwiseDisjoint_dm_hh _ _ _ hn
theorem findRemoveBySize_xs_hh (sz0 : Nat) (l : List IovaNode) (x : IovaNode) (r : List IovaNode) (h : (findRemoveBySize sz0 l) = some (x, r)) : ∃ a b, l = a ++ x :: b ∧ r = a ++ b ∧ (x.pfnHi - x.pfnLo + 1 == sz0) := by
  induction l generalizing r with
  | nil => simp [findRemoveBySize] at h
  | cons a0 t ih =>
    simp only [findRemoveBySize] at h ⊢
    first
    | (split at h
       · rename_i c; first | (cases h; exact ⟨[], t, rfl, by simp_all, by simp_all⟩) | exact ⟨a0, [], t, rfl, by simp_all, by simp_all⟩ | (simp_all; done)
       · rename_i c
         first
         | (obtain ⟨a, b, h1, h2, h3⟩ := ih h; exact ⟨a0 :: a, b, by rw [h1]; rfl, by simp_all, h3⟩)
         | (obtain ⟨y, a, b, h1, h2, h3⟩ := ih h; exact ⟨y, a0 :: a, b, by rw [h1]; rfl, by simp_all, h3⟩)
         | (split at h
            · cases h
            · rename_i e; cases h; obtain ⟨a, b, h1, h2, h3⟩ := ih _ e; exact ⟨a0 :: a, b, by rw [h1]; rfl, by rw [h2]; rfl, h3⟩)
         | (simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h; obtain ⟨⟨u, v⟩, e, e1, e2⟩ := h; subst e1; subst e2; obtain ⟨a, b, h1, h2, h3⟩ := ih _ e; exact ⟨a0 :: a, b, by rw [h1]; rfl, by rw [h2]; rfl, h3⟩))
    | grind
theorem findRemoveBySize_xl (sz0 : Nat) (l : List IovaNode) (x : IovaNode) (r : List IovaNode) (h : (findRemoveBySize sz0 l) = some (x, r)) : r.length + 1 = l.length := by
  obtain ⟨a, b, h1, h2, h3⟩ := findRemoveBySize_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem findRemoveBySize_xm (sz0 : Nat) (l : List IovaNode) (x : IovaNode) (r : List IovaNode) (h : (findRemoveBySize sz0 l) = some (x, r)) : x ∈ l ∧ (x.pfnHi - x.pfnLo + 1 == sz0) := by
  obtain ⟨a, b, h1, h2, h3⟩ := findRemoveBySize_xs_hh (h := h)
  exact ⟨by rw [h1]; simp, h3⟩
theorem findRemoveBySize_xu (sz0 : Nat) (l : List IovaNode) (x : IovaNode) (r : List IovaNode) (h : (findRemoveBySize sz0 l) = some (x, r)) (y : IovaNode) (hy : y ∈ r) : y ∈ l := by
  obtain ⟨a, b, h1, h2, h3⟩ := findRemoveBySize_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem pairwiseDisjoint_findRemoveBySize_xq (sz0 : Nat) (l : List IovaNode) (x : IovaNode) (r : List IovaNode) (h : (findRemoveBySize sz0 l) = some (x, r)) (hn : pairwiseDisjoint l) : pairwiseDisjoint r := by
  obtain ⟨a, b, h1, h2, h3⟩ := findRemoveBySize_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact pairwiseDisjoint_dm_hh _ _ _ hn
--auto
theorem pw (l : List IovaNode) : pairwiseDisjoint l ↔ l.Pairwise disjointIova := by
  induction l with
  | nil => simp [pairwiseDisjoint]
  | cons a t ih => simp only [pairwiseDisjoint, List.pairwise_cons, ih]
theorem pp (l m : List IovaNode) (h : l.Perm m) (h2 : pairwiseDisjoint l) : pairwiseDisjoint m := by
  rw [pw] at *; exact (h.pairwise_iff (fun h => by simp only [disjointIova] at *; omega)).1 h2
theorem hs (z : Nat) (a l r : List IovaNode) (x : IovaNode) (h : findRemoveBySize z l = some (x, r)) (h2 : pairwiseDisjoint (a ++ l)) : pairwiseDisjoint (x :: (a ++ r)) := by
  obtain ⟨u, v, h1, h3, _⟩ := findRemoveBySize_xs_hh (h := h); subst h1; subst h3
  exact pp _ _ (by rw [← List.append_assoc, ← List.append_assoc]; exact List.perm_middle) h2
theorem hl (z : Nat) (a l r : List IovaNode) (x : IovaNode) (h : findRemoveByLo z l = some (x, r)) (h2 : pairwiseDisjoint (l ++ a)) : pairwiseDisjoint (r ++ x :: a) := by
  obtain ⟨u, v, h1, h3, _⟩ := findRemoveByLo_xs_hh (h := h); subst h1; subst h3
  refine pp _ _ ?_ h2
  exact ((List.perm_middle (l₁ := u) (l₂ := v)).append_right a).trans (List.perm_middle.symm)
theorem hk (r a : List IovaNode) (x : IovaNode) (h : pairwiseDisjoint (r ++ x :: a)) : pairwiseDisjoint (r ++ a) := (pp _ _ List.perm_middle h).2
theorem vd (s : IovaState) (h : pairwiseDisjoint (s.rbtree ++ s.rcache)) : pairwiseDisjoint (s.rbtree ++ []) := by
  rw [List.append_nil]; rw [pw] at *; exact (List.pairwise_append.1 h).1
--nohint pw
--nohint pp
--nohint hs
--nohint hl
--nohint hk
--nohint vd

set_option maxHeartbeats 0 in
theorem step_ok (s : IovaState) (op : IovaOp) (h : ValidIova s) : ValidIova (stepIova s op) := by
  simp only [ValidIova] at h
  cases op <;> (try simp only [stepIova]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidIova]); (repeat' apply And.intro)))
  · omega
  · omega
  · omega
  · omega
  · grind [disjointIovaBool, allDisjointFrom]
  · (simp_all [Option.isSome] <;> grind [disjointIova, disjointIovaBool, allDisjointFrom])
  · (simp_all [Option.isSome]; done)
  · grind [disjointIovaBool, allDisjointFrom]
  · omega
  · omega
  · omega
  · omega
  · grind [findRemoveBySize, findRemoveBySize_xl, findRemoveBySize_xm, findRemoveBySize_xu]
  · grind [findRemoveBySize, findRemoveBySize_xl, findRemoveBySize_xm, findRemoveBySize_xu]
  · exact (hs _ _ _ _ _ (by assumption) (by first | exact h.2.2.2.2.2.1 | grind)).1
  · exact (hs _ _ _ _ _ (by assumption) (by first | exact h.2.2.2.2.2.1 | grind)).2
  · grind [findRemoveBySize, findRemoveBySize_xl, findRemoveBySize_xm, findRemoveBySize_xu]
  · grind [findRemoveBySize, findRemoveBySize_xl, findRemoveBySize_xm, findRemoveBySize_xu]
  · omega
  · omega
  · omega
  · assumption
  · grind [findRemoveByLo, findRemoveByLo_xl, findRemoveByLo_xm, findRemoveByLo_xu]
  · exact hl _ _ _ _ _ (by assumption) (by first | exact h.2.2.2.2.2.1 | grind)
  · grind [findRemoveByLo, findRemoveByLo_xl, findRemoveByLo_xm, findRemoveByLo_xu]
  · grind [findRemoveByLo, findRemoveByLo_xl, findRemoveByLo_xm, findRemoveByLo_xu]
  · omega
  · omega
  · omega
  · omega
  · grind [findRemoveByLo, findRemoveByLo_xl, findRemoveByLo_xm, findRemoveByLo_xu]
  · exact hk _ _ _ (hl _ _ _ _ _ (by assumption) (by first | exact h.2.2.2.2.2.1 | grind))
  · grind [findRemoveByLo, findRemoveByLo_xl, findRemoveByLo_xm, findRemoveByLo_xu]
  · omega
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · exact vd s (by first | exact h.2.2.2.2.2.1 | grind)
  · omega
  · grind []
theorem run_ok (ops : List IovaOp) : ∀ s, ValidIova s → ValidIova (runIova s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (startPfn limitPfn magCap : Nat) : ValidIova (initIova startPfn limitPfn magCap) := by
  first | (simp [ValidIova, initIova, disjointIova, disjointIovaBool, pairwiseDisjoint, allDisjointFrom, findRemoveByLo, findRemoveBySize, findRemoveByLo_xl, findRemoveByLo_xm, findRemoveByLo_xu, pairwiseDisjoint_findRemoveByLo_xq, findRemoveBySize_xl, findRemoveBySize_xm, findRemoveBySize_xu, pairwiseDisjoint_findRemoveBySize_xq]; done) | grind [ValidIova, initIova, disjointIova, disjointIovaBool, pairwiseDisjoint, allDisjointFrom, findRemoveByLo, findRemoveBySize, findRemoveByLo_xl, findRemoveByLo_xm, findRemoveByLo_xu, pairwiseDisjoint_findRemoveByLo_xq, findRemoveBySize_xl, findRemoveBySize_xm, findRemoveBySize_xu, pairwiseDisjoint_findRemoveBySize_xq] | (simp [ValidIova, initIova, disjointIova, disjointIovaBool, pairwiseDisjoint, allDisjointFrom, findRemoveByLo, findRemoveBySize, findRemoveByLo_xl, findRemoveByLo_xm, findRemoveByLo_xu, pairwiseDisjoint_findRemoveByLo_xq, findRemoveBySize_xl, findRemoveBySize_xm, findRemoveBySize_xu, pairwiseDisjoint_findRemoveBySize_xq]; omega)
theorem reach_ok (startPfn limitPfn magCap : Nat) (ops : List IovaOp) : ValidIova (runIova (initIova startPfn limitPfn magCap) ops) := run_ok ops _ (init_ok startPfn limitPfn magCap)
grind_pattern reach_ok => runIova (initIova startPfn limitPfn magCap) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidIova, initIova, disjointIova, disjointIovaBool, pairwiseDisjoint, allDisjointFrom, findRemoveByLo, findRemoveBySize, findRemoveByLo_xl, findRemoveByLo_xm, findRemoveByLo_xu, pairwiseDisjoint_findRemoveByLo_xq, findRemoveBySize_xl, findRemoveBySize_xm, findRemoveBySize_xu, pairwiseDisjoint_findRemoveBySize_xq]; done) | grind [ValidIova, initIova, disjointIova, disjointIovaBool, pairwiseDisjoint, allDisjointFrom, findRemoveByLo, findRemoveBySize, findRemoveByLo_xl, findRemoveByLo_xm, findRemoveByLo_xu, pairwiseDisjoint_findRemoveByLo_xq, findRemoveBySize_xl, findRemoveBySize_xm, findRemoveBySize_xu, pairwiseDisjoint_findRemoveBySize_xq] | (simp [ValidIova, initIova, disjointIova, disjointIovaBool, pairwiseDisjoint, allDisjointFrom, findRemoveByLo, findRemoveBySize, findRemoveByLo_xl, findRemoveByLo_xm, findRemoveByLo_xu, pairwiseDisjoint_findRemoveByLo_xq, findRemoveBySize_xl, findRemoveBySize_xm, findRemoveBySize_xu, pairwiseDisjoint_findRemoveBySize_xq]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIova]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [disjointIova, disjointIovaBool, pairwiseDisjoint, allDisjointFrom, findRemoveByLo, findRemoveBySize, findRemoveByLo_xl, findRemoveByLo_xm, findRemoveByLo_xu, pairwiseDisjoint_findRemoveByLo_xq, findRemoveBySize_xl, findRemoveBySize_xm, findRemoveBySize_xu, pairwiseDisjoint_findRemoveBySize_xq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIova]) <;> (repeat' split) <;> first | rfl | grind [disjointIova, disjointIovaBool, pairwiseDisjoint, allDisjointFrom, findRemoveByLo, findRemoveBySize, findRemoveByLo_xl, findRemoveByLo_xm, findRemoveByLo_xu, pairwiseDisjoint_findRemoveByLo_xq, findRemoveBySize_xl, findRemoveBySize_xm, findRemoveBySize_xu, pairwiseDisjoint_findRemoveBySize_xq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIova]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [disjointIova, disjointIovaBool, pairwiseDisjoint, allDisjointFrom, findRemoveByLo, findRemoveBySize, findRemoveByLo_xl, findRemoveByLo_xm, findRemoveByLo_xu, pairwiseDisjoint_findRemoveByLo_xq, findRemoveBySize_xl, findRemoveBySize_xm, findRemoveBySize_xu, pairwiseDisjoint_findRemoveBySize_xq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIova]) <;> (repeat' split) <;> first | rfl | grind [disjointIova, disjointIovaBool, pairwiseDisjoint, allDisjointFrom, findRemoveByLo, findRemoveBySize, findRemoveByLo_xl, findRemoveByLo_xm, findRemoveByLo_xu, pairwiseDisjoint_findRemoveByLo_xq, findRemoveBySize_xl, findRemoveBySize_xm, findRemoveBySize_xu, pairwiseDisjoint_findRemoveBySize_xq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIova]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [disjointIova, disjointIovaBool, pairwiseDisjoint, allDisjointFrom, findRemoveByLo, findRemoveBySize, findRemoveByLo_xl, findRemoveByLo_xm, findRemoveByLo_xu, pairwiseDisjoint_findRemoveByLo_xq, findRemoveBySize_xl, findRemoveBySize_xm, findRemoveBySize_xu, pairwiseDisjoint_findRemoveBySize_xq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIova]) <;> (repeat' split) <;> first | rfl | grind [disjointIova, disjointIovaBool, pairwiseDisjoint, allDisjointFrom, findRemoveByLo, findRemoveBySize, findRemoveByLo_xl, findRemoveByLo_xm, findRemoveByLo_xu, pairwiseDisjoint_findRemoveByLo_xq, findRemoveBySize_xl, findRemoveBySize_xm, findRemoveBySize_xu, pairwiseDisjoint_findRemoveBySize_xq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIova]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [disjointIova, disjointIovaBool, pairwiseDisjoint, allDisjointFrom, findRemoveByLo, findRemoveBySize, findRemoveByLo_xl, findRemoveByLo_xm, findRemoveByLo_xu, pairwiseDisjoint_findRemoveByLo_xq, findRemoveBySize_xl, findRemoveBySize_xm, findRemoveBySize_xu, pairwiseDisjoint_findRemoveBySize_xq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIova]) <;> (repeat' split) <;> first | rfl | grind [disjointIova, disjointIovaBool, pairwiseDisjoint, allDisjointFrom, findRemoveByLo, findRemoveBySize, findRemoveByLo_xl, findRemoveByLo_xm, findRemoveByLo_xu, pairwiseDisjoint_findRemoveByLo_xq, findRemoveBySize_xl, findRemoveBySize_xm, findRemoveBySize_xu, pairwiseDisjoint_findRemoveBySize_xq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIova]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [disjointIova, disjointIovaBool, pairwiseDisjoint, allDisjointFrom, findRemoveByLo, findRemoveBySize, findRemoveByLo_xl, findRemoveByLo_xm, findRemoveByLo_xu, pairwiseDisjoint_findRemoveByLo_xq, findRemoveBySize_xl, findRemoveBySize_xm, findRemoveBySize_xu, pairwiseDisjoint_findRemoveBySize_xq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIova]) <;> (repeat' split) <;> first | rfl | grind [disjointIova, disjointIovaBool, pairwiseDisjoint, allDisjointFrom, findRemoveByLo, findRemoveBySize, findRemoveByLo_xl, findRemoveByLo_xm, findRemoveByLo_xu, pairwiseDisjoint_findRemoveByLo_xq, findRemoveBySize_xl, findRemoveBySize_xm, findRemoveBySize_xu, pairwiseDisjoint_findRemoveBySize_xq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIova]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [disjointIova, disjointIovaBool, pairwiseDisjoint, allDisjointFrom, findRemoveByLo, findRemoveBySize, findRemoveByLo_xl, findRemoveByLo_xm, findRemoveByLo_xu, pairwiseDisjoint_findRemoveByLo_xq, findRemoveBySize_xl, findRemoveBySize_xm, findRemoveBySize_xu, pairwiseDisjoint_findRemoveBySize_xq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIova]) <;> (repeat' split) <;> first | rfl | grind [disjointIova, disjointIovaBool, pairwiseDisjoint, allDisjointFrom, findRemoveByLo, findRemoveBySize, findRemoveByLo_xl, findRemoveByLo_xm, findRemoveByLo_xu, pairwiseDisjoint_findRemoveByLo_xq, findRemoveBySize_xl, findRemoveBySize_xm, findRemoveBySize_xu, pairwiseDisjoint_findRemoveBySize_xq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIova]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [disjointIova, disjointIovaBool, pairwiseDisjoint, allDisjointFrom, findRemoveByLo, findRemoveBySize, findRemoveByLo_xl, findRemoveByLo_xm, findRemoveByLo_xu, pairwiseDisjoint_findRemoveByLo_xq, findRemoveBySize_xl, findRemoveBySize_xm, findRemoveBySize_xu, pairwiseDisjoint_findRemoveBySize_xq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIova]) <;> (repeat' split) <;> first | rfl | grind [disjointIova, disjointIovaBool, pairwiseDisjoint, allDisjointFrom, findRemoveByLo, findRemoveBySize, findRemoveByLo_xl, findRemoveByLo_xm, findRemoveByLo_xu, pairwiseDisjoint_findRemoveByLo_xq, findRemoveBySize_xl, findRemoveBySize_xm, findRemoveBySize_xu, pairwiseDisjoint_findRemoveBySize_xq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIova]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [disjointIova, disjointIovaBool, pairwiseDisjoint, allDisjointFrom, findRemoveByLo, findRemoveBySize, findRemoveByLo_xl, findRemoveByLo_xm, findRemoveByLo_xu, pairwiseDisjoint_findRemoveByLo_xq, findRemoveBySize_xl, findRemoveBySize_xm, findRemoveBySize_xu, pairwiseDisjoint_findRemoveBySize_xq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIova]) <;> (repeat' split) <;> first | rfl | grind [disjointIova, disjointIovaBool, pairwiseDisjoint, allDisjointFrom, findRemoveByLo, findRemoveBySize, findRemoveByLo_xl, findRemoveByLo_xm, findRemoveByLo_xu, pairwiseDisjoint_findRemoveByLo_xq, findRemoveBySize_xl, findRemoveBySize_xm, findRemoveBySize_xu, pairwiseDisjoint_findRemoveBySize_xq]))
  · (simp_all [disjointIova, disjointIovaBool, pairwiseDisjoint, allDisjointFrom, findRemoveByLo, findRemoveBySize, initIova, stepIova, runIova, ValidIova, iovaWitnessTrace, findRemoveByLo_xl, findRemoveByLo_xm, findRemoveByLo_xu, pairwiseDisjoint_findRemoveByLo_xq, findRemoveBySize_xl, findRemoveBySize_xm, findRemoveBySize_xu, pairwiseDisjoint_findRemoveBySize_xq]; done)
  · (simp_all [disjointIova, disjointIovaBool, pairwiseDisjoint, allDisjointFrom, findRemoveByLo, findRemoveBySize, initIova, stepIova, runIova, ValidIova, iovaWitnessTrace, findRemoveByLo_xl, findRemoveByLo_xm, findRemoveByLo_xu, pairwiseDisjoint_findRemoveByLo_xq, findRemoveBySize_xl, findRemoveBySize_xm, findRemoveBySize_xu, pairwiseDisjoint_findRemoveBySize_xq]; done)
  · (simp_all [disjointIova, disjointIovaBool, pairwiseDisjoint, allDisjointFrom, findRemoveByLo, findRemoveBySize, initIova, stepIova, runIova, ValidIova, iovaWitnessTrace, findRemoveByLo_xl, findRemoveByLo_xm, findRemoveByLo_xu, pairwiseDisjoint_findRemoveByLo_xq, findRemoveBySize_xl, findRemoveBySize_xm, findRemoveBySize_xu, pairwiseDisjoint_findRemoveBySize_xq]; done)
  · (simp_all [disjointIova, disjointIovaBool, pairwiseDisjoint, allDisjointFrom, findRemoveByLo, findRemoveBySize, initIova, stepIova, runIova, ValidIova, iovaWitnessTrace, findRemoveByLo_xl, findRemoveByLo_xm, findRemoveByLo_xu, pairwiseDisjoint_findRemoveByLo_xq, findRemoveBySize_xl, findRemoveBySize_xm, findRemoveBySize_xu, pairwiseDisjoint_findRemoveBySize_xq]; done)
  · (simp_all [disjointIova, disjointIovaBool, pairwiseDisjoint, allDisjointFrom, findRemoveByLo, findRemoveBySize, initIova, stepIova, runIova, ValidIova, iovaWitnessTrace, findRemoveByLo_xl, findRemoveByLo_xm, findRemoveByLo_xu, pairwiseDisjoint_findRemoveByLo_xq, findRemoveBySize_xl, findRemoveBySize_xm, findRemoveBySize_xu, pairwiseDisjoint_findRemoveBySize_xq]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
