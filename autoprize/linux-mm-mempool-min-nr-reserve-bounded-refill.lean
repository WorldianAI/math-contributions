/-
  AutoPrize (autoprize.org), problem linux-mm-mempool-min-nr-reserve-bounded-refill
  Accepted 2026-12-31, proof id 61179, first solver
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
theorem pn (l r : List Nat) (h : l.Perm r) (g : NoDupNat r) : NoDupNat l := (nd _).2 ((h.pairwise_iff (fun h => Ne.symm h)).2 ((nd _).1 g))
theorem fp (i : Nat) (l : List Nat) (h : NoDupNat l) (m : i ∈ l) : l.Perm (i :: l.filter (· != i)) := by
  induction l with
  | nil => cases m
  | cons a t ih =>
    by_cases e : a = i
    · rw [List.filter_cons, if_neg (by simp [e]), List.filter_eq_self.2 (fun x k => by simp; intro q; exact h.1 (by rw [e, ← q]; exact k)), e]
    · rw [List.filter_cons, if_pos (by simp [e])]; rcases List.mem_cons.1 m with m | m
      · exact absurd m.symm e
      · exact ((ih h.2 m).cons a).trans (List.Perm.swap _ _ _)
theorem mk (s t : MempoolState) (h : ValidMempool s) (p : (t.elements ++ t.livePoolElems ++ t.liveBackingElems).Perm (s.elements ++ s.livePoolElems ++ s.liveBackingElems)) (a : t.currNr = t.elements.length) (b : t.currNr ≤ t.minNr) (c : t.nextElemId = s.nextElemId) (d : t.backingFrees = s.backingFrees) : ValidMempool t := by
  refine ⟨a, b, pn _ _ p h.2.2.1, fun x m => by rw [c]; exact h.2.2.2.1 x (p.mem_iff.1 m), ?_⟩
  have := p.length_eq; simp only [List.length_append] at this; have := h.2.2.2.2; omega
theorem su (s t : MempoolState) (h : ValidMempool s) (p : (t.elements ++ t.livePoolElems ++ t.liveBackingElems).Sublist (s.elements ++ s.livePoolElems ++ s.liveBackingElems)) (a : t.currNr = t.elements.length) (b : t.currNr ≤ t.minNr) (c : t.nextElemId = s.nextElemId) (d : t.elements.length + t.livePoolElems.length + t.liveBackingElems.length + t.backingFrees = s.elements.length + s.livePoolElems.length + s.liveBackingElems.length + s.backingFrees) : ValidMempool t :=
  ⟨a, b, ns _ _ h.2.2.1 p, fun x m => by rw [c]; exact h.2.2.2.1 x (p.subset m), by rw [d, c]; exact h.2.2.2.2⟩
theorem gr (s t : MempoolState) (h : ValidMempool s) (k : Nat) (p : (t.elements ++ t.livePoolElems ++ t.liveBackingElems).Perm ((s.elements ++ s.livePoolElems ++ s.liveBackingElems) ++ (List.range k).map (· + s.nextElemId))) (a : t.currNr = t.elements.length) (b : t.currNr ≤ t.minNr) (c : t.nextElemId = s.nextElemId + k) (d : t.backingFrees = s.backingFrees) : ValidMempool t := by
  refine ⟨a, b, pn _ _ p ((nd _).2 (List.pairwise_append.2 ⟨(nd _).1 h.2.2.1, List.Pairwise.map _ (fun a b h e => h (by omega)) List.nodup_range, fun x m y n => ?_⟩)), fun x m => ?_, ?_⟩
  · have := h.2.2.2.1 x m; obtain ⟨z, _, q⟩ := List.mem_map.1 n; omega
  · rcases List.mem_append.1 (p.mem_iff.1 m) with m | m
    · have := h.2.2.2.1 x m; omega
    · obtain ⟨z, n, q⟩ := List.mem_map.1 m; have := List.mem_range.1 n; omega
  · have := p.length_eq; simp only [List.length_append, List.length_map, List.length_range] at this; have := h.2.2.2.2; omega
theorem ini (n : Nat) : ValidMempool (initMempool n) := ⟨by simp [initMempool], Nat.le_refl _, by simp only [initMempool, List.append_nil]; exact (nd _).2 List.nodup_range, fun x m => by simpa [initMempool] using m, by simp [initMempool]⟩
theorem step_ok (s : MempoolState) (o : MempoolOp) (h : ValidMempool s) : ValidMempool (stepMempool s o) := by
  have ⟨h1, h2, h3, h4, h5⟩ := h; have h3' := (nd _).1 h3
  have nL : NoDupNat s.livePoolElems := (nd _).2 (List.pairwise_append.1 (List.pairwise_append.1 h3').1).2.1
  have nB : NoDupNat s.liveBackingElems := (nd _).2 (List.pairwise_append.1 h3').2.1
  cases o with
  | setBacking a => exact h
  | mempoolAlloc =>
    simp only [stepMempool]; split
    · exact gr s _ h 1 (by dsimp only; rw [← List.append_assoc]; simp [List.range_succ]) h1 h2 rfl rfl
    · split
      · exact h
      · rename_i e r E; rw [E] at h1; simp only [List.length_cons] at h1
        exact mk s _ h (by dsimp only; rw [E]; exact List.perm_iff_count.2 fun a => by simp only [List.count_append, List.count_cons, List.count_nil]; omega) (by dsimp only; omega) (by dsimp only; omega) rfl rfl
  | mempoolFree i =>
    simp only [stepMempool]; split
    · rename_i m; have p := fp i _ nL m; have pl := p.length_eq; simp only [List.length_cons] at pl; split
      · exact mk s _ h (List.perm_iff_count.2 fun a => by have := p.count_eq a; simp only [List.count_append, List.count_cons] at this ⊢; omega) (by simp only [List.length_cons]; omega) (by dsimp only; omega) rfl rfl
      · exact su s _ h (((List.Sublist.refl _).append List.filter_sublist).append (List.Sublist.refl _)) h1 h2 rfl (by dsimp only; omega)
    · split
      · rename_i m; have p := fp i _ nB m; have pl := p.length_eq; simp only [List.length_cons] at pl; split
        · exact mk s _ h (List.perm_iff_count.2 fun a => by have := p.count_eq a; simp only [List.count_append, List.count_cons] at this ⊢; omega) (by simp only [List.length_cons]; omega) (by dsimp only; omega) rfl rfl
        · exact su s _ h ((List.Sublist.refl _).append List.filter_sublist) h1 h2 rfl (by dsimp only; omega)
      · exact h
  | mempoolResize n =>
    simp only [stepMempool]; split
    · exact su s _ h (((List.drop_sublist _ _).append (List.Sublist.refl _)).append (List.Sublist.refl _)) (by simp only [List.length_drop]; omega) (Nat.le_refl _) rfl (by simp only [List.length_drop]; omega)
    · split
      · exact gr s _ h (n - s.currNr) (List.perm_iff_count.2 fun a => by simp only [List.count_append]; omega) (by simp only [List.length_append, List.length_map, List.length_range]; omega) (Nat.le_refl _) rfl rfl
      · exact ⟨h1, by dsimp only; omega, h3, h4, h5⟩
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint pn
--nohint fp
--nohint mk
--nohint su
--nohint gr
--nohint ini



theorem run_ok (ops : List MempoolOp) : ∀ s, ValidMempool s → ValidMempool (runMempool s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ (ini _)
  · grind [ValidMempool, stepMempool, NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidMempool, stepMempool, NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidMempool, stepMempool, NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidMempool, stepMempool, NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidMempool, stepMempool, NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidMempool, stepMempool, NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidMempool, stepMempool, NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidMempool, stepMempool, NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidMempool, stepMempool, NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidMempool, stepMempool, NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidMempool, stepMempool, NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidMempool, stepMempool, NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidMempool, stepMempool, NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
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
