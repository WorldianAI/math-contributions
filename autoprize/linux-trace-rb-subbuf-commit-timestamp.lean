/-
  AutoPrize (autoprize.org), problem linux-trace-rb-subbuf-commit-timestamp
  Accepted 2026-12-31, proof id 60259, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem pageBytes_append (l m : List RbEvent) : pageBytes (l ++ m) = pageBytes l + pageBytes m := by
  induction l <;> first | grind [pageBytes] | grind (splits := 20) [pageBytes, Option.isSome]
theorem NonDecTs_so (a : RbEvent) (l : List RbEvent) : NonDecTs (a :: l) ↔ (∀ x ∈ l, a.ts ≤ x.ts) ∧ NonDecTs l := by
  induction l generalizing a <;> first | grind [NonDecTs] | grind (splits := 20) [NonDecTs, Option.isSome]
theorem NonDecTs_st (a : RbEvent) (l : List RbEvent) (h : NonDecTs (a :: l)) : NonDecTs l := by
  induction l <;> first | grind [NonDecTs] | grind (splits := 20) [NonDecTs, Option.isSome]
theorem NonDecTs_sa (b : RbEvent) (l : List RbEvent) (h : NonDecTs l) (h2 : ∀ x ∈ l, x.ts ≤ b.ts) : NonDecTs (l ++ [b]) := by
  induction l <;> first | grind [NonDecTs, NonDecTs_so] | grind (splits := 20) [NonDecTs, NonDecTs_so, Option.isSome]
theorem pageBytes_app_add  (l m : List RbEvent) : pageBytes  (l ++ m) = pageBytes  l + pageBytes  m := by
  induction l <;> first | grind [pageBytes] | grind (splits := 20) [pageBytes, Option.isSome]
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
theorem pageBytes_ml_hh  (l : List RbEvent) (e : RbEvent) (h : e ∈ l) : pageBytes  [e] ≤ pageBytes  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [pageBytes]; omega
                    · have := ih g; simp only [pageBytes] at *; omega
grind_pattern pageBytes_ml_hh => pageBytes  l, e ∈ l
theorem NonDecTs_pw_hh (l : List RbEvent) : NonDecTs l ↔ l.Pairwise (fun uu vv => uu.ts ≤ vv.ts) := by
  induction l with
  | nil => simp [NonDecTs]
  | cons a t ih => first | (simp only [NonDecTs, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NonDecTs]
    | cons c u =>
      simp only [NonDecTs] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NonDecTs_sl_hh (l m : List RbEvent) (h : m.Sublist l) (h2 : NonDecTs l) : NonDecTs m := by
  rw [NonDecTs_pw_hh] at *; exact h2.sublist h
theorem NonDecTs_tail_sq (l : List RbEvent) (h : NonDecTs l) : NonDecTs l.tail := NonDecTs_sl_hh _ _ (List.tail_sublist _) h
theorem NonDecTs_dropLast_sq (l : List RbEvent) (h : NonDecTs l) : NonDecTs l.dropLast := NonDecTs_sl_hh _ _ (List.dropLast_sublist _) h
--auto
def DT (l : List RbEvent) : Prop := l.Pairwise (fun a b => a.ts ≤ b.ts)
theorem nd (l : List RbEvent) : NonDecTs l ↔ DT l := by
  unfold DT; induction l with
  | nil => simp [NonDecTs]
  | cons a t ih =>
    cases t with
    | nil => simp [NonDecTs]
    | cons b r =>
      simp only [NonDecTs]; rw [ih, List.pairwise_cons (l := b :: r)]; constructor
      · intro ⟨h1, h2⟩; refine ⟨fun x hx => ?_, h2⟩; rcases List.mem_cons.1 hx with g | g
        · rw [g]; exact h1
        · exact Nat.le_trans h1 ((List.pairwise_cons.1 h2).1 x g)
      · intro ⟨h1, h2⟩; exact ⟨h1 b (by simp), h2⟩
theorem fa (l : List (List RbEvent)) (p : List RbEvent) : flattenPages (l ++ [p]) = flattenPages l ++ p := by
  induction l with
  | nil => simp [flattenPages]
  | cons a t ih => simp only [List.cons_append, flattenPages, ih, List.append_assoc]
theorem ra (l : List (List RbEvent)) (p : List RbEvent) : ringEvents (l ++ [p]) = ringEvents l + p.length := by
  induction l with
  | nil => simp [ringEvents]
  | cons a t ih => simp only [List.cons_append, ringEvents, ih]; omega
theorem ae (s : RbState) (h : ValidRb s) (L : List RbEvent) (hs : L.Sublist (allEvents s)) (i z t : Nat) (c : ¬ (z == 0 || decide (s.pageCap < z) || decide (t < s.lastTs)) = true) : (∀ e ∈ L ++ [⟨i, z, t⟩], 0 < e.size ∧ e.ts ≤ t) ∧ NonDecTs (L ++ [⟨i, z, t⟩]) := by
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at c
  have m : ∀ e ∈ L, 0 < e.size ∧ e.ts ≤ t := fun e he => by have := h.2.2.2.2.1 e (hs.subset he); omega
  refine ⟨fun e he => ?_, (nd _).2 (List.pairwise_append.2 ⟨((nd _).1 h.2.2.2.2.2.1).sublist hs, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩)⟩
  · rcases List.mem_append.1 he with g | g
    · exact m e g
    · rw [List.mem_singleton.1 g]; dsimp only; omega
  · rw [List.mem_singleton.1 hb]; exact (m a ha).2
theorem s1 (s : RbState) : (s.readerPage ++ flattenPages (s.committed ++ [s.activePage])).Sublist (allEvents s) := by
  rw [fa, ← List.append_assoc]; exact List.Sublist.refl _
theorem s2 (s : RbState) (o : List RbEvent) (r : List (List RbEvent)) (e : s.committed = o :: r) : (s.readerPage ++ flattenPages (r ++ [s.activePage])).Sublist (allEvents s) := by
  unfold allEvents; rw [fa, e, flattenPages, ← List.append_assoc]; exact List.Sublist.append (List.Sublist.append (List.Sublist.refl _) (List.sublist_append_right _ _)) (List.Sublist.refl _)
theorem s3 (s : RbState) : (s.readerPage ++ flattenPages []).Sublist (allEvents s) := by
  simp only [flattenPages, List.append_nil]; unfold allEvents; rw [List.append_assoc]; exact List.sublist_append_left _ _
theorem ow (ops : List RbOp) : ∀ s, (runRb s ops).overwrite = s.overwrite := by
  induction ops with
  | nil => intro s; rfl
  | cons a t ih => intro s; refine (ih _).trans ?_; cases a <;> simp only [stepRb] <;> (repeat' split) <;> rfl
--nohint DT
--nohint nd
--nohint fa
--nohint ra
--nohint ae
--nohint s1
--nohint s2
--nohint s3
--nohint ow

set_option maxHeartbeats 0 in
theorem step_ok (s : RbState) (op : RbOp) (h : ValidRb s) : ValidRb (stepRb s op) := by
  have hv0 := h
  simp only [ValidRb] at h
  cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRb]); (repeat' apply And.intro)))
  · omega
  · grind [pageBytes, pageBytes_append, pageBytes_app_add]
  · grind [pageBytes, pageBytes_append, pageBytes_app_add]
  · omega
  · grind [pageBytes, flattenPages, allEvents, pageBytes_append, pageBytes_app_add]
  · grind [pageBytes, flattenPages, NonDecTs, allEvents, pageBytes_append, NonDecTs_so, NonDecTs_st, NonDecTs_sa, pageBytes_app_add, NonDecTs_tail_sq, NonDecTs_dropLast_sq]
  · grind [pageBytes, ringEvents, pageBytes_append, pageBytes_app_add]
  · grind [pageBytes, pageBytes_append, pageBytes_app_add]
  · omega
  · grind [pageBytes, pageBytes_append, pageBytes_app_add]
  · grind [pageBytes, pageBytes_append, pageBytes_app_add]
  · grind [pageBytes, pageBytes_append, pageBytes_app_add]
  · rename_i c _ _; exact (ae s h _ (s1 s) _ _ _ c).1
  · rename_i c _ _; exact (ae s h _ (s1 s) _ _ _ c).2
  · have q := h.2.2.2.2.2.2.1; rw [ra, List.length_singleton]; omega
  · grind [pageBytes, pageBytes_append, pageBytes_app_add]
  · omega
  · grind [pageBytes, pageBytes_append, pageBytes_app_add]
  · grind [pageBytes, pageBytes_append, pageBytes_app_add]
  · omega
  · grind [pageBytes, flattenPages, allEvents, pageBytes_append, pageBytes_app_add]
  · rename_i c _ _ _ _ e; simp only [allEvents, e]; exact (ae s h _ (s3 s) _ _ _ c).2
  · grind [pageBytes, ringEvents, pageBytes_append, pageBytes_app_add]
  · grind [pageBytes, pageBytes_append, pageBytes_app_add]
  · omega
  · grind [pageBytes, pageBytes_append, pageBytes_app_add]
  · grind [pageBytes, pageBytes_append, pageBytes_app_add]
  · grind [pageBytes, pageBytes_append, pageBytes_app_add]
  · rename_i c _ _ _ _ _ _ e; exact (ae s h _ (s2 s _ _ e) _ _ _ c).1
  · rename_i c _ _ _ _ _ _ e; exact (ae s h _ (s2 s _ _ e) _ _ _ c).2
  · rename_i c _ _ _ _ _ _ e; have q := h.2.2.2.2.2.2.1; rw [e] at q; simp only [ringEvents] at q; rw [ra, List.length_singleton]; omega
  · grind [pageBytes, pageBytes_append, pageBytes_app_add]
  · grind [pageBytes, pageBytes_append, pageBytes_app_add]
  · omega
  · grind [pageBytes, pageBytes_append, pageBytes_app_add]
  · grind []
  · grind [flattenPages, allEvents]
  · grind [flattenPages, NonDecTs, allEvents, NonDecTs_so, NonDecTs_st, NonDecTs_sa, NonDecTs_tail_sq, NonDecTs_dropLast_sq]
  · grind [ringEvents]
  · grind []
  · grind [pageBytes, pageBytes_append, pageBytes_app_add]
  · omega
  · grind [pageBytes, pageBytes_append, pageBytes_app_add]
  · omega
  · grind [flattenPages, allEvents]
  · grind [flattenPages, NonDecTs, allEvents, NonDecTs_so, NonDecTs_st, NonDecTs_sa, NonDecTs_tail_sq, NonDecTs_dropLast_sq]
  · grind [ringEvents]
  · grind []
  · omega
  · omega
  · grind [pageBytes, pageBytes_append, pageBytes_app_add]
  · grind []
  · grind [flattenPages, allEvents]
  · grind [flattenPages, NonDecTs, allEvents, NonDecTs_so, NonDecTs_st, NonDecTs_sa, NonDecTs_tail_sq, NonDecTs_dropLast_sq]
  · grind [ringEvents]
  · grind []
  · (simp_all [Option.isSome] <;> grind [pageBytes, pageBytes_append, pageBytes_app_add])
  · omega
  · grind [pageBytes, pageBytes_append, pageBytes_app_add]
  · grind []
  · grind [flattenPages, allEvents]
  · grind [flattenPages, NonDecTs, allEvents, NonDecTs_so, NonDecTs_st, NonDecTs_sa, NonDecTs_tail_sq, NonDecTs_dropLast_sq]
  · grind [ringEvents]
  · grind []
theorem run_ok (ops : List RbOp) : ∀ s, ValidRb s → ValidRb (runRb s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (pageCap ringCap : Nat) (overwrite : Bool) : ValidRb (initRb pageCap ringCap overwrite) := by
  first | (simp [ValidRb, initRb, pageBytes, ringEvents, flattenPages, NonDecTs, allEvents, pageBytes_append, NonDecTs_so, NonDecTs_st, NonDecTs_sa, pageBytes_app_add, NonDecTs_tail_sq, NonDecTs_dropLast_sq]; done) | grind [ValidRb, initRb, pageBytes, ringEvents, flattenPages, NonDecTs, allEvents, pageBytes_append, NonDecTs_so, NonDecTs_st, NonDecTs_sa, pageBytes_app_add, NonDecTs_tail_sq, NonDecTs_dropLast_sq] | (simp [ValidRb, initRb, pageBytes, ringEvents, flattenPages, NonDecTs, allEvents, pageBytes_append, NonDecTs_so, NonDecTs_st, NonDecTs_sa, pageBytes_app_add, NonDecTs_tail_sq, NonDecTs_dropLast_sq]; omega)
theorem reach_ok (pageCap ringCap : Nat) (overwrite : Bool) (ops : List RbOp) : ValidRb (runRb (initRb pageCap ringCap overwrite) ops) := run_ok ops _ (init_ok pageCap ringCap overwrite)
grind_pattern reach_ok => runRb (initRb pageCap ringCap overwrite) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRb, initRb, pageBytes, ringEvents, flattenPages, NonDecTs, allEvents, pageBytes_append, NonDecTs_so, NonDecTs_st, NonDecTs_sa, pageBytes_app_add, NonDecTs_tail_sq, NonDecTs_dropLast_sq]; done) | grind [ValidRb, initRb, pageBytes, ringEvents, flattenPages, NonDecTs, allEvents, pageBytes_append, NonDecTs_so, NonDecTs_st, NonDecTs_sa, pageBytes_app_add, NonDecTs_tail_sq, NonDecTs_dropLast_sq] | (simp [ValidRb, initRb, pageBytes, ringEvents, flattenPages, NonDecTs, allEvents, pageBytes_append, NonDecTs_so, NonDecTs_st, NonDecTs_sa, pageBytes_app_add, NonDecTs_tail_sq, NonDecTs_dropLast_sq]; omega))
  · rename_i a b ops; exact ((run_ok ops _ (init_ok a b false)).2.2.2.2.2.2.2 (ow _ _)).1
  · rename_i a b ops; exact ((run_ok ops _ (init_ok a b false)).2.2.2.2.2.2.2 (ow _ _)).2
  · rename_i a b ops; have v := run_ok ops _ (init_ok a b false); have x := v.2.2.2.2.2.2.1; have y := (v.2.2.2.2.2.2.2 (ow _ _)).1; omega
  · grind [ValidRb, stepRb, pageBytes, ringEvents, flattenPages, NonDecTs, allEvents, pageBytes_append, NonDecTs_so, NonDecTs_st, NonDecTs_sa, pageBytes_app_add, NonDecTs_tail_sq, NonDecTs_dropLast_sq]
  · grind [ValidRb, stepRb, pageBytes, ringEvents, flattenPages, NonDecTs, allEvents, pageBytes_append, NonDecTs_so, NonDecTs_st, NonDecTs_sa, pageBytes_app_add, NonDecTs_tail_sq, NonDecTs_dropLast_sq]
  · grind [ValidRb, stepRb, pageBytes, ringEvents, flattenPages, NonDecTs, allEvents, pageBytes_append, NonDecTs_so, NonDecTs_st, NonDecTs_sa, pageBytes_app_add, NonDecTs_tail_sq, NonDecTs_dropLast_sq]
  · (simp_all [pageBytes, ringEvents, flattenPages, NonDecTs, allEvents, initRb, stepRb, runRb, ValidRb, rbWitnessTrace, pageBytes_append, NonDecTs_so, NonDecTs_st, NonDecTs_sa, pageBytes_app_add, NonDecTs_tail_sq, NonDecTs_dropLast_sq]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [pageBytes, ringEvents, flattenPages, NonDecTs, allEvents, pageBytes_append, NonDecTs_so, NonDecTs_st, NonDecTs_sa, pageBytes_app_add, NonDecTs_tail_sq, NonDecTs_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [pageBytes, ringEvents, flattenPages, NonDecTs, allEvents, pageBytes_append, NonDecTs_so, NonDecTs_st, NonDecTs_sa, pageBytes_app_add, NonDecTs_tail_sq, NonDecTs_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [pageBytes, ringEvents, flattenPages, NonDecTs, allEvents, pageBytes_append, NonDecTs_so, NonDecTs_st, NonDecTs_sa, pageBytes_app_add, NonDecTs_tail_sq, NonDecTs_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [pageBytes, ringEvents, flattenPages, NonDecTs, allEvents, pageBytes_append, NonDecTs_so, NonDecTs_st, NonDecTs_sa, pageBytes_app_add, NonDecTs_tail_sq, NonDecTs_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [pageBytes, ringEvents, flattenPages, NonDecTs, allEvents, pageBytes_append, NonDecTs_so, NonDecTs_st, NonDecTs_sa, pageBytes_app_add, NonDecTs_tail_sq, NonDecTs_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [pageBytes, ringEvents, flattenPages, NonDecTs, allEvents, pageBytes_append, NonDecTs_so, NonDecTs_st, NonDecTs_sa, pageBytes_app_add, NonDecTs_tail_sq, NonDecTs_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [pageBytes, ringEvents, flattenPages, NonDecTs, allEvents, pageBytes_append, NonDecTs_so, NonDecTs_st, NonDecTs_sa, pageBytes_app_add, NonDecTs_tail_sq, NonDecTs_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [pageBytes, ringEvents, flattenPages, NonDecTs, allEvents, pageBytes_append, NonDecTs_so, NonDecTs_st, NonDecTs_sa, pageBytes_app_add, NonDecTs_tail_sq, NonDecTs_dropLast_sq]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
