/-
  AutoPrize (autoprize.org), problem linux-net-inet-frag-disjoint-tiling-fsm
  Accepted 2026-12-31, proof id 59663, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem allPosSz_mem (l : List Frag) (e : Frag) (h : allPosSz l) (hm : e ∈ l) : 1 ≤ e.sz := by
  induction l <;> first | grind [allPosSz] | grind (splits := 20) [allPosSz, Option.isSome]
theorem sumSizes_append (l m : List Frag) : sumSizes (l ++ m) = sumSizes l + sumSizes m := by
  induction l <;> first | grind [sumSizes] | grind (splits := 20) [sumSizes, Option.isSome]
theorem allPosSz_append (l m : List Frag) : allPosSz (l ++ m) ↔ allPosSz l ∧ allPosSz m := by
  induction l <;> first | grind [allPosSz] | grind (splits := 20) [allPosSz, Option.isSome]
theorem insertFrag_ins_len (f : Frag) (l : List Frag) : (insertFrag f l).length = l.length + 1 := by
  induction l <;> first | grind [insertFrag] | grind (splits := 20) [insertFrag, Option.isSome]
theorem insertFrag_ins (f : Frag) (l : List Frag) (x : Frag) : x ∈ insertFrag f l ↔ x = f ∨ x ∈ l := by
  induction l <;> first | grind [insertFrag] | grind (splits := 20) [insertFrag, Option.isSome]
theorem sumSizes_insertFrag (f : Frag) (l : List Frag) : sumSizes (insertFrag f l) = sumSizes l + (f.sz) := by
  induction l <;> first | grind [insertFrag, sumSizes] | grind (splits := 20) [insertFrag, sumSizes, Option.isSome]
theorem allPosSz_insertFrag (f : Frag) (l : List Frag) (h : allPosSz l) (ha : 1 ≤ f.sz) : allPosSz (insertFrag f l) := by
  induction l <;> first | grind [insertFrag, allPosSz] | grind (splits := 20) [insertFrag, allPosSz, Option.isSome]
theorem allPosSz_cat (l m : List Frag) : allPosSz (l ++ m) ↔ allPosSz l ∧ allPosSz m := by
  induction l <;> first | grind [allPosSz] | grind (splits := 20) [allPosSz, Option.isSome]
theorem anyOverlap_gx (f : Frag) (l : List Frag) : anyOverlap f l = true ↔ ∃ x ∈ l, (overlaps f x) := by
  induction l <;> first | grind [anyOverlap] | grind (splits := 20) [anyOverlap, Option.isSome]
theorem allPosSz_gp  (l : List Frag) (x : Frag) (h : allPosSz l) (hm : x ∈ l) : (1 ≤ x.sz) := by
  induction l <;> first | grind [allPosSz] | grind (splits := 20) [allPosSz, Option.isSome]
theorem disjointSorted_so (a : Frag) (l : List Frag) : disjointSorted (a :: l) ↔ (∀ x ∈ l, a.off + a.sz ≤ x.off) ∧ disjointSorted l := by
  induction l generalizing a <;> first | grind [disjointSorted] | grind (splits := 20) [disjointSorted, Option.isSome]
theorem disjointSorted_st (a : Frag) (l : List Frag) (h : disjointSorted (a :: l)) : disjointSorted l := by
  induction l <;> first | grind [disjointSorted] | grind (splits := 20) [disjointSorted, Option.isSome]
theorem disjointSorted_sa (b : Frag) (l : List Frag) (h : disjointSorted l) (h2 : ∀ x ∈ l, x.off + x.sz ≤ b.off) : disjointSorted (l ++ [b]) := by
  induction l <;> first | grind [disjointSorted, disjointSorted_so] | grind (splits := 20) [disjointSorted, disjointSorted_so, Option.isSome]
theorem insertFrag_mem (r x : Frag) (l : List Frag) (h : x ∈ insertFrag r l) : x = r ∨ x ∈ l := by
  induction l <;> first | grind [insertFrag] | grind (splits := 20) [insertFrag, Option.isSome]
theorem anyOverlap_app_or (f : Frag) (l m : List Frag) : anyOverlap f (l ++ m) = (anyOverlap f l || anyOverlap f m) := by
  induction l <;> first | grind [anyOverlap] | grind (splits := 20) [anyOverlap, Option.isSome]
theorem sumSizes_app_add  (l m : List Frag) : sumSizes  (l ++ m) = sumSizes  l + sumSizes  m := by
  induction l <;> first | grind [sumSizes] | grind (splits := 20) [sumSizes, Option.isSome]
theorem sc (a : Frag) (l : List Frag) : disjointSorted (a :: l) ↔ (∀ x ∈ l, a.off + a.sz ≤ x.off) ∧ disjointSorted l := by
  induction l generalizing a with
  | nil => simp [disjointSorted]
  | cons b r ih =>
    constructor
    · intro h; refine ⟨?_, h.2⟩; intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h.1
      · have := ((ih b).1 h.2).1 x hx; have := h.1; omega
    · intro h; exact ⟨h.1 b (by simp), h.2⟩
theorem ov (f : Frag) (l : List Frag) (h : anyOverlap f l = false) : ∀ x ∈ l, ¬ (f.off < x.off + x.sz ∧ x.off < f.off + f.sz) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [anyOverlap, Bool.or_eq_false_iff, overlaps, decide_eq_false_iff_not] at h
    intro x hx; rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact ih h.2 x hx
theorem ap (l : List Frag) : allPosSz l ↔ ∀ x ∈ l, 1 ≤ x.sz := by
  induction l <;> simp_all [allPosSz]
theorem fm (f x : Frag) (l : List Frag) : x ∈ insertFrag f l ↔ x = f ∨ x ∈ l := by
  induction l with
  | nil => simp [insertFrag]
  | cons a r ih => simp only [insertFrag]; split
                   · simp
                   · simp only [List.mem_cons, ih]; exact ⟨fun h => by rcases h with h | h | h <;> simp [h], fun h => by rcases h with h | h | h <;> simp [h]⟩
theorem fs (f : Frag) (l : List Frag) : sumSizes (insertFrag f l) = sumSizes l + f.sz ∧ (insertFrag f l).length = l.length + 1 ∧ maxEnd (insertFrag f l) = max (maxEnd l) (f.off + f.sz) := by
  induction l with
  | nil => simp [insertFrag, sumSizes, maxEnd]
  | cons a r ih => simp only [insertFrag]; split <;> simp only [sumSizes, maxEnd, List.length_cons] <;> refine ⟨?_, ?_, ?_⟩ <;> (try omega) <;> (try simp only [Nat.max_def] at *) <;> (repeat' split) <;> (try split at ih) <;> omega
theorem fd (f : Frag) (l : List Frag) (h0 : 1 ≤ f.sz) (h : disjointSorted l) (h1 : ∀ x ∈ l, 1 ≤ x.sz) (h2 : ∀ x ∈ l, ¬ (f.off < x.off + x.sz ∧ x.off < f.off + f.sz)) : disjointSorted (insertFrag f l) := by
  induction l with
  | nil => trivial
  | cons a r ih =>
    have p := h1 a (by simp); have q := h2 a (by simp)
    simp only [insertFrag]; split
    · exact ⟨by omega, h⟩
    · rw [sc] at h ⊢
      refine ⟨?_, ih h.2 (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) (fun x hx => h2 x (List.mem_cons_of_mem _ hx))⟩
      intro x hx; rcases (fm _ _ _).1 hx with rfl | hx
      · omega
      · exact h.1 x hx
theorem sm (l : List Frag) : ∀ c, disjointSorted l → (∀ x ∈ l, c ≤ x.off) → l ≠ [] → sumSizes l + c ≤ maxEnd l := by
  induction l with
  | nil => intro c _ _ h; exact absurd rfl h
  | cons a t ih =>
    intro c h h1 _
    have h3 := (sc _ _).1 h
    have := h1 a (by simp)
    simp only [sumSizes, maxEnd]
    by_cases e : t = []
    · subst e; simp [sumSizes]; omega
    · have := ih (a.off + a.sz) h3.2 h3.1 e; omega
theorem s0 (l : List Frag) (h : disjointSorted l) : sumSizes l ≤ maxEnd l := by
  by_cases e : l = []
  · subst e; exact Nat.le_refl _
  · have := sm l 0 h (fun _ _ => Nat.zero_le _) e; omega
theorem ctg (l : List Frag) (T : Nat) : ∀ c, disjointSorted l → (∀ x ∈ l, c ≤ x.off) → sumSizes l + c = T → maxEnd l ≤ T → contiguousFrom c T l := by
  induction l with
  | nil => intro c _ _ h _; simp only [sumSizes] at h; show c = T; omega
  | cons a t ih =>
    intro c h h1 h2 h4
    have h3 := (sc _ _).1 h
    have h5 := h1 a (by simp)
    have h6 := sm (a :: t) a.off h (by
      intro x hx; rcases List.mem_cons.1 hx with rfl | hx
      · exact Nat.le_refl _
      · have := h3.1 x hx; omega) (by simp)
    have e : a.off = c := by omega
    refine ⟨e, ih _ h3.2 (fun x hx => by have := h3.1 x hx; omega) ?_ ?_⟩
    · simp only [sumSizes] at h2; omega
    · simp only [maxEnd] at h4; omega
theorem cr (s : FragQState) (o z : Nat) (T : Option Nat) (r : Nat) (h : ValidFragQ s) (hz : 1 ≤ z) (ho : anyOverlap ⟨o, z⟩ s.frags = false) (hT : ∀ l, T = some l → maxEnd s.frags ≤ l ∧ o + z ≤ l) : ValidFragQ { frags := insertFrag ⟨o, z⟩ s.frags, meat := s.meat + z, totalLen := T, accepted := s.accepted + 1, rejected := r } := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [ap] at h1
  have f := fs ⟨o, z⟩ s.frags
  have d := fd ⟨o, z⟩ s.frags hz h2 h1 (ov _ _ ho)
  have q := s0 _ d
  refine ⟨?_, d, by dsimp only; rw [f.1]; dsimp only; omega, by dsimp only; rw [f.2.1]; omega, ?_⟩
  · rw [ap]; intro x hx; rcases (fm _ _ _).1 hx with rfl | hx
    · exact hz
    · exact h1 x hx
  · intro l hl; have := hT l hl
    rw [f.1, f.2.2] at q
    dsimp only at q ⊢; rw [f.2.2]; dsimp only; omega
theorem step_ok (s : FragQState) (op : FragOp) (h : ValidFragQ s) : ValidFragQ (stepFrag s op) := by
  cases op with
  | recv o z m =>
    cases e : s.totalLen with
    | none =>
      simp only [stepFrag, e]; split
      · have := h; simp only [ValidFragQ, e] at this ⊢; exact this
      · rename_i c; simp at c
        refine cr s o z _ _ h (by omega) c.1.2 ?_
        intro l hl; cases m with
        | true => simp at hl
        | false => simp at hl c; omega
    | some l0 =>
      simp only [stepFrag, e]; split
      · have := h; simp only [ValidFragQ, e] at this ⊢; exact this
      · rename_i c; simp at c
        have h5 := h.2.2.2.2 l0 e
        refine cr s o z _ _ h (by omega) c.1.2 ?_
        intro l hl; cases m with
        | true => simp at hl c; omega
        | false => simp at c
--nohint sc
--nohint ov
--nohint ap
--nohint fm
--nohint fs
--nohint fd
--nohint sm
--nohint s0
--nohint ctg
--nohint cr


theorem run_ok (ops : List FragOp) : ∀ s, ValidFragQ s → ValidFragQ (runFrag s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidFragQ (initFragQ ) := by
  first | (simp [ValidFragQ, initFragQ, overlaps, anyOverlap, insertFrag, sumSizes, maxEnd, allPosSz, disjointSorted, contiguousFrom, isComplete, allPosSz_mem, sumSizes_append, allPosSz_append, insertFrag_ins_len, insertFrag_ins, sumSizes_insertFrag, allPosSz_insertFrag, allPosSz_cat, anyOverlap_gx, allPosSz_gp, disjointSorted_so, disjointSorted_st, disjointSorted_sa, insertFrag_mem, anyOverlap_app_or, sumSizes_app_add]; done) | grind [ValidFragQ, initFragQ, overlaps, anyOverlap, insertFrag, sumSizes, maxEnd, allPosSz, disjointSorted, contiguousFrom, isComplete, allPosSz_mem, sumSizes_append, allPosSz_append, insertFrag_ins_len, insertFrag_ins, sumSizes_insertFrag, allPosSz_insertFrag, allPosSz_cat, anyOverlap_gx, allPosSz_gp, disjointSorted_so, disjointSorted_st, disjointSorted_sa, insertFrag_mem, anyOverlap_app_or, sumSizes_app_add] | (simp [ValidFragQ, initFragQ, overlaps, anyOverlap, insertFrag, sumSizes, maxEnd, allPosSz, disjointSorted, contiguousFrom, isComplete, allPosSz_mem, sumSizes_append, allPosSz_append, insertFrag_ins_len, insertFrag_ins, sumSizes_insertFrag, allPosSz_insertFrag, allPosSz_cat, anyOverlap_gx, allPosSz_gp, disjointSorted_so, disjointSorted_st, disjointSorted_sa, insertFrag_mem, anyOverlap_app_or, sumSizes_app_add]; omega)
theorem reach_ok  (ops : List FragOp) : ValidFragQ (runFrag (initFragQ ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runFrag (initFragQ ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidFragQ, initFragQ, overlaps, anyOverlap, insertFrag, sumSizes, maxEnd, allPosSz, disjointSorted, contiguousFrom, isComplete, allPosSz_mem, sumSizes_append, allPosSz_append, insertFrag_ins_len, insertFrag_ins, sumSizes_insertFrag, allPosSz_insertFrag, allPosSz_cat, anyOverlap_gx, allPosSz_gp, disjointSorted_so, disjointSorted_st, disjointSorted_sa, insertFrag_mem, anyOverlap_app_or, sumSizes_app_add]; done) | grind [ValidFragQ, initFragQ, overlaps, anyOverlap, insertFrag, sumSizes, maxEnd, allPosSz, disjointSorted, contiguousFrom, isComplete, allPosSz_mem, sumSizes_append, allPosSz_append, insertFrag_ins_len, insertFrag_ins, sumSizes_insertFrag, allPosSz_insertFrag, allPosSz_cat, anyOverlap_gx, allPosSz_gp, disjointSorted_so, disjointSorted_st, disjointSorted_sa, insertFrag_mem, anyOverlap_app_or, sumSizes_app_add] | (simp [ValidFragQ, initFragQ, overlaps, anyOverlap, insertFrag, sumSizes, maxEnd, allPosSz, disjointSorted, contiguousFrom, isComplete, allPosSz_mem, sumSizes_append, allPosSz_append, insertFrag_ins_len, insertFrag_ins, sumSizes_insertFrag, allPosSz_insertFrag, allPosSz_cat, anyOverlap_gx, allPosSz_gp, disjointSorted_so, disjointSorted_st, disjointSorted_sa, insertFrag_mem, anyOverlap_app_or, sumSizes_app_add]; omega))
  · rename_i s l h h1 h2
    have h3 : s.meat = l := by simpa [isComplete, h1] using h2
    exact ctg _ _ 0 h.2.1 (fun _ _ => Nat.zero_le _) (by have := h.2.2.1; omega) (h.2.2.2.2 l h1).1
  · (simp_all [overlaps, anyOverlap, insertFrag, sumSizes, maxEnd, allPosSz, disjointSorted, contiguousFrom, initFragQ, stepFrag, runFrag, isComplete, ValidFragQ, fragWitnessOps, allPosSz_mem, sumSizes_append, allPosSz_append, insertFrag_ins_len, insertFrag_ins, sumSizes_insertFrag, allPosSz_insertFrag, allPosSz_cat, anyOverlap_gx, allPosSz_gp, disjointSorted_so, disjointSorted_st, disjointSorted_sa, insertFrag_mem, anyOverlap_app_or, sumSizes_app_add]; done)
  · (simp_all [overlaps, anyOverlap, insertFrag, sumSizes, maxEnd, allPosSz, disjointSorted, contiguousFrom, initFragQ, stepFrag, runFrag, isComplete, ValidFragQ, fragWitnessOps, allPosSz_mem, sumSizes_append, allPosSz_append, insertFrag_ins_len, insertFrag_ins, sumSizes_insertFrag, allPosSz_insertFrag, allPosSz_cat, anyOverlap_gx, allPosSz_gp, disjointSorted_so, disjointSorted_st, disjointSorted_sa, insertFrag_mem, anyOverlap_app_or, sumSizes_app_add]; done)
  · (simp_all [overlaps, anyOverlap, insertFrag, sumSizes, maxEnd, allPosSz, disjointSorted, contiguousFrom, initFragQ, stepFrag, runFrag, isComplete, ValidFragQ, fragWitnessOps, allPosSz_mem, sumSizes_append, allPosSz_append, insertFrag_ins_len, insertFrag_ins, sumSizes_insertFrag, allPosSz_insertFrag, allPosSz_cat, anyOverlap_gx, allPosSz_gp, disjointSorted_so, disjointSorted_st, disjointSorted_sa, insertFrag_mem, anyOverlap_app_or, sumSizes_app_add]; done)
  · (simp_all [overlaps, anyOverlap, insertFrag, sumSizes, maxEnd, allPosSz, disjointSorted, contiguousFrom, initFragQ, stepFrag, runFrag, isComplete, ValidFragQ, fragWitnessOps, allPosSz_mem, sumSizes_append, allPosSz_append, insertFrag_ins_len, insertFrag_ins, sumSizes_insertFrag, allPosSz_insertFrag, allPosSz_cat, anyOverlap_gx, allPosSz_gp, disjointSorted_so, disjointSorted_st, disjointSorted_sa, insertFrag_mem, anyOverlap_app_or, sumSizes_app_add]; done)
  · (simp_all [overlaps, anyOverlap, insertFrag, sumSizes, maxEnd, allPosSz, disjointSorted, contiguousFrom, initFragQ, stepFrag, runFrag, isComplete, ValidFragQ, fragWitnessOps, allPosSz_mem, sumSizes_append, allPosSz_append, insertFrag_ins_len, insertFrag_ins, sumSizes_insertFrag, allPosSz_insertFrag, allPosSz_cat, anyOverlap_gx, allPosSz_gp, disjointSorted_so, disjointSorted_st, disjointSorted_sa, insertFrag_mem, anyOverlap_app_or, sumSizes_app_add]; done)
  · (simp_all [overlaps, anyOverlap, insertFrag, sumSizes, maxEnd, allPosSz, disjointSorted, contiguousFrom, initFragQ, stepFrag, runFrag, isComplete, ValidFragQ, fragWitnessOps, allPosSz_mem, sumSizes_append, allPosSz_append, insertFrag_ins_len, insertFrag_ins, sumSizes_insertFrag, allPosSz_insertFrag, allPosSz_cat, anyOverlap_gx, allPosSz_gp, disjointSorted_so, disjointSorted_st, disjointSorted_sa, insertFrag_mem, anyOverlap_app_or, sumSizes_app_add]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFrag]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [overlaps, anyOverlap, insertFrag, sumSizes, maxEnd, allPosSz, disjointSorted, contiguousFrom, isComplete, allPosSz_mem, sumSizes_append, allPosSz_append, insertFrag_ins_len, insertFrag_ins, sumSizes_insertFrag, allPosSz_insertFrag, allPosSz_cat, anyOverlap_gx, allPosSz_gp, disjointSorted_so, disjointSorted_st, disjointSorted_sa, insertFrag_mem, anyOverlap_app_or, sumSizes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFrag]) <;> (repeat' split) <;> first | rfl | grind [overlaps, anyOverlap, insertFrag, sumSizes, maxEnd, allPosSz, disjointSorted, contiguousFrom, isComplete, allPosSz_mem, sumSizes_append, allPosSz_append, insertFrag_ins_len, insertFrag_ins, sumSizes_insertFrag, allPosSz_insertFrag, allPosSz_cat, anyOverlap_gx, allPosSz_gp, disjointSorted_so, disjointSorted_st, disjointSorted_sa, insertFrag_mem, anyOverlap_app_or, sumSizes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFrag]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [overlaps, anyOverlap, insertFrag, sumSizes, maxEnd, allPosSz, disjointSorted, contiguousFrom, isComplete, allPosSz_mem, sumSizes_append, allPosSz_append, insertFrag_ins_len, insertFrag_ins, sumSizes_insertFrag, allPosSz_insertFrag, allPosSz_cat, anyOverlap_gx, allPosSz_gp, disjointSorted_so, disjointSorted_st, disjointSorted_sa, insertFrag_mem, anyOverlap_app_or, sumSizes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFrag]) <;> (repeat' split) <;> first | rfl | grind [overlaps, anyOverlap, insertFrag, sumSizes, maxEnd, allPosSz, disjointSorted, contiguousFrom, isComplete, allPosSz_mem, sumSizes_append, allPosSz_append, insertFrag_ins_len, insertFrag_ins, sumSizes_insertFrag, allPosSz_insertFrag, allPosSz_cat, anyOverlap_gx, allPosSz_gp, disjointSorted_so, disjointSorted_st, disjointSorted_sa, insertFrag_mem, anyOverlap_app_or, sumSizes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFrag]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [overlaps, anyOverlap, insertFrag, sumSizes, maxEnd, allPosSz, disjointSorted, contiguousFrom, isComplete, allPosSz_mem, sumSizes_append, allPosSz_append, insertFrag_ins_len, insertFrag_ins, sumSizes_insertFrag, allPosSz_insertFrag, allPosSz_cat, anyOverlap_gx, allPosSz_gp, disjointSorted_so, disjointSorted_st, disjointSorted_sa, insertFrag_mem, anyOverlap_app_or, sumSizes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFrag]) <;> (repeat' split) <;> first | rfl | grind [overlaps, anyOverlap, insertFrag, sumSizes, maxEnd, allPosSz, disjointSorted, contiguousFrom, isComplete, allPosSz_mem, sumSizes_append, allPosSz_append, insertFrag_ins_len, insertFrag_ins, sumSizes_insertFrag, allPosSz_insertFrag, allPosSz_cat, anyOverlap_gx, allPosSz_gp, disjointSorted_so, disjointSorted_st, disjointSorted_sa, insertFrag_mem, anyOverlap_app_or, sumSizes_app_add]))
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runFrag, overlaps, anyOverlap, insertFrag, sumSizes, maxEnd, allPosSz, disjointSorted, contiguousFrom, isComplete, allPosSz_mem, sumSizes_append, allPosSz_append, insertFrag_ins_len, insertFrag_ins, sumSizes_insertFrag, allPosSz_insertFrag, allPosSz_cat, anyOverlap_gx, allPosSz_gp, disjointSorted_so, disjointSorted_st, disjointSorted_sa, insertFrag_mem, anyOverlap_app_or, sumSizes_app_add]
       | cons op t ih =>
         simp only [runFrag] at *
         have h1 := ih (stepFrag s op)
         cases op <;> simp only [stepFrag] at * <;> (repeat' split at *) <;> first | omega | grind [ValidFragQ, overlaps, anyOverlap, insertFrag, sumSizes, maxEnd, allPosSz, disjointSorted, contiguousFrom, isComplete, allPosSz_mem, sumSizes_append, allPosSz_append, insertFrag_ins_len, insertFrag_ins, sumSizes_insertFrag, allPosSz_insertFrag, allPosSz_cat, anyOverlap_gx, allPosSz_gp, disjointSorted_so, disjointSorted_st, disjointSorted_sa, insertFrag_mem, anyOverlap_app_or, sumSizes_app_add])
  · (with_reducible apply run_ok; first | (simp [ValidFragQ, initFragQ, overlaps, anyOverlap, insertFrag, sumSizes, maxEnd, allPosSz, disjointSorted, contiguousFrom, isComplete, allPosSz_mem, sumSizes_append, allPosSz_append, insertFrag_ins_len, insertFrag_ins, sumSizes_insertFrag, allPosSz_insertFrag, allPosSz_cat, anyOverlap_gx, allPosSz_gp, disjointSorted_so, disjointSorted_st, disjointSorted_sa, insertFrag_mem, anyOverlap_app_or, sumSizes_app_add]; done) | grind [ValidFragQ, initFragQ, overlaps, anyOverlap, insertFrag, sumSizes, maxEnd, allPosSz, disjointSorted, contiguousFrom, isComplete, allPosSz_mem, sumSizes_append, allPosSz_append, insertFrag_ins_len, insertFrag_ins, sumSizes_insertFrag, allPosSz_insertFrag, allPosSz_cat, anyOverlap_gx, allPosSz_gp, disjointSorted_so, disjointSorted_st, disjointSorted_sa, insertFrag_mem, anyOverlap_app_or, sumSizes_app_add] | (simp [ValidFragQ, initFragQ, overlaps, anyOverlap, insertFrag, sumSizes, maxEnd, allPosSz, disjointSorted, contiguousFrom, isComplete, allPosSz_mem, sumSizes_append, allPosSz_append, insertFrag_ins_len, insertFrag_ins, sumSizes_insertFrag, allPosSz_insertFrag, allPosSz_cat, anyOverlap_gx, allPosSz_gp, disjointSorted_so, disjointSorted_st, disjointSorted_sa, insertFrag_mem, anyOverlap_app_or, sumSizes_app_add]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rfl
