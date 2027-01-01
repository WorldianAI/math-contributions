/-
  AutoPrize (autoprize.org), problem linux-fs-xfs-bmap-extent-nonoverlap-unwritten-split-nblocks
  Accepted 2026-12-31, proof id 59768, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumBlocks_append (l m : List XfsExtent) : sumBlocks (l ++ m) = sumBlocks l + sumBlocks m := by
  induction l <;> first | grind [sumBlocks] | grind (splits := 20) [sumBlocks, Option.isSome]
theorem writtenBlocks_append (l m : List XfsExtent) : writtenBlocks (l ++ m) = writtenBlocks l + writtenBlocks m := by
  induction l <;> first | grind [writtenBlocks] | grind (splits := 20) [writtenBlocks, Option.isSome]
theorem unwrittenBlocks_append (l m : List XfsExtent) : unwrittenBlocks (l ++ m) = unwrittenBlocks l + unwrittenBlocks m := by
  induction l <;> first | grind [unwrittenBlocks] | grind (splits := 20) [unwrittenBlocks, Option.isSome]
theorem coalesceExtents_len_le  (l : List XfsExtent) : (coalesceExtents  l).length ≤ l.length := by
  induction l <;> first | grind [coalesceExtents] | grind (splits := 20) [coalesceExtents, Option.isSome]
theorem sumBlocks_coalesceExtents_eq  (l : List XfsExtent) : sumBlocks (coalesceExtents  l) = sumBlocks l := by
  induction l <;> first | grind [coalesceExtents, sumBlocks] | grind (splits := 20) [coalesceExtents, sumBlocks, Option.isSome]
theorem sumBlocks_coalesceExtents_le  (l : List XfsExtent) : sumBlocks (coalesceExtents  l) ≤ sumBlocks l := by
  induction l <;> first | grind [coalesceExtents, sumBlocks] | grind (splits := 20) [coalesceExtents, sumBlocks, Option.isSome]
theorem insertExtSorted_ins_len (ne : XfsExtent) (l : List XfsExtent) : (insertExtSorted ne l).length = l.length + 1 := by
  induction l <;> first | grind [insertExtSorted] | grind (splits := 20) [insertExtSorted, Option.isSome]
theorem insertExtSorted_ins (ne : XfsExtent) (l : List XfsExtent) (x : XfsExtent) : x ∈ insertExtSorted ne l ↔ x = ne ∨ x ∈ l := by
  induction l <;> first | grind [insertExtSorted] | grind (splits := 20) [insertExtSorted, Option.isSome]
theorem sumBlocks_insertExtSorted (ne : XfsExtent) (l : List XfsExtent) : sumBlocks (insertExtSorted ne l) = sumBlocks l + (ne.blockcount) := by
  induction l <;> first | grind [insertExtSorted, sumBlocks] | grind (splits := 20) [insertExtSorted, sumBlocks, Option.isSome]
theorem writtenBlocks_insertExtSorted (ne : XfsExtent) (l : List XfsExtent) : writtenBlocks (insertExtSorted ne l) = writtenBlocks l + ((if ne.state == .extNorm then ne.blockcount else 0)) := by
  induction l <;> first | grind [insertExtSorted, writtenBlocks] | grind (splits := 20) [insertExtSorted, writtenBlocks, Option.isSome]
theorem unwrittenBlocks_insertExtSorted (ne : XfsExtent) (l : List XfsExtent) : unwrittenBlocks (insertExtSorted ne l) = unwrittenBlocks l + ((if ne.state == .extUnwritten then ne.blockcount else 0)) := by
  induction l <;> first | grind [insertExtSorted, unwrittenBlocks] | grind (splits := 20) [insertExtSorted, unwrittenBlocks, Option.isSome]
theorem rangeDisjointExt_ga (off cnt : Nat) (l : List XfsExtent) : rangeDisjointExt off cnt l = true ↔ ∀ x ∈ l, ((x.startoff + x.blockcount ≤ off || off + cnt ≤ x.startoff)) := by
  induction l <;> first | grind [rangeDisjointExt] | grind (splits := 20) [rangeDisjointExt, Option.isSome]
theorem NoAdjacentMergeable_st (a : XfsExtent) (l : List XfsExtent) (h : NoAdjacentMergeable (a :: l)) : NoAdjacentMergeable l := by
  induction l <;> first | grind [NoAdjacentMergeable] | grind (splits := 20) [NoAdjacentMergeable, Option.isSome]
theorem insertExtSorted_mem (r x : XfsExtent) (l : List XfsExtent) (h : x ∈ insertExtSorted r l) : x = r ∨ x ∈ l := by
  induction l <;> first | grind [insertExtSorted] | grind (splits := 20) [insertExtSorted, Option.isSome]
theorem rangeDisjointExt_app_and (off cnt : Nat) (l m : List XfsExtent) : rangeDisjointExt off cnt (l ++ m) = (rangeDisjointExt off cnt l && rangeDisjointExt off cnt m) := by
  induction l <;> first | grind [rangeDisjointExt] | grind (splits := 20) [rangeDisjointExt, Option.isSome]
theorem sumBlocks_app_add  (l m : List XfsExtent) : sumBlocks  (l ++ m) = sumBlocks  l + sumBlocks  m := by
  induction l <;> first | grind [sumBlocks] | grind (splits := 20) [sumBlocks, Option.isSome]
theorem writtenBlocks_app_add  (l m : List XfsExtent) : writtenBlocks  (l ++ m) = writtenBlocks  l + writtenBlocks  m := by
  induction l <;> first | grind [writtenBlocks] | grind (splits := 20) [writtenBlocks, Option.isSome]
theorem unwrittenBlocks_app_add  (l m : List XfsExtent) : unwrittenBlocks  (l ++ m) = unwrittenBlocks  l + unwrittenBlocks  m := by
  induction l <;> first | grind [unwrittenBlocks] | grind (splits := 20) [unwrittenBlocks, Option.isSome]
--w103
def SS : List XfsExtent → Prop
  | [] => True
  | a :: r => 0 < a.blockcount ∧ (∀ x ∈ r, a.startoff + a.blockcount ≤ x.startoff) ∧ SS r
theorem s1 (l : List XfsExtent) (h : SortedNonOverlapping l) : SS l := by
  induction l with
  | nil => trivial
  | cons a t ih => cases t with
    | nil => exact ⟨h, by simp, trivial⟩
    | cons b r => have q := ih h.2.2; refine ⟨h.1, fun x hx => ?_, q⟩; have := h.2.1; rcases List.mem_cons.1 hx with e | e
                  · rw [e]; exact this
                  · have := q.2.1 x e; omega
theorem s2 (l : List XfsExtent) (h : SS l) : SortedNonOverlapping l := by
  induction l with
  | nil => trivial
  | cons a t ih => cases t with
    | nil => exact h.1
    | cons b r => exact ⟨h.1, h.2.1 b (by simp), ih h.2.2⟩
theorem cm (l : List XfsExtent) (b : Nat) (h : ∀ x ∈ l, b ≤ x.startoff) : ∀ x ∈ coalesceExtents l, b ≤ x.startoff := by
  induction l with
  | nil => simp [coalesceExtents]
  | cons a t ih =>
    have q := ih (fun x hx => h x (by simp [hx])); have p := h a (by simp)
    intro x hx; simp only [coalesceExtents] at hx; split at hx
    · simp at hx; rw [hx]; exact p
    · rename_i y z e; rw [e] at q; split at hx <;> simp at hx
      · rcases hx with r | r
        · rw [r]; exact p
        · exact q x (by simp [r])
      · rcases hx with r | r | r
        · rw [r]; exact p
        · exact q x (by simp [r])
        · exact q x (by simp [r])
theorem cs (l : List XfsExtent) (h : SS l) : SS (coalesceExtents l) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    have q := ih h.2.2; have p := cm _ _ h.2.1
    simp only [coalesceExtents]; split
    · exact ⟨h.1, by simp, trivial⟩
    · rename_i y z e; rw [e] at q p; split
      · rename_i c; simp [canMerge] at c; refine ⟨?_, fun x hx => ?_, q.2.2⟩
        · have := h.1; dsimp only; omega
        · have := q.2.1 x hx; dsimp only; omega
      · exact ⟨h.1, p, q⟩
theorem cb (l : List XfsExtent) : sumBlocks (coalesceExtents l) = sumBlocks l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [coalesceExtents]; split
                   · rename_i e; rw [e] at ih; simp only [sumBlocks] at *; omega
                   · rename_i y z e; rw [e] at ih; split <;> simp only [sumBlocks] at * <;> omega
theorem cn (l : List XfsExtent) : NoAdjacentMergeable (coalesceExtents l) := by
  induction l with
  | nil => trivial
  | cons a t ih => simp only [coalesceExtents]; split
                   · trivial
                   · rename_i y z e; rw [e] at ih; split
                     · rename_i c; cases z with
                       | nil => trivial
                       | cons w r => refine ⟨?_, ih.2⟩; have q := ih.1; simp only [canMerge, Bool.and_eq_true, beq_iff_eq] at c; simp only [canMerge] at q ⊢; rw [← q, c.1.1]
                                     rw [show a.startoff + (a.blockcount + y.blockcount) = y.startoff + y.blockcount by omega, show a.startblock + (a.blockcount + y.blockcount) = y.startblock + y.blockcount by omega]
                     · rename_i c; exact ⟨by simpa using c, ih⟩
theorem im (n x : XfsExtent) (l : List XfsExtent) (h : x ∈ insertExtSorted n l) : x = n ∨ x ∈ l := by
  induction l with
  | nil => simpa [insertExtSorted] using h
  | cons a t ih => simp only [insertExtSorted] at h; split at h <;> grind
theorem ib (n : XfsExtent) (l : List XfsExtent) : sumBlocks (insertExtSorted n l) = sumBlocks l + n.blockcount := by
  induction l with
  | nil => simp [insertExtSorted, sumBlocks]
  | cons a t ih => simp only [insertExtSorted]; split <;> simp only [sumBlocks] at * <;> omega
theorem is (n : XfsExtent) (l : List XfsExtent) (h : SS l) (hn : 0 < n.blockcount) (hd : rangeDisjointExt n.startoff n.blockcount l = true) : SS (insertExtSorted n l) := by
  induction l with
  | nil => exact ⟨hn, by simp, trivial⟩
  | cons a t ih =>
    simp [rangeDisjointExt] at hd; have h1 := h.1; have hd1 := hd.1
    simp only [insertExtSorted]; split
    · refine ⟨hn, fun x hx => ?_, h⟩; rcases List.mem_cons.1 hx with e | e
      · rw [e]; omega
      · have := h.2.1 x e; omega
    · refine ⟨h1, fun x hx => ?_, ih h.2.2 hd.2⟩; rcases im _ _ _ hx with e | e
      · rw [e]; omega
      · exact h.2.1 x e
theorem al (o b c : Nat) (st : XfsExtState) (l : List XfsExtent) (h : SortedNonOverlapping l) (hn : ¬ (c == 0 || !rangeDisjointExt o c l) = true) : SortedNonOverlapping (coalesceExtents (insertExtSorted { startoff := o, startblock := b, blockcount := c, state := st } l)) := by
  simp at hn; exact s2 _ (cs _ (is _ _ (s1 _ h) (by dsimp only; omega) hn.2))
theorem vm (o c b : Nat) (l : List XfsExtent) (h : ∀ x ∈ l, b ≤ x.startoff) : ∀ x ∈ (splitConvertList o c l).1, b ≤ x.startoff := by
  induction l with
  | nil => simp [splitConvertList]
  | cons a t ih =>
    have p := h a (by simp); have q := ih (fun x hx => h x (by simp [hx]))
    intro x hx; simp only [splitConvertList] at hx; split at hx
    · rename_i d; simp at d; simp only [List.mem_append] at hx; rcases hx with ((r | r) | r) | r
      · split at r <;> simp at r; rw [r]; exact p
      · simp at r; rw [r]; dsimp only; omega
      · split at r <;> simp at r; rw [r]; dsimp only; omega
      · exact h x (by simp [r])
    · rcases List.mem_cons.1 hx with r | r
      · rw [r]; exact p
      · exact q x r
theorem vs (o c : Nat) (l : List XfsExtent) (hc : 0 < c) (h : SS l) : SS (splitConvertList o c l).1 ∧ sumBlocks (splitConvertList o c l).1 = sumBlocks l := by
  induction l with
  | nil => exact ⟨trivial, rfl⟩
  | cons a t ih =>
    simp only [splitConvertList]; split
    · rename_i d; simp at d; obtain ⟨h1, h2, h3⟩ := h
      split <;> split <;> simp only [List.nil_append, List.cons_append, SS, sumBlocks, List.mem_cons, forall_eq_or_imp] <;> (refine ⟨?_, by omega⟩) <;> grind
    · have q := ih h.2.2; exact ⟨⟨h.1, vm _ _ _ _ h.2.1, q.1⟩, by simp only [sumBlocks, q.2]⟩
theorem pm (o c b : Nat) (l : List XfsExtent) (h : ∀ x ∈ l, b ≤ x.startoff) : ∀ x ∈ (punchHoleList o c l).1, b ≤ x.startoff := by
  induction l with
  | nil => simp [punchHoleList]
  | cons a t ih =>
    have p := h a (by simp); have q := ih (fun x hx => h x (by simp [hx]))
    intro x hx; simp only [punchHoleList] at hx; split at hx
    · rename_i d; simp at d; simp only [List.mem_append] at hx; rcases hx with (r | r) | r
      · split at r <;> simp at r; rw [r]; exact p
      · split at r <;> simp at r; rw [r]; dsimp only; omega
      · exact h x (by simp [r])
    · rcases List.mem_cons.1 hx with r | r
      · rw [r]; exact p
      · exact q x r
theorem ps (o c : Nat) (l : List XfsExtent) (hc : 0 < c) (h : SS l) : SS (punchHoleList o c l).1 ∧ ((punchHoleList o c l).2 = true → sumBlocks (punchHoleList o c l).1 + c = sumBlocks l) := by
  induction l with
  | nil => exact ⟨trivial, by simp [punchHoleList]⟩
  | cons a t ih =>
    simp only [punchHoleList]; split
    · rename_i d; simp at d; obtain ⟨h1, h2, h3⟩ := h
      split <;> split <;> simp only [List.nil_append, List.cons_append, SS, sumBlocks, List.mem_cons, forall_eq_or_imp] <;> (refine ⟨?_, by omega⟩) <;> grind
    · have q := ih h.2.2; refine ⟨⟨h.1, pm _ _ _ _ h.2.1, q.1⟩, fun e => ?_⟩; have := q.2 e; simp only [sumBlocks]; omega
theorem vv (o c : Nat) (l : List XfsExtent) (h : SortedNonOverlapping l) (hc : ¬ (c == 0) = true) : SortedNonOverlapping (coalesceExtents (splitConvertList o c l).1) ∧ sumBlocks (coalesceExtents (splitConvertList o c l).1) = sumBlocks l := by
  have q := vs o c l (by simp at hc; omega) (s1 _ h); exact ⟨s2 _ (cs _ q.1), by rw [cb, q.2]⟩
theorem pp (o c : Nat) (l : List XfsExtent) (h : SortedNonOverlapping l) (hc : ¬ (c == 0) = true) : SortedNonOverlapping (coalesceExtents (punchHoleList o c l).1) ∧ ((punchHoleList o c l).2 = true → sumBlocks (coalesceExtents (punchHoleList o c l).1) = sumBlocks l - c) := by
  have q := ps o c l (by simp at hc; omega) (s1 _ h); exact ⟨s2 _ (cs _ q.1), fun e => by have := q.2 e; rw [cb]; omega⟩
--nohint SS
--nohint s1
--nohint s2
--nohint cm
--nohint cs
--nohint im
--nohint is
--nohint vm
--nohint vs
--nohint pm
--nohint ps


theorem step_ok (s : XfsBmapState) (op : XfsBmapOp) (h : ValidBmap s) : ValidBmap (stepBmap s op) := by
  simp only [ValidBmap] at h
  cases op <;> (try simp only [stepBmap]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidBmap]); (repeat' apply And.intro) <;> first | omega | grind [ValidBmap, canMerge, coalesceExtents, rangeDisjointExt, insertExtSorted, splitConvertList, punchHoleList, sumBlocks, writtenBlocks, unwrittenBlocks, SortedNonOverlapping, NoAdjacentMergeable, sumBlocks_append, writtenBlocks_append, unwrittenBlocks_append, coalesceExtents_len_le, sumBlocks_coalesceExtents_eq, sumBlocks_coalesceExtents_le, insertExtSorted_ins_len, insertExtSorted_ins, sumBlocks_insertExtSorted, writtenBlocks_insertExtSorted, unwrittenBlocks_insertExtSorted, rangeDisjointExt_ga, NoAdjacentMergeable_st, insertExtSorted_mem, rangeDisjointExt_app_and, sumBlocks_app_add, writtenBlocks_app_add, unwrittenBlocks_app_add, cb, cn, ib, al, vv, pp] | grind (splits := 20) [ValidBmap, Option.isSome, canMerge, coalesceExtents, rangeDisjointExt, insertExtSorted, splitConvertList, punchHoleList, sumBlocks, writtenBlocks, unwrittenBlocks, SortedNonOverlapping, NoAdjacentMergeable, sumBlocks_append, writtenBlocks_append, unwrittenBlocks_append, coalesceExtents_len_le, sumBlocks_coalesceExtents_eq, sumBlocks_coalesceExtents_le, insertExtSorted_ins_len, insertExtSorted_ins, sumBlocks_insertExtSorted, writtenBlocks_insertExtSorted, unwrittenBlocks_insertExtSorted, rangeDisjointExt_ga, NoAdjacentMergeable_st, insertExtSorted_mem, rangeDisjointExt_app_and, sumBlocks_app_add, writtenBlocks_app_add, unwrittenBlocks_app_add, cb, cn, ib, al, vv, pp, cases XfsExtState] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidBmap, canMerge, coalesceExtents, rangeDisjointExt, insertExtSorted, splitConvertList, punchHoleList, sumBlocks, writtenBlocks, unwrittenBlocks, SortedNonOverlapping, NoAdjacentMergeable, sumBlocks_append, writtenBlocks_append, unwrittenBlocks_append, coalesceExtents_len_le, sumBlocks_coalesceExtents_eq, sumBlocks_coalesceExtents_le, insertExtSorted_ins_len, insertExtSorted_ins, sumBlocks_insertExtSorted, writtenBlocks_insertExtSorted, unwrittenBlocks_insertExtSorted, rangeDisjointExt_ga, NoAdjacentMergeable_st, insertExtSorted_mem, rangeDisjointExt_app_and, sumBlocks_app_add, writtenBlocks_app_add, unwrittenBlocks_app_add, cb, cn, ib, al, vv, pp, cases XfsExtState]) | ((skip) <;> grind [ValidBmap, Option.isSome, canMerge, coalesceExtents, rangeDisjointExt, insertExtSorted, splitConvertList, punchHoleList, sumBlocks, writtenBlocks, unwrittenBlocks, SortedNonOverlapping, NoAdjacentMergeable, sumBlocks_append, writtenBlocks_append, unwrittenBlocks_append, coalesceExtents_len_le, sumBlocks_coalesceExtents_eq, sumBlocks_coalesceExtents_le, insertExtSorted_ins_len, insertExtSorted_ins, sumBlocks_insertExtSorted, writtenBlocks_insertExtSorted, unwrittenBlocks_insertExtSorted, rangeDisjointExt_ga, NoAdjacentMergeable_st, insertExtSorted_mem, rangeDisjointExt_app_and, sumBlocks_app_add, writtenBlocks_app_add, unwrittenBlocks_app_add, cb, cn, ib, al, vv, pp, cases XfsExtState]) | (simp_all [Option.isSome]; grind [canMerge, coalesceExtents, rangeDisjointExt, insertExtSorted, splitConvertList, punchHoleList, sumBlocks, writtenBlocks, unwrittenBlocks, SortedNonOverlapping, NoAdjacentMergeable, sumBlocks_append, writtenBlocks_append, unwrittenBlocks_append, coalesceExtents_len_le, sumBlocks_coalesceExtents_eq, sumBlocks_coalesceExtents_le, insertExtSorted_ins_len, insertExtSorted_ins, sumBlocks_insertExtSorted, writtenBlocks_insertExtSorted, unwrittenBlocks_insertExtSorted, rangeDisjointExt_ga, NoAdjacentMergeable_st, insertExtSorted_mem, rangeDisjointExt_app_and, sumBlocks_app_add, writtenBlocks_app_add, unwrittenBlocks_app_add, cb, cn, ib, al, vv, pp]) | grind (splits := 25) (ematch := 10) [ValidBmap, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, canMerge, coalesceExtents, rangeDisjointExt, insertExtSorted, splitConvertList, punchHoleList, sumBlocks, writtenBlocks, unwrittenBlocks, SortedNonOverlapping, NoAdjacentMergeable, sumBlocks_append, writtenBlocks_append, unwrittenBlocks_append, coalesceExtents_len_le, sumBlocks_coalesceExtents_eq, sumBlocks_coalesceExtents_le, insertExtSorted_ins_len, insertExtSorted_ins, sumBlocks_insertExtSorted, writtenBlocks_insertExtSorted, unwrittenBlocks_insertExtSorted, rangeDisjointExt_ga, NoAdjacentMergeable_st, insertExtSorted_mem, rangeDisjointExt_app_and, sumBlocks_app_add, writtenBlocks_app_add, unwrittenBlocks_app_add, cb, cn, ib, al, vv, pp, cases XfsExtState]))
theorem run_ok (ops : List XfsBmapOp) : ∀ s, ValidBmap s → ValidBmap (runBmap s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidBmap (initBmap ) := by
  first | (simp [ValidBmap, initBmap, canMerge, coalesceExtents, rangeDisjointExt, insertExtSorted, splitConvertList, punchHoleList, sumBlocks, writtenBlocks, unwrittenBlocks, SortedNonOverlapping, NoAdjacentMergeable, sumBlocks_append, writtenBlocks_append, unwrittenBlocks_append, coalesceExtents_len_le, sumBlocks_coalesceExtents_eq, sumBlocks_coalesceExtents_le, insertExtSorted_ins_len, insertExtSorted_ins, sumBlocks_insertExtSorted, writtenBlocks_insertExtSorted, unwrittenBlocks_insertExtSorted, rangeDisjointExt_ga, NoAdjacentMergeable_st, insertExtSorted_mem, rangeDisjointExt_app_and, sumBlocks_app_add, writtenBlocks_app_add, unwrittenBlocks_app_add, cb, cn, ib, al, vv, pp]; done) | grind [ValidBmap, initBmap, canMerge, coalesceExtents, rangeDisjointExt, insertExtSorted, splitConvertList, punchHoleList, sumBlocks, writtenBlocks, unwrittenBlocks, SortedNonOverlapping, NoAdjacentMergeable, sumBlocks_append, writtenBlocks_append, unwrittenBlocks_append, coalesceExtents_len_le, sumBlocks_coalesceExtents_eq, sumBlocks_coalesceExtents_le, insertExtSorted_ins_len, insertExtSorted_ins, sumBlocks_insertExtSorted, writtenBlocks_insertExtSorted, unwrittenBlocks_insertExtSorted, rangeDisjointExt_ga, NoAdjacentMergeable_st, insertExtSorted_mem, rangeDisjointExt_app_and, sumBlocks_app_add, writtenBlocks_app_add, unwrittenBlocks_app_add, cb, cn, ib, al, vv, pp] | (simp [ValidBmap, initBmap, canMerge, coalesceExtents, rangeDisjointExt, insertExtSorted, splitConvertList, punchHoleList, sumBlocks, writtenBlocks, unwrittenBlocks, SortedNonOverlapping, NoAdjacentMergeable, sumBlocks_append, writtenBlocks_append, unwrittenBlocks_append, coalesceExtents_len_le, sumBlocks_coalesceExtents_eq, sumBlocks_coalesceExtents_le, insertExtSorted_ins_len, insertExtSorted_ins, sumBlocks_insertExtSorted, writtenBlocks_insertExtSorted, unwrittenBlocks_insertExtSorted, rangeDisjointExt_ga, NoAdjacentMergeable_st, insertExtSorted_mem, rangeDisjointExt_app_and, sumBlocks_app_add, writtenBlocks_app_add, unwrittenBlocks_app_add, cb, cn, ib, al, vv, pp]; omega)
theorem reach_ok  (ops : List XfsBmapOp) : ValidBmap (runBmap (initBmap ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runBmap (initBmap ) ops

theorem wc (l : List XfsExtent) : writtenBlocks (coalesceExtents l) = writtenBlocks l ∧ unwrittenBlocks (coalesceExtents l) = unwrittenBlocks l := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a t ih => simp only [coalesceExtents]; split
                   · rename_i e; rw [e] at ih; simp only [writtenBlocks, unwrittenBlocks] at *; omega
                   · rename_i y z e; rw [e] at ih; split
                     · rename_i c; simp [canMerge] at c; simp only [writtenBlocks, unwrittenBlocks] at *; rw [c.1.1]; cases hy : y.state <;> simp [hy] at * <;> omega
                     · simp only [writtenBlocks, unwrittenBlocks] at *; omega
theorem wu (l : List XfsExtent) : sumBlocks l = writtenBlocks l + unwrittenBlocks l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [sumBlocks, writtenBlocks, unwrittenBlocks]; cases a.state <;> simp <;> omega
theorem vw (o c : Nat) (l : List XfsExtent) (h : ∃ e ∈ l, e.state = XfsExtState.extUnwritten ∧ e.startoff ≤ o ∧ o + c ≤ e.startoff + e.blockcount) : (splitConvertList o c l).2 = true ∧ writtenBlocks (splitConvertList o c l).1 = writtenBlocks l + c ∧ unwrittenBlocks (splitConvertList o c l).1 + c = unwrittenBlocks l := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [splitConvertList]; split
    · rename_i d; simp at d; refine ⟨rfl, ?_⟩
      split <;> split <;> simp [writtenBlocks, unwrittenBlocks, d.1.1] <;> omega
    · rename_i d; simp at d; obtain ⟨e, h1, h2, h3, h4⟩ := h
      have q := ih ⟨e, (List.mem_cons.1 h1).resolve_left (fun r => by subst r; have := d h2 h3; omega), h2, h3, h4⟩
      refine ⟨q.1, ?_, ?_⟩ <;> simp only [writtenBlocks, unwrittenBlocks] <;> omega
theorem vz (s : XfsBmapState) (e : XfsExtent) (o c : Nat) (h : e ∈ s.extents) (h1 : e.state = XfsExtState.extUnwritten) (h2 : 0 < c) (h3 : e.startoff ≤ o) (h4 : o + c ≤ e.startoff + e.blockcount) : writtenBlocks (stepBmap s (.convertUnwritten o c)).extents = writtenBlocks s.extents + c ∧ unwrittenBlocks (stepBmap s (.convertUnwritten o c)).extents + c = unwrittenBlocks s.extents := by
  have q := vw o c s.extents ⟨e, h, h1, h3, h4⟩
  have z : ¬ (c == 0) = true := by simp; omega
  simp only [stepBmap, if_neg z, q.1]; simp only [Bool.not_true, Bool.false_eq_true, if_false]; rw [(wc _).1, (wc _).2]; exact q.2
--nohint wc
--nohint wu
--nohint vw
--nohint vz

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidBmap, initBmap, canMerge, coalesceExtents, rangeDisjointExt, insertExtSorted, splitConvertList, punchHoleList, sumBlocks, writtenBlocks, unwrittenBlocks, SortedNonOverlapping, NoAdjacentMergeable, sumBlocks_append, writtenBlocks_append, unwrittenBlocks_append, coalesceExtents_len_le, sumBlocks_coalesceExtents_eq, sumBlocks_coalesceExtents_le, insertExtSorted_ins_len, insertExtSorted_ins, sumBlocks_insertExtSorted, writtenBlocks_insertExtSorted, unwrittenBlocks_insertExtSorted, rangeDisjointExt_ga, NoAdjacentMergeable_st, insertExtSorted_mem, rangeDisjointExt_app_and, sumBlocks_app_add, writtenBlocks_app_add, unwrittenBlocks_app_add, cb, cn, ib, al, vv, pp]; done) | grind [ValidBmap, initBmap, canMerge, coalesceExtents, rangeDisjointExt, insertExtSorted, splitConvertList, punchHoleList, sumBlocks, writtenBlocks, unwrittenBlocks, SortedNonOverlapping, NoAdjacentMergeable, sumBlocks_append, writtenBlocks_append, unwrittenBlocks_append, coalesceExtents_len_le, sumBlocks_coalesceExtents_eq, sumBlocks_coalesceExtents_le, insertExtSorted_ins_len, insertExtSorted_ins, sumBlocks_insertExtSorted, writtenBlocks_insertExtSorted, unwrittenBlocks_insertExtSorted, rangeDisjointExt_ga, NoAdjacentMergeable_st, insertExtSorted_mem, rangeDisjointExt_app_and, sumBlocks_app_add, writtenBlocks_app_add, unwrittenBlocks_app_add, cb, cn, ib, al, vv, pp] | (simp [ValidBmap, initBmap, canMerge, coalesceExtents, rangeDisjointExt, insertExtSorted, splitConvertList, punchHoleList, sumBlocks, writtenBlocks, unwrittenBlocks, SortedNonOverlapping, NoAdjacentMergeable, sumBlocks_append, writtenBlocks_append, unwrittenBlocks_append, coalesceExtents_len_le, sumBlocks_coalesceExtents_eq, sumBlocks_coalesceExtents_le, insertExtSorted_ins_len, insertExtSorted_ins, sumBlocks_insertExtSorted, writtenBlocks_insertExtSorted, unwrittenBlocks_insertExtSorted, rangeDisjointExt_ga, NoAdjacentMergeable_st, insertExtSorted_mem, rangeDisjointExt_app_and, sumBlocks_app_add, writtenBlocks_app_add, unwrittenBlocks_app_add, cb, cn, ib, al, vv, pp]; omega))
  · grind [ValidBmap, stepBmap, canMerge, coalesceExtents, rangeDisjointExt, insertExtSorted, splitConvertList, punchHoleList, sumBlocks, writtenBlocks, unwrittenBlocks, SortedNonOverlapping, NoAdjacentMergeable, sumBlocks_append, writtenBlocks_append, unwrittenBlocks_append, coalesceExtents_len_le, sumBlocks_coalesceExtents_eq, sumBlocks_coalesceExtents_le, insertExtSorted_ins_len, insertExtSorted_ins, sumBlocks_insertExtSorted, writtenBlocks_insertExtSorted, unwrittenBlocks_insertExtSorted, rangeDisjointExt_ga, NoAdjacentMergeable_st, insertExtSorted_mem, rangeDisjointExt_app_and, sumBlocks_app_add, writtenBlocks_app_add, unwrittenBlocks_app_add, cb, cn, ib, al, vv, pp]
  · grind [ValidBmap, stepBmap, canMerge, coalesceExtents, rangeDisjointExt, insertExtSorted, splitConvertList, punchHoleList, sumBlocks, writtenBlocks, unwrittenBlocks, SortedNonOverlapping, NoAdjacentMergeable, sumBlocks_append, writtenBlocks_append, unwrittenBlocks_append, coalesceExtents_len_le, sumBlocks_coalesceExtents_eq, sumBlocks_coalesceExtents_le, insertExtSorted_ins_len, insertExtSorted_ins, sumBlocks_insertExtSorted, writtenBlocks_insertExtSorted, unwrittenBlocks_insertExtSorted, rangeDisjointExt_ga, NoAdjacentMergeable_st, insertExtSorted_mem, rangeDisjointExt_app_and, sumBlocks_app_add, writtenBlocks_app_add, unwrittenBlocks_app_add, cb, cn, ib, al, vv, pp]
  · rename_i s e o c hv h h1 h2 h3 h4
    exact (vz s e o c h h1 h2 h3 h4).1
  · rename_i s e o c hv h h1 h2 h3 h4
    exact (vz s e o c h h1 h2 h3 h4).2
  · grind [ValidBmap, stepBmap, canMerge, coalesceExtents, rangeDisjointExt, insertExtSorted, splitConvertList, punchHoleList, sumBlocks, writtenBlocks, unwrittenBlocks, SortedNonOverlapping, NoAdjacentMergeable, sumBlocks_append, writtenBlocks_append, unwrittenBlocks_append, coalesceExtents_len_le, sumBlocks_coalesceExtents_eq, sumBlocks_coalesceExtents_le, insertExtSorted_ins_len, insertExtSorted_ins, sumBlocks_insertExtSorted, writtenBlocks_insertExtSorted, unwrittenBlocks_insertExtSorted, rangeDisjointExt_ga, NoAdjacentMergeable_st, insertExtSorted_mem, rangeDisjointExt_app_and, sumBlocks_app_add, writtenBlocks_app_add, unwrittenBlocks_app_add, cb, cn, ib, al, vv, pp]
  · grind [ValidBmap, stepBmap, canMerge, coalesceExtents, rangeDisjointExt, insertExtSorted, splitConvertList, punchHoleList, sumBlocks, writtenBlocks, unwrittenBlocks, SortedNonOverlapping, NoAdjacentMergeable, sumBlocks_append, writtenBlocks_append, unwrittenBlocks_append, coalesceExtents_len_le, sumBlocks_coalesceExtents_eq, sumBlocks_coalesceExtents_le, insertExtSorted_ins_len, insertExtSorted_ins, sumBlocks_insertExtSorted, writtenBlocks_insertExtSorted, unwrittenBlocks_insertExtSorted, rangeDisjointExt_ga, NoAdjacentMergeable_st, insertExtSorted_mem, rangeDisjointExt_app_and, sumBlocks_app_add, writtenBlocks_app_add, unwrittenBlocks_app_add, cb, cn, ib, al, vv, pp]
  · (simp_all [canMerge, coalesceExtents, rangeDisjointExt, insertExtSorted, splitConvertList, punchHoleList, sumBlocks, writtenBlocks, unwrittenBlocks, initBmap, stepBmap, runBmap, SortedNonOverlapping, NoAdjacentMergeable, ValidBmap, bmapWitnessTrace, sumBlocks_append, writtenBlocks_append, unwrittenBlocks_append, coalesceExtents_len_le, sumBlocks_coalesceExtents_eq, sumBlocks_coalesceExtents_le, insertExtSorted_ins_len, insertExtSorted_ins, sumBlocks_insertExtSorted, writtenBlocks_insertExtSorted, unwrittenBlocks_insertExtSorted, rangeDisjointExt_ga, NoAdjacentMergeable_st, insertExtSorted_mem, rangeDisjointExt_app_and, sumBlocks_app_add, writtenBlocks_app_add, unwrittenBlocks_app_add, cb, cn, ib, al, vv, pp]; done)
  · exact wu _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
