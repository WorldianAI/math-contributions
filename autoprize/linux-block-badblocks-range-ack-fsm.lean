/-
  AutoPrize (autoprize.org), problem linux-block-badblocks-range-ack-fsm
  Accepted 2026-12-31, proof id 59817, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem AllRangesPos_mem (l : List BadRange) (e : BadRange) (h : AllRangesPos l) (hm : e ∈ l) : 0 < e.len := by
  induction l <;> first | grind [AllRangesPos] | grind (splits := 20) [AllRangesPos, Option.isSome]
theorem countUnacked_append (l m : List BadRange) : countUnacked (l ++ m) = countUnacked l + countUnacked m := by
  induction l <;> first | grind [countUnacked] | grind (splits := 20) [countUnacked, Option.isSome]
theorem AllRangesPos_append (l m : List BadRange) : AllRangesPos (l ++ m) ↔ AllRangesPos l ∧ AllRangesPos m := by
  induction l <;> first | grind [AllRangesPos] | grind (splits := 20) [AllRangesPos, Option.isSome]
theorem ackExactRange_len_le (st ln : Nat) (l : List BadRange) : (ackExactRange st ln l).length ≤ l.length := by
  induction l <;> first | grind [ackExactRange] | grind (splits := 20) [ackExactRange, Option.isSome]
theorem ackExactRange_len_eq (st ln : Nat) (l : List BadRange) : (ackExactRange st ln l).length = l.length := by
  induction l <;> first | grind [ackExactRange] | grind (splits := 20) [ackExactRange, Option.isSome]
theorem countUnacked_ackExactRange_le (st ln : Nat) (l : List BadRange) : countUnacked (ackExactRange st ln l) ≤ countUnacked l := by
  induction l <;> first | grind [ackExactRange, countUnacked] | grind (splits := 20) [ackExactRange, countUnacked, Option.isSome]
theorem AllRangesPos_ackExactRange_p (st ln : Nat) (l : List BadRange) (h : AllRangesPos l) : AllRangesPos (ackExactRange st ln l) := by
  induction l <;> first | grind [ackExactRange, AllRangesPos] | grind (splits := 20) [ackExactRange, AllRangesPos, Option.isSome]
theorem removeExactRange_len_le (st ln : Nat) (l : List BadRange) : (removeExactRange st ln l).length ≤ l.length := by
  induction l <;> first | grind [removeExactRange] | grind (splits := 20) [removeExactRange, Option.isSome]
theorem removeExactRange_sub (st ln : Nat) (l : List BadRange) (x : BadRange) (h : x ∈ removeExactRange st ln l) : x ∈ l := by
  induction l <;> first | grind [removeExactRange] | grind (splits := 20) [removeExactRange, Option.isSome]
theorem countUnacked_removeExactRange_le (st ln : Nat) (l : List BadRange) : countUnacked (removeExactRange st ln l) ≤ countUnacked l := by
  induction l <;> first | grind [removeExactRange, countUnacked] | grind (splits := 20) [removeExactRange, countUnacked, Option.isSome]
theorem AllRangesPos_removeExactRange_p (st ln : Nat) (l : List BadRange) (h : AllRangesPos l) : AllRangesPos (removeExactRange st ln l) := by
  induction l <;> first | grind [removeExactRange, AllRangesPos, removeExactRange_sub] | grind (splits := 20) [removeExactRange, AllRangesPos, removeExactRange_sub, Option.isSome]
theorem PairwiseDisjointRanges_removeExactRange_p (st ln : Nat) (l : List BadRange) (h : PairwiseDisjointRanges l) : PairwiseDisjointRanges (removeExactRange st ln l) := by
  induction l <;> first | grind [removeExactRange, PairwiseDisjointRanges, removeExactRange_sub] | grind (splits := 20) [removeExactRange, PairwiseDisjointRanges, removeExactRange_sub, Option.isSome]
theorem AllRangesPos_cat (l m : List BadRange) : AllRangesPos (l ++ m) ↔ AllRangesPos l ∧ AllRangesPos m := by
  induction l <;> first | grind [AllRangesPos] | grind (splits := 20) [AllRangesPos, Option.isSome]
theorem overlapsAny_gx (r : BadRange) (l : List BadRange) : overlapsAny r l = true ↔ ∃ x ∈ l, (rangesOverlap r x) := by
  induction l <;> first | grind [overlapsAny] | grind (splits := 20) [overlapsAny, Option.isSome]
theorem findExactRange_gs (st ln : Nat) (l : List BadRange) (x : BadRange) (h : findExactRange st ln l = some x) : x ∈ l ∧ (x.start == st && x.len == ln) := by
  induction l <;> first | grind [findExactRange] | grind (splits := 20) [findExactRange, Option.isSome]
theorem findExactRange_gn (st ln : Nat) (l : List BadRange) (h : findExactRange st ln l = none) : ∀ x ∈ l, ¬(x.start == st && x.len == ln) := by
  induction l <;> first | grind [findExactRange] | grind (splits := 20) [findExactRange, Option.isSome]
theorem removeExactRange_gm (st ln : Nat) (l : List BadRange) (x : BadRange) (h : x ∈ removeExactRange st ln l) : x ∈ l := by
  induction l <;> first | grind [removeExactRange] | grind (splits := 20) [removeExactRange, Option.isSome]
theorem removeExactRange_gi (st ln : Nat) (l : List BadRange) (x : BadRange) : x ∈ removeExactRange st ln l ↔ x ∈ l ∧ ¬(x.start == st && x.len == ln) := by
  induction l <;> first | grind [removeExactRange] | grind (splits := 20) [removeExactRange, Option.isSome]
theorem sectorInRanges_gx (sec : Nat) (l : List BadRange) : sectorInRanges sec l = true ↔ ∃ x ∈ l, ((decide (x.start ≤ sec) && decide (sec < x.start + x.len))) := by
  induction l <;> first | grind [sectorInRanges] | grind (splits := 20) [sectorInRanges, Option.isSome]
theorem AllRangesPos_gp  (l : List BadRange) (x : BadRange) (h : AllRangesPos l) (hm : x ∈ l) : (0 < x.len) := by
  induction l <;> first | grind [AllRangesPos] | grind (splits := 20) [AllRangesPos, Option.isSome]
theorem overlapsAny_app_or (r : BadRange) (l m : List BadRange) : overlapsAny r (l ++ m) = (overlapsAny r l || overlapsAny r m) := by
  induction l <;> first | grind [overlapsAny] | grind (splits := 20) [overlapsAny, Option.isSome]
theorem countUnacked_app_add  (l m : List BadRange) : countUnacked  (l ++ m) = countUnacked  l + countUnacked  m := by
  induction l <;> first | grind [countUnacked] | grind (splits := 20) [countUnacked, Option.isSome]
theorem sectorInRanges_app_or (sec : Nat) (l m : List BadRange) : sectorInRanges sec (l ++ m) = (sectorInRanges sec l || sectorInRanges sec m) := by
  induction l <;> first | grind [sectorInRanges] | grind (splits := 20) [sectorInRanges, Option.isSome]
theorem ackExactRange_len_s_hh (st ln : Nat) (l : List BadRange) : ((ackExactRange st ln l).map (·.len)).Sublist (l.map (·.len)) := by
  induction l with
  | nil => simp [ackExactRange]
  | cons a0 t ih =>
    simp only [ackExactRange, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem removeExactRange_len_s_hh (st ln : Nat) (l : List BadRange) : ((removeExactRange st ln l).map (·.len)).Sublist (l.map (·.len)) := by
  induction l with
  | nil => simp [removeExactRange]
  | cons a0 t ih =>
    simp only [removeExactRange, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
--w93
theorem oa (z : BadRange) (l : List BadRange) (h : overlapsAny z l = false) : ∀ x ∈ l, rangesOverlap z x = false := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [overlapsAny, Bool.or_eq_false_iff] at h; intro x hx; rcases List.mem_cons.1 hx with q | q
                   · rw [q]; exact h.1
                   · exact ih h.2 x q
theorem am (a n : Nat) (l : List BadRange) (x : BadRange) (h : x ∈ ackExactRange a n l) : ∃ y ∈ l, x.start = y.start ∧ x.len = y.len := by
  induction l with
  | nil => simp [ackExactRange] at h
  | cons b t ih => simp only [ackExactRange] at h; split at h <;> rcases List.mem_cons.1 h with q | q
                   · exact ⟨b, by simp, by rw [q], by rw [q]⟩
                   · exact ⟨x, by simp [q], rfl, rfl⟩
                   · exact ⟨b, by simp, by rw [q], by rw [q]⟩
                   · obtain ⟨y, h1, h2⟩ := ih q; exact ⟨y, by simp [h1], h2⟩
theorem ap (a n : Nat) (l : List BadRange) (h : PairwiseDisjointRanges l) : PairwiseDisjointRanges (ackExactRange a n l) := by
  induction l with
  | nil => exact h
  | cons b t ih => simp only [ackExactRange]; split
                   · exact h
                   · refine ⟨fun y hy => ?_, ih h.2⟩; obtain ⟨z, h1, h2, h3⟩ := am _ _ _ _ hy
                     have q := h.1 z h1; simp only [rangesOverlap] at q ⊢; rw [h2, h3]; exact q
theorem ac (a n : Nat) (l : List BadRange) (r : BadRange) (h : findExactRange a n l = some r) (hr : r.ack = false) : countUnacked (ackExactRange a n l) + 1 = countUnacked l := by
  induction l with
  | nil => simp [findExactRange] at h
  | cons b t ih => simp only [findExactRange] at h; simp only [ackExactRange]; split at h
                   · rename_i c; cases h; simp only [c, if_true, countUnacked, hr]; simp; omega
                   · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, countUnacked]; omega
theorem al (a n : Nat) (l : List BadRange) : (ackExactRange a n l).length = l.length := by
  induction l with
  | nil => rfl
  | cons b t ih => simp only [ackExactRange]; split <;> simp [ih]
theorem rz (a n : Nat) (l : List BadRange) (h : ∀ x ∈ l, ¬ (x.start = a ∧ x.len = n)) : removeExactRange a n l = l := by
  induction l with
  | nil => rfl
  | cons b t ih => simp only [removeExactRange]; rw [if_neg (by simpa using h b (by simp)), ih (fun x hx => h x (by simp [hx]))]
theorem ln (a n : Nat) (l : List BadRange) (r : BadRange) (h : PairwiseDisjointRanges l) (hp : AllRangesPos l) (hk : findExactRange a n l = some r) : l.length = (removeExactRange a n l).length + 1 ∧ countUnacked (removeExactRange a n l) + (if !r.ack then 1 else 0) = countUnacked l := by
  induction l with
  | nil => simp [findExactRange] at hk
  | cons b t ih =>
    simp only [findExactRange] at hk; simp only [removeExactRange]; split at hk
    · rename_i c; cases hk; simp only [c, if_true]; simp at c; rw [rz _ _ _ (fun x hx => ?_)]
      · refine ⟨rfl, ?_⟩; simp only [countUnacked]; omega
      · have q := h.1 x hx; have p := hp.1; intro e; simp [rangesOverlap] at q; omega
    · rename_i c; have := ih h.2 hp.2 hk; simp only [c, Bool.false_eq_true, if_false, List.length_cons, countUnacked]; omega
--nohint am
--nohint rz

theorem step_ok (s : BadblocksState) (op : BadblocksOp) (h : ValidBadblocks s) : ValidBadblocks (stepBadblocks s op) := by
  simp only [ValidBadblocks] at h
  cases op <;> (try simp only [stepBadblocks]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidBadblocks]); (repeat' apply And.intro) <;> first | omega | grind [ValidBadblocks, rangesOverlap, overlapsAny, findExactRange, ackExactRange, removeExactRange, countUnacked, sectorInRanges, AllRangesPos, PairwiseDisjointRanges, AllRangesPos_mem, countUnacked_append, AllRangesPos_append, ackExactRange_len_le, ackExactRange_len_eq, countUnacked_ackExactRange_le, AllRangesPos_ackExactRange_p, removeExactRange_len_le, removeExactRange_sub, countUnacked_removeExactRange_le, AllRangesPos_removeExactRange_p, PairwiseDisjointRanges_removeExactRange_p, AllRangesPos_cat, overlapsAny_gx, findExactRange_gs, findExactRange_gn, removeExactRange_gm, removeExactRange_gi, sectorInRanges_gx, AllRangesPos_gp, overlapsAny_app_or, countUnacked_app_add, sectorInRanges_app_or, oa, ap, ac, al, ln] | grind (splits := 20) [ValidBadblocks, Option.isSome, rangesOverlap, overlapsAny, findExactRange, ackExactRange, removeExactRange, countUnacked, sectorInRanges, AllRangesPos, PairwiseDisjointRanges, AllRangesPos_mem, countUnacked_append, AllRangesPos_append, ackExactRange_len_le, ackExactRange_len_eq, countUnacked_ackExactRange_le, AllRangesPos_ackExactRange_p, removeExactRange_len_le, removeExactRange_sub, countUnacked_removeExactRange_le, AllRangesPos_removeExactRange_p, PairwiseDisjointRanges_removeExactRange_p, AllRangesPos_cat, overlapsAny_gx, findExactRange_gs, findExactRange_gn, removeExactRange_gm, removeExactRange_gi, sectorInRanges_gx, AllRangesPos_gp, overlapsAny_app_or, countUnacked_app_add, sectorInRanges_app_or, oa, ap, ac, al, ln] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidBadblocks, rangesOverlap, overlapsAny, findExactRange, ackExactRange, removeExactRange, countUnacked, sectorInRanges, AllRangesPos, PairwiseDisjointRanges, AllRangesPos_mem, countUnacked_append, AllRangesPos_append, ackExactRange_len_le, ackExactRange_len_eq, countUnacked_ackExactRange_le, AllRangesPos_ackExactRange_p, removeExactRange_len_le, removeExactRange_sub, countUnacked_removeExactRange_le, AllRangesPos_removeExactRange_p, PairwiseDisjointRanges_removeExactRange_p, AllRangesPos_cat, overlapsAny_gx, findExactRange_gs, findExactRange_gn, removeExactRange_gm, removeExactRange_gi, sectorInRanges_gx, AllRangesPos_gp, overlapsAny_app_or, countUnacked_app_add, sectorInRanges_app_or, oa, ap, ac, al, ln]) | ((skip) <;> grind [ValidBadblocks, Option.isSome, rangesOverlap, overlapsAny, findExactRange, ackExactRange, removeExactRange, countUnacked, sectorInRanges, AllRangesPos, PairwiseDisjointRanges, AllRangesPos_mem, countUnacked_append, AllRangesPos_append, ackExactRange_len_le, ackExactRange_len_eq, countUnacked_ackExactRange_le, AllRangesPos_ackExactRange_p, removeExactRange_len_le, removeExactRange_sub, countUnacked_removeExactRange_le, AllRangesPos_removeExactRange_p, PairwiseDisjointRanges_removeExactRange_p, AllRangesPos_cat, overlapsAny_gx, findExactRange_gs, findExactRange_gn, removeExactRange_gm, removeExactRange_gi, sectorInRanges_gx, AllRangesPos_gp, overlapsAny_app_or, countUnacked_app_add, sectorInRanges_app_or, oa, ap, ac, al, ln]) | (simp_all [Option.isSome]; grind [rangesOverlap, overlapsAny, findExactRange, ackExactRange, removeExactRange, countUnacked, sectorInRanges, AllRangesPos, PairwiseDisjointRanges, AllRangesPos_mem, countUnacked_append, AllRangesPos_append, ackExactRange_len_le, ackExactRange_len_eq, countUnacked_ackExactRange_le, AllRangesPos_ackExactRange_p, removeExactRange_len_le, removeExactRange_sub, countUnacked_removeExactRange_le, AllRangesPos_removeExactRange_p, PairwiseDisjointRanges_removeExactRange_p, AllRangesPos_cat, overlapsAny_gx, findExactRange_gs, findExactRange_gn, removeExactRange_gm, removeExactRange_gi, sectorInRanges_gx, AllRangesPos_gp, overlapsAny_app_or, countUnacked_app_add, sectorInRanges_app_or, oa, ap, ac, al, ln]) | grind (splits := 25) (ematch := 10) [ValidBadblocks, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, rangesOverlap, overlapsAny, findExactRange, ackExactRange, removeExactRange, countUnacked, sectorInRanges, AllRangesPos, PairwiseDisjointRanges, AllRangesPos_mem, countUnacked_append, AllRangesPos_append, ackExactRange_len_le, ackExactRange_len_eq, countUnacked_ackExactRange_le, AllRangesPos_ackExactRange_p, removeExactRange_len_le, removeExactRange_sub, countUnacked_removeExactRange_le, AllRangesPos_removeExactRange_p, PairwiseDisjointRanges_removeExactRange_p, AllRangesPos_cat, overlapsAny_gx, findExactRange_gs, findExactRange_gn, removeExactRange_gm, removeExactRange_gi, sectorInRanges_gx, AllRangesPos_gp, overlapsAny_app_or, countUnacked_app_add, sectorInRanges_app_or, oa, ap, ac, al, ln]))
theorem run_ok (ops : List BadblocksOp) : ∀ s, ValidBadblocks s → ValidBadblocks (runBadblocks s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (mr : Nat) : ValidBadblocks (initBadblocks mr) := by
  first | (simp [ValidBadblocks, initBadblocks, rangesOverlap, overlapsAny, findExactRange, ackExactRange, removeExactRange, countUnacked, sectorInRanges, AllRangesPos, PairwiseDisjointRanges, AllRangesPos_mem, countUnacked_append, AllRangesPos_append, ackExactRange_len_le, ackExactRange_len_eq, countUnacked_ackExactRange_le, AllRangesPos_ackExactRange_p, removeExactRange_len_le, removeExactRange_sub, countUnacked_removeExactRange_le, AllRangesPos_removeExactRange_p, PairwiseDisjointRanges_removeExactRange_p, AllRangesPos_cat, overlapsAny_gx, findExactRange_gs, findExactRange_gn, removeExactRange_gm, removeExactRange_gi, sectorInRanges_gx, AllRangesPos_gp, overlapsAny_app_or, countUnacked_app_add, sectorInRanges_app_or, oa, ap, ac, al, ln]; done) | grind [ValidBadblocks, initBadblocks, rangesOverlap, overlapsAny, findExactRange, ackExactRange, removeExactRange, countUnacked, sectorInRanges, AllRangesPos, PairwiseDisjointRanges, AllRangesPos_mem, countUnacked_append, AllRangesPos_append, ackExactRange_len_le, ackExactRange_len_eq, countUnacked_ackExactRange_le, AllRangesPos_ackExactRange_p, removeExactRange_len_le, removeExactRange_sub, countUnacked_removeExactRange_le, AllRangesPos_removeExactRange_p, PairwiseDisjointRanges_removeExactRange_p, AllRangesPos_cat, overlapsAny_gx, findExactRange_gs, findExactRange_gn, removeExactRange_gm, removeExactRange_gi, sectorInRanges_gx, AllRangesPos_gp, overlapsAny_app_or, countUnacked_app_add, sectorInRanges_app_or, oa, ap, ac, al, ln] | (simp [ValidBadblocks, initBadblocks, rangesOverlap, overlapsAny, findExactRange, ackExactRange, removeExactRange, countUnacked, sectorInRanges, AllRangesPos, PairwiseDisjointRanges, AllRangesPos_mem, countUnacked_append, AllRangesPos_append, ackExactRange_len_le, ackExactRange_len_eq, countUnacked_ackExactRange_le, AllRangesPos_ackExactRange_p, removeExactRange_len_le, removeExactRange_sub, countUnacked_removeExactRange_le, AllRangesPos_removeExactRange_p, PairwiseDisjointRanges_removeExactRange_p, AllRangesPos_cat, overlapsAny_gx, findExactRange_gs, findExactRange_gn, removeExactRange_gm, removeExactRange_gi, sectorInRanges_gx, AllRangesPos_gp, overlapsAny_app_or, countUnacked_app_add, sectorInRanges_app_or, oa, ap, ac, al, ln]; omega)
theorem reach_ok (mr : Nat) (ops : List BadblocksOp) : ValidBadblocks (runBadblocks (initBadblocks mr) ops) := run_ok ops _ (init_ok mr)
grind_pattern reach_ok => runBadblocks (initBadblocks mr) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidBadblocks, initBadblocks, rangesOverlap, overlapsAny, findExactRange, ackExactRange, removeExactRange, countUnacked, sectorInRanges, AllRangesPos, PairwiseDisjointRanges, AllRangesPos_mem, countUnacked_append, AllRangesPos_append, ackExactRange_len_le, ackExactRange_len_eq, countUnacked_ackExactRange_le, AllRangesPos_ackExactRange_p, removeExactRange_len_le, removeExactRange_sub, countUnacked_removeExactRange_le, AllRangesPos_removeExactRange_p, PairwiseDisjointRanges_removeExactRange_p, AllRangesPos_cat, overlapsAny_gx, findExactRange_gs, findExactRange_gn, removeExactRange_gm, removeExactRange_gi, sectorInRanges_gx, AllRangesPos_gp, overlapsAny_app_or, countUnacked_app_add, sectorInRanges_app_or, oa, ap, ac, al, ln]; done) | grind [ValidBadblocks, initBadblocks, rangesOverlap, overlapsAny, findExactRange, ackExactRange, removeExactRange, countUnacked, sectorInRanges, AllRangesPos, PairwiseDisjointRanges, AllRangesPos_mem, countUnacked_append, AllRangesPos_append, ackExactRange_len_le, ackExactRange_len_eq, countUnacked_ackExactRange_le, AllRangesPos_ackExactRange_p, removeExactRange_len_le, removeExactRange_sub, countUnacked_removeExactRange_le, AllRangesPos_removeExactRange_p, PairwiseDisjointRanges_removeExactRange_p, AllRangesPos_cat, overlapsAny_gx, findExactRange_gs, findExactRange_gn, removeExactRange_gm, removeExactRange_gi, sectorInRanges_gx, AllRangesPos_gp, overlapsAny_app_or, countUnacked_app_add, sectorInRanges_app_or, oa, ap, ac, al, ln] | (simp [ValidBadblocks, initBadblocks, rangesOverlap, overlapsAny, findExactRange, ackExactRange, removeExactRange, countUnacked, sectorInRanges, AllRangesPos, PairwiseDisjointRanges, AllRangesPos_mem, countUnacked_append, AllRangesPos_append, ackExactRange_len_le, ackExactRange_len_eq, countUnacked_ackExactRange_le, AllRangesPos_ackExactRange_p, removeExactRange_len_le, removeExactRange_sub, countUnacked_removeExactRange_le, AllRangesPos_removeExactRange_p, PairwiseDisjointRanges_removeExactRange_p, AllRangesPos_cat, overlapsAny_gx, findExactRange_gs, findExactRange_gn, removeExactRange_gm, removeExactRange_gi, sectorInRanges_gx, AllRangesPos_gp, overlapsAny_app_or, countUnacked_app_add, sectorInRanges_app_or, oa, ap, ac, al, ln]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBadblocks]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [rangesOverlap, overlapsAny, findExactRange, ackExactRange, removeExactRange, countUnacked, sectorInRanges, AllRangesPos, PairwiseDisjointRanges, AllRangesPos_mem, countUnacked_append, AllRangesPos_append, ackExactRange_len_le, ackExactRange_len_eq, countUnacked_ackExactRange_le, AllRangesPos_ackExactRange_p, removeExactRange_len_le, removeExactRange_sub, countUnacked_removeExactRange_le, AllRangesPos_removeExactRange_p, PairwiseDisjointRanges_removeExactRange_p, AllRangesPos_cat, overlapsAny_gx, findExactRange_gs, findExactRange_gn, removeExactRange_gm, removeExactRange_gi, sectorInRanges_gx, AllRangesPos_gp, overlapsAny_app_or, countUnacked_app_add, sectorInRanges_app_or, oa, ap, ac, al, ln])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBadblocks]) <;> (repeat' split) <;> first | rfl | grind [rangesOverlap, overlapsAny, findExactRange, ackExactRange, removeExactRange, countUnacked, sectorInRanges, AllRangesPos, PairwiseDisjointRanges, AllRangesPos_mem, countUnacked_append, AllRangesPos_append, ackExactRange_len_le, ackExactRange_len_eq, countUnacked_ackExactRange_le, AllRangesPos_ackExactRange_p, removeExactRange_len_le, removeExactRange_sub, countUnacked_removeExactRange_le, AllRangesPos_removeExactRange_p, PairwiseDisjointRanges_removeExactRange_p, AllRangesPos_cat, overlapsAny_gx, findExactRange_gs, findExactRange_gn, removeExactRange_gm, removeExactRange_gi, sectorInRanges_gx, AllRangesPos_gp, overlapsAny_app_or, countUnacked_app_add, sectorInRanges_app_or, oa, ap, ac, al, ln]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBadblocks]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [rangesOverlap, overlapsAny, findExactRange, ackExactRange, removeExactRange, countUnacked, sectorInRanges, AllRangesPos, PairwiseDisjointRanges, AllRangesPos_mem, countUnacked_append, AllRangesPos_append, ackExactRange_len_le, ackExactRange_len_eq, countUnacked_ackExactRange_le, AllRangesPos_ackExactRange_p, removeExactRange_len_le, removeExactRange_sub, countUnacked_removeExactRange_le, AllRangesPos_removeExactRange_p, PairwiseDisjointRanges_removeExactRange_p, AllRangesPos_cat, overlapsAny_gx, findExactRange_gs, findExactRange_gn, removeExactRange_gm, removeExactRange_gi, sectorInRanges_gx, AllRangesPos_gp, overlapsAny_app_or, countUnacked_app_add, sectorInRanges_app_or, oa, ap, ac, al, ln])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBadblocks]) <;> (repeat' split) <;> first | rfl | grind [rangesOverlap, overlapsAny, findExactRange, ackExactRange, removeExactRange, countUnacked, sectorInRanges, AllRangesPos, PairwiseDisjointRanges, AllRangesPos_mem, countUnacked_append, AllRangesPos_append, ackExactRange_len_le, ackExactRange_len_eq, countUnacked_ackExactRange_le, AllRangesPos_ackExactRange_p, removeExactRange_len_le, removeExactRange_sub, countUnacked_removeExactRange_le, AllRangesPos_removeExactRange_p, PairwiseDisjointRanges_removeExactRange_p, AllRangesPos_cat, overlapsAny_gx, findExactRange_gs, findExactRange_gn, removeExactRange_gm, removeExactRange_gi, sectorInRanges_gx, AllRangesPos_gp, overlapsAny_app_or, countUnacked_app_add, sectorInRanges_app_or, oa, ap, ac, al, ln]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBadblocks]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [rangesOverlap, overlapsAny, findExactRange, ackExactRange, removeExactRange, countUnacked, sectorInRanges, AllRangesPos, PairwiseDisjointRanges, AllRangesPos_mem, countUnacked_append, AllRangesPos_append, ackExactRange_len_le, ackExactRange_len_eq, countUnacked_ackExactRange_le, AllRangesPos_ackExactRange_p, removeExactRange_len_le, removeExactRange_sub, countUnacked_removeExactRange_le, AllRangesPos_removeExactRange_p, PairwiseDisjointRanges_removeExactRange_p, AllRangesPos_cat, overlapsAny_gx, findExactRange_gs, findExactRange_gn, removeExactRange_gm, removeExactRange_gi, sectorInRanges_gx, AllRangesPos_gp, overlapsAny_app_or, countUnacked_app_add, sectorInRanges_app_or, oa, ap, ac, al, ln])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBadblocks]) <;> (repeat' split) <;> first | rfl | grind [rangesOverlap, overlapsAny, findExactRange, ackExactRange, removeExactRange, countUnacked, sectorInRanges, AllRangesPos, PairwiseDisjointRanges, AllRangesPos_mem, countUnacked_append, AllRangesPos_append, ackExactRange_len_le, ackExactRange_len_eq, countUnacked_ackExactRange_le, AllRangesPos_ackExactRange_p, removeExactRange_len_le, removeExactRange_sub, countUnacked_removeExactRange_le, AllRangesPos_removeExactRange_p, PairwiseDisjointRanges_removeExactRange_p, AllRangesPos_cat, overlapsAny_gx, findExactRange_gs, findExactRange_gn, removeExactRange_gm, removeExactRange_gi, sectorInRanges_gx, AllRangesPos_gp, overlapsAny_app_or, countUnacked_app_add, sectorInRanges_app_or, oa, ap, ac, al, ln]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBadblocks]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [rangesOverlap, overlapsAny, findExactRange, ackExactRange, removeExactRange, countUnacked, sectorInRanges, AllRangesPos, PairwiseDisjointRanges, AllRangesPos_mem, countUnacked_append, AllRangesPos_append, ackExactRange_len_le, ackExactRange_len_eq, countUnacked_ackExactRange_le, AllRangesPos_ackExactRange_p, removeExactRange_len_le, removeExactRange_sub, countUnacked_removeExactRange_le, AllRangesPos_removeExactRange_p, PairwiseDisjointRanges_removeExactRange_p, AllRangesPos_cat, overlapsAny_gx, findExactRange_gs, findExactRange_gn, removeExactRange_gm, removeExactRange_gi, sectorInRanges_gx, AllRangesPos_gp, overlapsAny_app_or, countUnacked_app_add, sectorInRanges_app_or, oa, ap, ac, al, ln])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBadblocks]) <;> (repeat' split) <;> first | rfl | grind [rangesOverlap, overlapsAny, findExactRange, ackExactRange, removeExactRange, countUnacked, sectorInRanges, AllRangesPos, PairwiseDisjointRanges, AllRangesPos_mem, countUnacked_append, AllRangesPos_append, ackExactRange_len_le, ackExactRange_len_eq, countUnacked_ackExactRange_le, AllRangesPos_ackExactRange_p, removeExactRange_len_le, removeExactRange_sub, countUnacked_removeExactRange_le, AllRangesPos_removeExactRange_p, PairwiseDisjointRanges_removeExactRange_p, AllRangesPos_cat, overlapsAny_gx, findExactRange_gs, findExactRange_gn, removeExactRange_gm, removeExactRange_gi, sectorInRanges_gx, AllRangesPos_gp, overlapsAny_app_or, countUnacked_app_add, sectorInRanges_app_or, oa, ap, ac, al, ln]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBadblocks]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [rangesOverlap, overlapsAny, findExactRange, ackExactRange, removeExactRange, countUnacked, sectorInRanges, AllRangesPos, PairwiseDisjointRanges, AllRangesPos_mem, countUnacked_append, AllRangesPos_append, ackExactRange_len_le, ackExactRange_len_eq, countUnacked_ackExactRange_le, AllRangesPos_ackExactRange_p, removeExactRange_len_le, removeExactRange_sub, countUnacked_removeExactRange_le, AllRangesPos_removeExactRange_p, PairwiseDisjointRanges_removeExactRange_p, AllRangesPos_cat, overlapsAny_gx, findExactRange_gs, findExactRange_gn, removeExactRange_gm, removeExactRange_gi, sectorInRanges_gx, AllRangesPos_gp, overlapsAny_app_or, countUnacked_app_add, sectorInRanges_app_or, oa, ap, ac, al, ln])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBadblocks]) <;> (repeat' split) <;> first | rfl | grind [rangesOverlap, overlapsAny, findExactRange, ackExactRange, removeExactRange, countUnacked, sectorInRanges, AllRangesPos, PairwiseDisjointRanges, AllRangesPos_mem, countUnacked_append, AllRangesPos_append, ackExactRange_len_le, ackExactRange_len_eq, countUnacked_ackExactRange_le, AllRangesPos_ackExactRange_p, removeExactRange_len_le, removeExactRange_sub, countUnacked_removeExactRange_le, AllRangesPos_removeExactRange_p, PairwiseDisjointRanges_removeExactRange_p, AllRangesPos_cat, overlapsAny_gx, findExactRange_gs, findExactRange_gn, removeExactRange_gm, removeExactRange_gi, sectorInRanges_gx, AllRangesPos_gp, overlapsAny_app_or, countUnacked_app_add, sectorInRanges_app_or, oa, ap, ac, al, ln]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBadblocks]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [rangesOverlap, overlapsAny, findExactRange, ackExactRange, removeExactRange, countUnacked, sectorInRanges, AllRangesPos, PairwiseDisjointRanges, AllRangesPos_mem, countUnacked_append, AllRangesPos_append, ackExactRange_len_le, ackExactRange_len_eq, countUnacked_ackExactRange_le, AllRangesPos_ackExactRange_p, removeExactRange_len_le, removeExactRange_sub, countUnacked_removeExactRange_le, AllRangesPos_removeExactRange_p, PairwiseDisjointRanges_removeExactRange_p, AllRangesPos_cat, overlapsAny_gx, findExactRange_gs, findExactRange_gn, removeExactRange_gm, removeExactRange_gi, sectorInRanges_gx, AllRangesPos_gp, overlapsAny_app_or, countUnacked_app_add, sectorInRanges_app_or, oa, ap, ac, al, ln])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBadblocks]) <;> (repeat' split) <;> first | rfl | grind [rangesOverlap, overlapsAny, findExactRange, ackExactRange, removeExactRange, countUnacked, sectorInRanges, AllRangesPos, PairwiseDisjointRanges, AllRangesPos_mem, countUnacked_append, AllRangesPos_append, ackExactRange_len_le, ackExactRange_len_eq, countUnacked_ackExactRange_le, AllRangesPos_ackExactRange_p, removeExactRange_len_le, removeExactRange_sub, countUnacked_removeExactRange_le, AllRangesPos_removeExactRange_p, PairwiseDisjointRanges_removeExactRange_p, AllRangesPos_cat, overlapsAny_gx, findExactRange_gs, findExactRange_gn, removeExactRange_gm, removeExactRange_gi, sectorInRanges_gx, AllRangesPos_gp, overlapsAny_app_or, countUnacked_app_add, sectorInRanges_app_or, oa, ap, ac, al, ln]))
  · rfl
  · rfl
  · grind [ValidBadblocks, stepBadblocks, rangesOverlap, overlapsAny, findExactRange, ackExactRange, removeExactRange, countUnacked, sectorInRanges, AllRangesPos, PairwiseDisjointRanges, AllRangesPos_mem, countUnacked_append, AllRangesPos_append, ackExactRange_len_le, ackExactRange_len_eq, countUnacked_ackExactRange_le, AllRangesPos_ackExactRange_p, removeExactRange_len_le, removeExactRange_sub, countUnacked_removeExactRange_le, AllRangesPos_removeExactRange_p, PairwiseDisjointRanges_removeExactRange_p, AllRangesPos_cat, overlapsAny_gx, findExactRange_gs, findExactRange_gn, removeExactRange_gm, removeExactRange_gi, sectorInRanges_gx, AllRangesPos_gp, overlapsAny_app_or, countUnacked_app_add, sectorInRanges_app_or, oa, ap, ac, al, ln]
  · grind [ValidBadblocks, stepBadblocks, rangesOverlap, overlapsAny, findExactRange, ackExactRange, removeExactRange, countUnacked, sectorInRanges, AllRangesPos, PairwiseDisjointRanges, AllRangesPos_mem, countUnacked_append, AllRangesPos_append, ackExactRange_len_le, ackExactRange_len_eq, countUnacked_ackExactRange_le, AllRangesPos_ackExactRange_p, removeExactRange_len_le, removeExactRange_sub, countUnacked_removeExactRange_le, AllRangesPos_removeExactRange_p, PairwiseDisjointRanges_removeExactRange_p, AllRangesPos_cat, overlapsAny_gx, findExactRange_gs, findExactRange_gn, removeExactRange_gm, removeExactRange_gi, sectorInRanges_gx, AllRangesPos_gp, overlapsAny_app_or, countUnacked_app_add, sectorInRanges_app_or, oa, ap, ac, al, ln]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
