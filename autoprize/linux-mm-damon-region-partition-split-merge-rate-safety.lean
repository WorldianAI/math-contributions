/-
  AutoPrize (autoprize.org), problem linux-mm-damon-region-partition-split-merge-rate-safety
  Accepted 2026-12-31, proof id 60175, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumRegionSpan_append (l m : List DamonRegion) : sumRegionSpan (l ++ m) = sumRegionSpan l + sumRegionSpan m := by
  induction l <;> first | grind [sumRegionSpan] | grind (splits := 20) [sumRegionSpan, Option.isSome]
theorem weightedAccessMass_append (l m : List DamonRegion) : weightedAccessMass (l ++ m) = weightedAccessMass l + weightedAccessMass m := by
  induction l <;> first | grind [weightedAccessMass] | grind (splits := 20) [weightedAccessMass, Option.isSome]
theorem incAccessAt_len_le (addr : Nat) (l : List DamonRegion) : (incAccessAt addr l).length ≤ l.length := by
  induction l <;> first | grind [incAccessAt] | grind (splits := 20) [incAccessAt, Option.isSome]
theorem incAccessAt_len_eq (addr : Nat) (l : List DamonRegion) : (incAccessAt addr l).length = l.length := by
  induction l <;> first | grind [incAccessAt] | grind (splits := 20) [incAccessAt, Option.isSome]
theorem sumRegionSpan_incAccessAt_eq (addr : Nat) (l : List DamonRegion) : sumRegionSpan (incAccessAt addr l) = sumRegionSpan l := by
  induction l <;> first | grind [incAccessAt, sumRegionSpan] | grind (splits := 20) [incAccessAt, sumRegionSpan, Option.isSome]
theorem sumRegionSpan_incAccessAt_le (addr : Nat) (l : List DamonRegion) : sumRegionSpan (incAccessAt addr l) ≤ sumRegionSpan l := by
  induction l <;> first | grind [incAccessAt, sumRegionSpan] | grind (splits := 20) [incAccessAt, sumRegionSpan, Option.isSome]
theorem sumRegionSpan_app_add  (l m : List DamonRegion) : sumRegionSpan  (l ++ m) = sumRegionSpan  l + sumRegionSpan  m := by
  induction l <;> first | grind [sumRegionSpan] | grind (splits := 20) [sumRegionSpan, Option.isSome]
theorem weightedAccessMass_app_add  (l m : List DamonRegion) : weightedAccessMass  (l ++ m) = weightedAccessMass  l + weightedAccessMass  m := by
  induction l <;> first | grind [weightedAccessMass] | grind (splits := 20) [weightedAccessMass, Option.isSome]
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
theorem sumRegionSpan_ml_hh  (l : List DamonRegion) (e : DamonRegion) (h : e ∈ l) : sumRegionSpan  [e] ≤ sumRegionSpan  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumRegionSpan]; omega
                    · have := ih g; simp only [sumRegionSpan] at *; omega
grind_pattern sumRegionSpan_ml_hh => sumRegionSpan  l, e ∈ l
theorem weightedAccessMass_ml_hh  (l : List DamonRegion) (e : DamonRegion) (h : e ∈ l) : weightedAccessMass  [e] ≤ weightedAccessMass  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [weightedAccessMass]; omega
                    · have := ih g; simp only [weightedAccessMass] at *; omega
grind_pattern weightedAccessMass_ml_hh => weightedAccessMass  l, e ∈ l
theorem sumRegionSpan_incAccessAt_lx_hh  (addr0 : Nat) (l : List DamonRegion) : sumRegionSpan  (incAccessAt addr0 l) ≤ sumRegionSpan  l := by
  induction l with
  | nil => simp [incAccessAt, sumRegionSpan]
  | cons a0 t ih => simp only [incAccessAt, sumRegionSpan]; (repeat' split) <;> simp_all [sumRegionSpan] <;> omega
grind_pattern sumRegionSpan_incAccessAt_lx_hh => sumRegionSpan  (incAccessAt addr0 l)
--auto
theorem sl (a x hi : Nat) (l : List DamonRegion) : ∀ lo m, splitListAt a x l = some m → ContiguousPartition lo hi l → ContiguousPartition lo hi m ∧ m.length = l.length + 1 ∧ sumRegionSpan m = sumRegionSpan l ∧ weightedAccessMass m = weightedAccessMass l := by
  induction l with
  | nil => intro lo m h; cases h
  | cons r t ih =>
    intro lo m h c; simp only [splitListAt] at h; simp only [ContiguousPartition] at c; split at h
    · split at h
      · rename_i q; simp only [Bool.and_eq_true, decide_eq_true_eq] at q; cases h; simp only [ContiguousPartition, sumRegionSpan, weightedAccessMass, List.length_cons]
        refine ⟨⟨c.1, q.1, by omega, trivial, q.2, c.2.2.1, c.2.2.2⟩, trivial, by omega, ?_⟩
        rw [← Nat.add_assoc, ← Nat.add_mul]; congr 2; omega
      · cases h
    · split at h
      · cases h
      · rename_i e; cases h; obtain ⟨i1, i2, i3, i4⟩ := ih _ _ e c.2.2.2; simp only [ContiguousPartition, sumRegionSpan, weightedAccessMass, List.length_cons, i2, i3, i4]
        exact ⟨⟨c.1, c.2.1, c.2.2.1, i1⟩, trivial, trivial, trivial⟩
theorem mr (r1 r2 : DamonRegion) (h1 : r1.rStart < r1.rEnd) (e : r1.nrAccesses = r2.nrAccesses) : mergedRate r1 r2 = r2.nrAccesses := by
  simp only [mergedRate]; rw [e, ← Nat.mul_add]; exact Nat.mul_div_cancel _ (by omega)
theorem ml (a hi : Nat) (r1 r2 : DamonRegion) (l : List DamonRegion) : ∀ lo, findAdjPair a l = some (r1, r2) → ContiguousPartition lo hi l → ContiguousPartition lo hi (mergeListAt a l) ∧ (mergeListAt a l).length + 1 = l.length ∧ sumRegionSpan (mergeListAt a l) = sumRegionSpan l ∧ (r1.nrAccesses = r2.nrAccesses → weightedAccessMass (mergeListAt a l) = weightedAccessMass l) := by
  induction l with
  | nil => intro lo h; cases h
  | cons r t ih =>
    cases t with
    | nil => intro lo h; cases h
    | cons b u =>
      intro lo h c; simp only [findAdjPair] at h; simp only [mergeListAt]; split at h
      · rename_i q; rw [if_pos q]; cases h; simp only [ContiguousPartition] at c ⊢; simp only [sumRegionSpan, weightedAccessMass, List.length_cons]
        obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := c
        refine ⟨⟨c1, by omega, c6, c7⟩, trivial, by omega, fun e => ?_⟩; rw [mr _ _ c2 e, e, ← Nat.add_assoc, ← Nat.add_mul]; congr 2; omega
      · rename_i q; rw [if_neg q]; rw [ContiguousPartition] at c; obtain ⟨i1, i2, i3, i4⟩ := ih _ h c.2.2.2
        refine ⟨⟨c.1, c.2.1, c.2.2.1, i1⟩, by rw [List.length_cons, i2]; rfl, by rw [sumRegionSpan, i3]; rfl, fun e => by rw [weightedAccessMass, i4 e]; rfl⟩
theorem ia (x hi : Nat) (l : List DamonRegion) : ∀ lo, ContiguousPartition lo hi l → ContiguousPartition lo hi (incAccessAt x l) := by
  induction l with
  | nil => exact fun lo h => h
  | cons r t ih => intro lo h; simp only [incAccessAt]; split
                   · exact h
                   · exact ⟨h.1, h.2.1, h.2.2.1, ih _ h.2.2.2⟩
theorem lb (r1 r2 : DamonRegion) (h1 : r1.rStart < r1.rEnd) : min r1.nrAccesses r2.nrAccesses ≤ mergedRate r1 r2 := by
  simp only [mergedRate]; rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_add]; exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)) (Nat.mul_le_mul_right _ (Nat.min_le_right _ _))
theorem ub (r1 r2 : DamonRegion) : mergedRate r1 r2 ≤ max r1.nrAccesses r2.nrAccesses := by
  simp only [mergedRate]; apply Nat.div_le_of_le_mul; rw [Nat.add_mul, Nat.mul_comm r1.nrAccesses, Nat.mul_comm r2.nrAccesses]; exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_max_left _ _)) (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))
theorem c1 (s : DamonState) (a b : Nat) (h : ValidDamon s) : weightedAccessMass (stepDamon s (.splitRegion a b)).regions = weightedAccessMass s.regions ∧ sumRegionSpan (stepDamon s (.splitRegion a b)).regions = s.targetMax - s.targetMin := by
  simp only [stepDamon]; split
  · exact ⟨rfl, h.2.2.2.2.2⟩
  · split
    · exact ⟨rfl, h.2.2.2.2.2⟩
    · rename_i e; have q := sl _ _ _ _ _ _ e h.2.2.2.1; exact ⟨q.2.2.2, q.2.2.1.trans h.2.2.2.2.2⟩
--nohint sl
--nohint mr
--nohint ml
--nohint ia
--nohint lb
--nohint ub
--nohint c1

set_option maxHeartbeats 0 in
theorem step_ok (s : DamonState) (op : DamonOp) (h : ValidDamon s) : ValidDamon (stepDamon s op) := by
  have hv0 := h
  simp only [ValidDamon] at h
  cases op <;> (try simp only [stepDamon]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidDamon]); (repeat' apply And.intro)))
  · omega
  · omega
  · omega
  · exact (sl _ _ _ _ _ _ (by assumption) h.2.2.2.1).1
  · rename_i c _ _ e; have := (sl _ _ _ _ _ _ e h.2.2.2.1).2.1; omega
  · rename_i c _ _ e; exact (sl _ _ _ _ _ _ e h.2.2.2.1).2.2.1.trans h.2.2.2.2.2
  · omega
  · omega
  · omega
  · rename_i e _; exact (ml _ _ _ _ _ _ e h.2.2.2.1).1
  · rename_i e _; have := (ml _ _ _ _ _ _ e h.2.2.2.1).2.1; have := h.2.2.2.2.1; omega
  · rename_i e _; exact (ml _ _ _ _ _ _ e h.2.2.2.1).2.2.1.trans h.2.2.2.2.2
  · omega
  · omega
  · omega
  · exact ia _ _ _ _ h.2.2.2.1
  · grind [incAccessAt, incAccessAt_len_le, incAccessAt_len_eq]
  · grind [sumRegionSpan, incAccessAt, sumRegionSpan_append, incAccessAt_len_le, incAccessAt_len_eq, sumRegionSpan_incAccessAt_eq, sumRegionSpan_incAccessAt_le, sumRegionSpan_app_add]
theorem run_ok (ops : List DamonOp) : ∀ s, ValidDamon s → ValidDamon (runDamon s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDamon, initDamon, absDiff, sumRegionSpan, weightedAccessMass, mergedRate, splitListAt, findAdjPair, mergeListAt, incAccessAt, ContiguousPartition, sumRegionSpan_append, weightedAccessMass_append, incAccessAt_len_le, incAccessAt_len_eq, sumRegionSpan_incAccessAt_eq, sumRegionSpan_incAccessAt_le, sumRegionSpan_app_add, weightedAccessMass_app_add]; done) | grind [ValidDamon, initDamon, absDiff, sumRegionSpan, weightedAccessMass, mergedRate, splitListAt, findAdjPair, mergeListAt, incAccessAt, ContiguousPartition, sumRegionSpan_append, weightedAccessMass_append, incAccessAt_len_le, incAccessAt_len_eq, sumRegionSpan_incAccessAt_eq, sumRegionSpan_incAccessAt_le, sumRegionSpan_app_add, weightedAccessMass_app_add] | (simp [ValidDamon, initDamon, absDiff, sumRegionSpan, weightedAccessMass, mergedRate, splitListAt, findAdjPair, mergeListAt, incAccessAt, ContiguousPartition, sumRegionSpan_append, weightedAccessMass_append, incAccessAt_len_le, incAccessAt_len_eq, sumRegionSpan_incAccessAt_eq, sumRegionSpan_incAccessAt_le, sumRegionSpan_app_add, weightedAccessMass_app_add]; omega))
  · exact (c1 _ _ _ (by assumption)).1
  · exact (c1 _ _ _ (by assumption)).2
  · exact lb _ _ (by assumption)
  · exact ub _ _
  · rename_i s a r1 r2 h c e q; have z : absDiff r1.nrAccesses r2.nrAccesses = 0 := by simp [absDiff, q]
    have m := (ml _ _ _ _ _ _ e h.2.2.2.1).2.2.2 q
    simp only [stepDamon]; rw [if_neg (by omega), e]; dsimp only; rw [if_neg (by omega)]; exact m
  · (simp_all [absDiff, sumRegionSpan, weightedAccessMass, mergedRate, splitListAt, findAdjPair, mergeListAt, incAccessAt, initDamon, stepDamon, runDamon, ContiguousPartition, ValidDamon, damonWitnessTrace, sumRegionSpan_append, weightedAccessMass_append, incAccessAt_len_le, incAccessAt_len_eq, sumRegionSpan_incAccessAt_eq, sumRegionSpan_incAccessAt_le, sumRegionSpan_app_add, weightedAccessMass_app_add]; done)
  · (simp_all [absDiff, sumRegionSpan, weightedAccessMass, mergedRate, splitListAt, findAdjPair, mergeListAt, incAccessAt, initDamon, stepDamon, runDamon, ContiguousPartition, ValidDamon, damonWitnessTrace, sumRegionSpan_append, weightedAccessMass_append, incAccessAt_len_le, incAccessAt_len_eq, sumRegionSpan_incAccessAt_eq, sumRegionSpan_incAccessAt_le, sumRegionSpan_app_add, weightedAccessMass_app_add]; done)
  · (simp_all [absDiff, sumRegionSpan, weightedAccessMass, mergedRate, splitListAt, findAdjPair, mergeListAt, incAccessAt, initDamon, stepDamon, runDamon, ContiguousPartition, ValidDamon, damonWitnessTrace, sumRegionSpan_append, weightedAccessMass_append, incAccessAt_len_le, incAccessAt_len_eq, sumRegionSpan_incAccessAt_eq, sumRegionSpan_incAccessAt_le, sumRegionSpan_app_add, weightedAccessMass_app_add]; done)
  · (simp_all [absDiff, sumRegionSpan, weightedAccessMass, mergedRate, splitListAt, findAdjPair, mergeListAt, incAccessAt, initDamon, stepDamon, runDamon, ContiguousPartition, ValidDamon, damonWitnessTrace, sumRegionSpan_append, weightedAccessMass_append, incAccessAt_len_le, incAccessAt_len_eq, sumRegionSpan_incAccessAt_eq, sumRegionSpan_incAccessAt_le, sumRegionSpan_app_add, weightedAccessMass_app_add]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
