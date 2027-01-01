/-
  AutoPrize (autoprize.org), problem linux-blk-merge-bio-segment-split-bounds
  Accepted 2026-12-31, proof id 61173, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumSegBytes_append (l m : List PhysSeg) : sumSegBytes (l ++ m) = sumSegBytes l + sumSegBytes m := by
  induction l <;> first | grind [sumSegBytes] | grind (splits := 20) [sumSegBytes, Option.isSome]
theorem sumSegBytes_app_add  (l m : List PhysSeg) : sumSegBytes  (l ++ m) = sumSegBytes  l + sumSegBytes  m := by
  induction l <;> first | grind [sumSegBytes] | grind (splits := 20) [sumSegBytes, Option.isSome]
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
theorem sumSegBytes_ml_hh  (l : List PhysSeg) (e : PhysSeg) (h : e ∈ l) : sumSegBytes  [e] ≤ sumSegBytes  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumSegBytes]; omega
                    · have := ih g; simp only [sumSegBytes] at *; omega
grind_pattern sumSegBytes_ml_hh => sumSegBytes  l, e ∈ l
--auto
theorem ln (l : List PhysSeg) (h : l ≠ []) (n : Nat) : (mergeIntoLast n l).length = l.length ∧ sumSegBytes (mergeIntoLast n l) = sumSegBytes l + n ∧ ∃ y ∈ l, lastSeg? l = some y ∧ ∀ x ∈ mergeIntoLast n l, x ∈ l ∨ x = { y with byteLen := y.byteLen + n } := by
  induction l with
  | nil => exact absurd rfl h
  | cons a t ih =>
    cases t with
    | nil => exact ⟨rfl, by simp [mergeIntoLast, sumSegBytes], a, by simp, rfl, fun x m => Or.inr (List.mem_singleton.1 m)⟩
    | cons b u =>
      obtain ⟨h1, h2, y, h3, h4, h5⟩ := ih (by simp); refine ⟨congrArg (· + 1) h1, ?_, y, List.mem_cons_of_mem _ h3, h4, fun x m => ?_⟩
      · show a.byteLen + sumSegBytes (mergeIntoLast n (b :: u)) = a.byteLen + sumSegBytes (b :: u) + n; omega
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inl (by simp)
        · exact (h5 x m).imp (List.mem_cons_of_mem _) id
theorem l0 (l : List PhysSeg) (y : PhysSeg) (h : lastSeg? l = some y) : l ≠ [] := fun e => by rw [e] at h; cases h
theorem sa (l : List PhysSeg) (r : PhysSeg) : sumSegBytes (l ++ [r]) = sumSegBytes l + r.byteLen := by
  induction l with
  | nil => simp [sumSegBytes]
  | cons a t ih => simp only [List.cons_append, sumSegBytes, ih]; omega
theorem sb (l : List (List PhysSeg)) (r : List PhysSeg) : sumBioBytes (l ++ [r]) = sumBioBytes l + sumSegBytes r := by
  induction l with
  | nil => simp [sumBioBytes]
  | cons a t ih => simp only [List.cons_append, sumBioBytes, ih]; omega
theorem em (L : QueueLimits) (l : List (List PhysSeg)) (c : List PhysSeg) (n : c ≠ []) (hc : SegsCompliant L c) (h : ∀ b ∈ l, 1 ≤ b.length ∧ SegsCompliant L b) : ∀ b ∈ l ++ [c], 1 ≤ b.length ∧ SegsCompliant L b := fun b m => by
  rcases List.mem_append.1 m with m | m
  · exact h b m
  · rw [List.mem_singleton.1 m]; exact ⟨List.length_pos_iff.2 n, hc⟩
theorem step_ok (s : SplitState) (o : SplitOp) (h : ValidSplit s) : ValidSplit (stepSplit s o) := by
  have ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases o with
  | flushBio =>
    simp only [stepSplit]; split
    · exact h
    · rename_i z; exact ⟨h1, h2, ⟨Nat.zero_le _, fun x m => (by cases m)⟩, em _ _ _ (by simpa using z) h3 h4, by dsimp only; rw [sb, h5], h6⟩
  | feedBvec p n =>
    simp only [stepSplit]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, beq_iff_eq, decide_eq_true_eq] at z
      have one : SegsCompliant s.lim [⟨p, n⟩] := ⟨h1, fun x m => by rw [List.mem_singleton.1 m]; dsimp only; omega⟩
      have so : sumSegBytes [⟨p, n⟩] = n := rfl
      split
      · rename_i y e; obtain ⟨m1, m2, w, m3, m4, m5⟩ := ln s.curSegs (l0 _ _ e) n; rw [e] at m4; cases m4; split
        · rename_i c; simp only [canCoalesce, Bool.and_eq_true, decide_eq_true_eq] at c
          refine ⟨h1, h2, ⟨by dsimp only; rw [m1]; exact h3.1, fun x m => ?_⟩, h4, h5, by dsimp only; omega⟩
          rcases m5 x m with q | q
          · exact h3.2 x q
          · rw [q]; dsimp only; omega
        · split
          · refine ⟨h1, h2, ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega, fun x m => ?_⟩, h4, h5, by dsimp only; rw [sa]; dsimp only; omega⟩
            rcases List.mem_append.1 m with m | m
            · exact h3.2 x m
            · exact one.2 x m
          · exact ⟨h1, h2, one, em _ _ _ (l0 _ _ e) h3 h4, by dsimp only; rw [sb, h5], by dsimp only; omega⟩
      · rename_i e; have q : s.curSegs = [] := by
          cases c : s.curSegs with
          | nil => rfl
          | cons a t => obtain ⟨_, _, w, _, m4, _⟩ := ln (a :: t) (by simp) n; rw [c, m4] at e; cases e
        rw [q] at h6; have h6 : s.emittedBytes + 0 = _ := h6
        exact ⟨h1, h2, one, h4, h5, by dsimp only; omega⟩
theorem c1 (s : SplitState) (y : PhysSeg) (p n : Nat) (e : lastSeg? s.curSegs = some y) (a : 1 ≤ n) (b : p = y.startAddr + y.byteLen) (c : y.byteLen + n ≤ s.lim.maxSegmentSize) : (stepSplit s (.feedBvec p n)).curSegs.length = s.curSegs.length := by
  simp only [stepSplit]; rw [if_neg (by simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega), e]; dsimp only; rw [if_pos (by simp only [canCoalesce, b, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]; exact c)]; exact (ln _ (l0 _ _ e) n).1
--nohint ln
--nohint l0
--nohint sa
--nohint sb
--nohint em
--nohint c1



theorem run_ok (ops : List SplitOp) : ∀ s, ValidSplit s → ValidSplit (runSplit s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (maxSegs maxSegSize : Nat) : ValidSplit (initSplit maxSegs maxSegSize) := by
  first | (simp [ValidSplit, initSplit, sumSegBytes, sumBioBytes, lastSeg?, mergeIntoLast, canCoalesce, SegsCompliant, sumSegBytes_append, sumSegBytes_app_add]; done) | grind [ValidSplit, initSplit, sumSegBytes, sumBioBytes, lastSeg?, mergeIntoLast, canCoalesce, SegsCompliant, sumSegBytes_append, sumSegBytes_app_add] | (simp [ValidSplit, initSplit, sumSegBytes, sumBioBytes, lastSeg?, mergeIntoLast, canCoalesce, SegsCompliant, sumSegBytes_append, sumSegBytes_app_add]; omega)
theorem reach_ok (maxSegs maxSegSize : Nat) (ops : List SplitOp) : ValidSplit (runSplit (initSplit maxSegs maxSegSize) ops) := run_ok ops _ (init_ok maxSegs maxSegSize)
grind_pattern reach_ok => runSplit (initSplit maxSegs maxSegSize) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSplit, initSplit, sumSegBytes, sumBioBytes, lastSeg?, mergeIntoLast, canCoalesce, SegsCompliant, sumSegBytes_append, sumSegBytes_app_add]; done) | grind [ValidSplit, initSplit, sumSegBytes, sumBioBytes, lastSeg?, mergeIntoLast, canCoalesce, SegsCompliant, sumSegBytes_append, sumSegBytes_app_add] | (simp [ValidSplit, initSplit, sumSegBytes, sumBioBytes, lastSeg?, mergeIntoLast, canCoalesce, SegsCompliant, sumSegBytes_append, sumSegBytes_app_add]; omega))
  · rename_i h e a b c; exact c1 _ _ _ _ e a b c
  · grind [ValidSplit, stepSplit, sumSegBytes, sumBioBytes, lastSeg?, mergeIntoLast, canCoalesce, SegsCompliant, sumSegBytes_append, sumSegBytes_app_add]
  · grind [ValidSplit, stepSplit, sumSegBytes, sumBioBytes, lastSeg?, mergeIntoLast, canCoalesce, SegsCompliant, sumSegBytes_append, sumSegBytes_app_add]
  · grind [ValidSplit, stepSplit, sumSegBytes, sumBioBytes, lastSeg?, mergeIntoLast, canCoalesce, SegsCompliant, sumSegBytes_append, sumSegBytes_app_add]
  · grind [ValidSplit, stepSplit, sumSegBytes, sumBioBytes, lastSeg?, mergeIntoLast, canCoalesce, SegsCompliant, sumSegBytes_append, sumSegBytes_app_add]
  · grind [ValidSplit, stepSplit, sumSegBytes, sumBioBytes, lastSeg?, mergeIntoLast, canCoalesce, SegsCompliant, sumSegBytes_append, sumSegBytes_app_add]
  · (simp_all [sumSegBytes, sumBioBytes, lastSeg?, mergeIntoLast, initSplit, canCoalesce, stepSplit, runSplit, SegsCompliant, ValidSplit, splitWitness, sumSegBytes_append, sumSegBytes_app_add]; done)
  · (simp_all [sumSegBytes, sumBioBytes, lastSeg?, mergeIntoLast, initSplit, canCoalesce, stepSplit, runSplit, SegsCompliant, ValidSplit, splitWitness, sumSegBytes_append, sumSegBytes_app_add]; done)
  · (simp_all [sumSegBytes, sumBioBytes, lastSeg?, mergeIntoLast, initSplit, canCoalesce, stepSplit, runSplit, SegsCompliant, ValidSplit, splitWitness, sumSegBytes_append, sumSegBytes_app_add]; done)
  · (simp_all [sumSegBytes, sumBioBytes, lastSeg?, mergeIntoLast, initSplit, canCoalesce, stepSplit, runSplit, SegsCompliant, ValidSplit, splitWitness, sumSegBytes_append, sumSegBytes_app_add]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
