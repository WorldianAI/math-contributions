/-
  AutoPrize (autoprize.org), problem linux-rcu-watching-parity-nmi-nest-mono
  Accepted 2026-12-31, proof id 61231, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem SortedLe_so (a : Nat) (l : List Nat) : SortedLe (a :: l) ↔ (∀ x ∈ l, a ≤ x) ∧ SortedLe l := by
  induction l generalizing a <;> first | grind [SortedLe] | grind (splits := 20) [SortedLe, Option.isSome]
theorem SortedLe_st (a : Nat) (l : List Nat) (h : SortedLe (a :: l)) : SortedLe l := by
  induction l <;> first | grind [SortedLe] | grind (splits := 20) [SortedLe, Option.isSome]
theorem SortedLe_sa (b : Nat) (l : List Nat) (h : SortedLe l) (h2 : ∀ x ∈ l, x ≤ b) : SortedLe (l ++ [b]) := by
  induction l <;> first | grind [SortedLe, SortedLe_so] | grind (splits := 20) [SortedLe, SortedLe_so, Option.isSome]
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
theorem SortedLe_pw_hh (l : List Nat) : SortedLe l ↔ l.Pairwise (fun uu vv => uu ≤ vv) := by
  induction l with
  | nil => simp [SortedLe]
  | cons a t ih => first | (simp only [SortedLe, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [SortedLe]
    | cons c u =>
      simp only [SortedLe] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem SortedLe_sl_hh (l m : List Nat) (h : m.Sublist l) (h2 : SortedLe l) : SortedLe m := by
  rw [SortedLe_pw_hh] at *; exact h2.sublist h
theorem SortedLe_tail_sq (l : List Nat) (h : SortedLe l) : SortedLe l.tail := SortedLe_sl_hh _ _ (List.tail_sublist _) h
theorem SortedLe_dropLast_sq (l : List Nat) (h : SortedLe l) : SortedLe l.dropLast := SortedLe_sl_hh _ _ (List.dropLast_sublist _) h
--auto
theorem ap (a b : List RcuWatchOp) (s : RcuWatchState) : runRcuWatch s (a ++ b) = runRcuWatch (runRcuWatch s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons o t ih => exact ih _
theorem e1 (k w n m a b c d : Nat) (g : List Nat) (r : Nat) (h : ¬ (n = 0 ∧ m = 0)) : runRcuWatch ⟨w, n, m, a, b, c, d, g, r⟩ (repeatOp .nmiEnter k) = ⟨w, n, m + k, a, b, c, d, g, r⟩ := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => simp only [repeatOp, runRcuWatch, stepRcuWatch]; rw [if_neg (by simpa using h), ih _ (by omega), show m + 1 + k = m + (k + 1) from by omega]
theorem x1 (k w n m a b c d : Nat) (g : List Nat) (r : Nat) (h : 0 < n) : runRcuWatch ⟨w, n, m + k, a, b, c, d, g, r⟩ (repeatOp .nmiExit k) = ⟨w, n, m, a, b, c, d, g, r⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [repeatOp, runRcuWatch, stepRcuWatch]; rw [if_neg (by simp), if_neg (by simp; omega)]; exact ih
theorem x0 (k w a b c d : Nat) (g : List Nat) (r : Nat) : runRcuWatch ⟨w, 0, k + 1, a, b, c, d, g, r⟩ (repeatOp .nmiExit (k + 1)) = ⟨w + 1, 0, 0, a, b, c, d + 1, g, r⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [repeatOp]; simp only [runRcuWatch, stepRcuWatch]; rw [if_neg (by simp), if_neg (by simp)]; exact ih
theorem r0 (s : RcuWatchState) (k : Nat) (h : s.nesting = 0) (h' : s.nmiNesting = 0) : runRcuWatch s (nmiRoundtrip k) = ⟨s.watching + 1 + 1, 0, 0, s.eqsEnterCount, s.eqsExitCount, s.nmiFromEqsCount + 1, s.nmiToEqsCount + 1, s.gpSnapshots, s.rejectCount⟩ := by
  obtain ⟨w, n, m, a, b, c, d, g, r⟩ := s; cases h; cases h'
  rw [nmiRoundtrip, ap]; have : runRcuWatch ⟨w, 0, 0, a, b, c, d, g, r⟩ (repeatOp .nmiEnter (k + 1)) = ⟨w + 1, 0, k + 1, a, b, c + 1, d, g, r⟩ := by
    have := e1 k (w + 1) 0 1 a b (c + 1) d g r (by omega); rw [Nat.add_comm 1 k] at this; exact this
  rw [this]; exact x0 _ _ _ _ _ _ _ _
theorem r1 (s : RcuWatchState) (k : Nat) (h : s.nesting > 0) : runRcuWatch s (nmiRoundtrip k) = s := by
  obtain ⟨w, n, m, a, b, c, d, g, r⟩ := s; rw [nmiRoundtrip, ap, e1 _ _ _ _ _ _ _ _ _ _ (fun q => Nat.ne_of_gt h q.1)]; exact x1 _ _ _ _ _ _ _ _ _ _ h
--nohint ap
--nohint e1
--nohint x1
--nohint x0
--nohint r0
--nohint r1


set_option maxHeartbeats 0 in
theorem step_ok (s : RcuWatchState) (op : RcuWatchOp) (h : ValidRcuWatching s) : ValidRcuWatching (stepRcuWatch s op) := by
  simp only [ValidRcuWatching] at h
  cases op <;> (try simp only [stepRcuWatch]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRcuWatching]); (repeat' apply And.intro)))
  · omega
  · grind []
  · grind []
  · grind [SortedLe, SortedLe_so, SortedLe_st, SortedLe_sa, SortedLe_tail_sq, SortedLe_dropLast_sq]
  · grind []
  · omega
  · grind []
  · omega
  · grind []
  · grind []
  · grind [SortedLe, SortedLe_so, SortedLe_st, SortedLe_sa, SortedLe_tail_sq, SortedLe_dropLast_sq]
  · grind []
  · omega
  · grind []
  · omega
  · grind []
  · grind []
  · grind [SortedLe, SortedLe_so, SortedLe_st, SortedLe_sa, SortedLe_tail_sq, SortedLe_dropLast_sq]
  · grind []
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · grind [SortedLe, SortedLe_so, SortedLe_st, SortedLe_sa, SortedLe_tail_sq, SortedLe_dropLast_sq]
  · grind []
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · grind [SortedLe, SortedLe_so, SortedLe_st, SortedLe_sa, SortedLe_tail_sq, SortedLe_dropLast_sq]
  · grind []
  · omega
  · grind []
  · omega
  · grind []
  · grind []
  · grind [SortedLe, SortedLe_so, SortedLe_st, SortedLe_sa, SortedLe_tail_sq, SortedLe_dropLast_sq]
  · grind []
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · grind [SortedLe, SortedLe_so, SortedLe_st, SortedLe_sa, SortedLe_tail_sq, SortedLe_dropLast_sq]
  · grind []
  · omega
  · grind []
  · omega
  · grind []
  · grind []
  · grind [SortedLe, SortedLe_so, SortedLe_st, SortedLe_sa, SortedLe_tail_sq, SortedLe_dropLast_sq]
  · grind []
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind [SortedLe, SortedLe_so, SortedLe_st, SortedLe_sa, SortedLe_tail_sq, SortedLe_dropLast_sq]
  · grind []
  · omega
  · omega
theorem run_ok (ops : List RcuWatchOp) : ∀ s, ValidRcuWatching s → ValidRcuWatching (runRcuWatch s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidRcuWatching (initRcuWatch ) := by
  first | (simp [ValidRcuWatching, initRcuWatch, rejWatch, repeatOp, nmiRoundtrip, SortedLe, SortedLe_so, SortedLe_st, SortedLe_sa, SortedLe_tail_sq, SortedLe_dropLast_sq]; done) | grind [ValidRcuWatching, initRcuWatch, rejWatch, repeatOp, nmiRoundtrip, SortedLe, SortedLe_so, SortedLe_st, SortedLe_sa, SortedLe_tail_sq, SortedLe_dropLast_sq] | (simp [ValidRcuWatching, initRcuWatch, rejWatch, repeatOp, nmiRoundtrip, SortedLe, SortedLe_so, SortedLe_st, SortedLe_sa, SortedLe_tail_sq, SortedLe_dropLast_sq]; omega)
theorem reach_ok  (ops : List RcuWatchOp) : ValidRcuWatching (runRcuWatch (initRcuWatch ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runRcuWatch (initRcuWatch ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRcuWatching, initRcuWatch, rejWatch, repeatOp, nmiRoundtrip, SortedLe, SortedLe_so, SortedLe_st, SortedLe_sa, SortedLe_tail_sq, SortedLe_dropLast_sq]; done) | grind [ValidRcuWatching, initRcuWatch, rejWatch, repeatOp, nmiRoundtrip, SortedLe, SortedLe_so, SortedLe_st, SortedLe_sa, SortedLe_tail_sq, SortedLe_dropLast_sq] | (simp [ValidRcuWatching, initRcuWatch, rejWatch, repeatOp, nmiRoundtrip, SortedLe, SortedLe_so, SortedLe_st, SortedLe_sa, SortedLe_tail_sq, SortedLe_dropLast_sq]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runRcuWatch, rejWatch, repeatOp, nmiRoundtrip, SortedLe, SortedLe_so, SortedLe_st, SortedLe_sa, SortedLe_tail_sq, SortedLe_dropLast_sq]
       | cons op t ih =>
         simp only [runRcuWatch] at *
         have h1 := ih (stepRcuWatch s op)
         cases op <;> simp only [stepRcuWatch] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRcuWatching, rejWatch, repeatOp, nmiRoundtrip, SortedLe, SortedLe_so, SortedLe_st, SortedLe_sa, SortedLe_tail_sq, SortedLe_dropLast_sq])
  · rename_i h a b; rw [r0 _ _ a b]
  · rename_i h a b; rw [r0 _ _ a b]
  · rename_i h a b; rw [r0 _ _ a b]
  · rename_i h a b; rw [r0 _ _ a b]; have := h.2.1.2 ⟨a, b⟩; (try dsimp only); omega
  · rename_i h a; rw [r1 _ _ a]
  · rename_i h a; rw [r1 _ _ a]
  · rename_i h a; rw [r1 _ _ a]
  · rename_i h a; rw [r1 _ _ a]; exact h.2.2.1.2 (Or.inl a)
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
  · decide +kernel
