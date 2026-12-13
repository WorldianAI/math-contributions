/-
  OpenGoat P vs NP hub - task 319b8d16ab95
  Points: 48
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 04:22 (UTC+2)
-/
import Mathlib

theorem OG.Sf6e4caafefc30f2ba645813ff2c8c4b6 : ∀ (w : List ℤ) (r d : ℤ), let fits := fun (x : ℤ) (w : List ℤ) => ∀ i : ℕ, -r ≤ x + (w.take i).sum ∧ x + (w.take i).sum ≤ r+d; 0 ≤ r → |w.sum| ≤ d → (w.map (fun z => |z|)).sum ≤ r → fits (max 0 (-w.sum) - r) ([2*r,-r] ++ w ++ [r,-(2*r)]) := by
  intro w r d
  dsimp only
  intro hr hS hA i
  have habs : ∀ (l : List ℤ) j, |(l.take j).sum| ≤ (l.map (fun z => |z|)).sum := by
    intro l
    induction l with
    | nil => intro j; simp
    | cons a t ih =>
      intro j
      have hnn : 0 ≤ (t.map (fun z => |z|)).sum := List.sum_nonneg (by simp)
      cases j with
      | zero => simp only [List.take_zero, List.sum_nil, abs_zero, List.map_cons, List.sum_cons]; positivity
      | succ j =>
        simp only [List.take_succ_cons, List.sum_cons, List.map_cons]
        calc |a + (t.take j).sum| ≤ |a| + |(t.take j).sum| := abs_add_le _ _
          _ ≤ |a| + (t.map (fun z => |z|)).sum := by linarith [ih j]
  have hSd := abs_le.mp hS
  have hm0 : (0:ℤ) ≤ max 0 (-w.sum) := le_max_left _ _
  have hm1 : -w.sum ≤ max 0 (-w.sum) := le_max_right _ _
  have hm2 : max 0 (-w.sum) ≤ d := max_le (by linarith [abs_nonneg w.sum]) (by linarith)
  have hm3 : max 0 (-w.sum) + w.sum ≤ d := by
    rcases le_total 0 (-w.sum) with h | h
    · rw [max_eq_right h]; linarith [abs_nonneg w.sum]
    · rw [max_eq_left h]; linarith
  rcases i with _ | _ | k
  · simp only [List.take_zero, List.sum_nil, add_zero]
    constructor <;> linarith
  · have e1 : ([2*r, -r] ++ w ++ [r, -(2*r)]).take (0 + 1) = [2*r] := by simp
    rw [e1, List.sum_singleton]
    constructor <;> linarith
  · have e : ([2*r, -r] ++ w ++ [r, -(2*r)]).take (k + 1 + 1) = 2*r :: -r :: (w ++ [r, -(2*r)]).take k := by simp
    rw [e, List.take_append]
    simp only [List.sum_cons, List.sum_append]
    rcases Nat.lt_or_ge w.length k with hk | hk
    · rcases Nat.lt_or_ge (w.length + 1) k with hk2 | hk2
      · rw [List.take_of_length_le (by omega : w.length ≤ k)]
        rw [List.take_of_length_le (by simp; omega : [r, -(2*r)].length ≤ k - w.length)]
        simp only [List.sum_cons, List.sum_nil]
        constructor <;> linarith
      · have h1 : k - w.length = 1 := by omega
        rw [h1, List.take_of_length_le (by omega : w.length ≤ k)]
        simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil]
        constructor <;> linarith
    · have h0 : k - w.length = 0 := by omega
      rw [h0, List.take_zero, List.sum_nil]
      have := abs_le.mp ((habs w k).trans hA)
      constructor <;> linarith
