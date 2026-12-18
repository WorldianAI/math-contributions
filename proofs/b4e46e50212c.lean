/-
  OpenGoat P vs NP hub - task b4e46e50212c
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-17 18:35 (UTC+2)
-/
import Mathlib

theorem OG.S30ff72a8ec4317f646885583eebcbe88 : ∀ (m n : ℕ) (h : Fin m → (Fin n → ZMod 2) → ZMod 2) (v : Fin m → Fin n → ZMod 2), (∀ i x, h i (x + v i) = h i x) → ∀ x : Fin n → ZMod 2, ∑ S : Finset (Fin m), ∑ i, h i (x + ∑ j ∈ S, v j) = 0 := by
  intro m n h v hv x
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  have key : ∀ S : Finset (Fin m), h i (x + ∑ j ∈ symmDiff S {i}, v j) = h i (x + ∑ j ∈ S, v j) := by
    intro S
    by_cases hi : i ∈ S
    · have e : symmDiff S {i} = S.erase i := by
        ext j; by_cases hj : j = i <;> simp [Finset.mem_symmDiff, hj, hi]
      rw [e, ← Finset.add_sum_erase S v hi, show x + (v i + ∑ j ∈ S.erase i, v j) = (x + ∑ j ∈ S.erase i, v j) + v i by abel, hv]
    · have e : symmDiff S {i} = insert i S := by
        ext j; by_cases hj : j = i <;> simp [Finset.mem_symmDiff, hj, hi]
      rw [e, Finset.sum_insert hi, show x + (v i + ∑ j ∈ S, v j) = (x + ∑ j ∈ S, v j) + v i by abel, hv]
  apply Finset.sum_involution (fun S _ => symmDiff S {i})
  · intro S _
    rw [key]
    generalize h i (x + ∑ j ∈ S, v j) = a
    revert a; decide
  · intro S _ _ heq
    exact Finset.singleton_ne_empty i (symmDiff_eq_left.1 heq)
  · intro S _; exact symmDiff_symmDiff_cancel_right {i} S
  · intro S _; exact Finset.mem_univ (symmDiff S {i})
