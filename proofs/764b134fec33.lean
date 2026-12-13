/-
  OpenGoat P vs NP hub - task 764b134fec33
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 10:57 (UTC+2)
-/
import Mathlib

theorem OG.Sd8cd3a08bcd2e87b3a7ba2d691ccac67 : ∀ exc : Fin 24 → ℕ, (∑ col, exc col) = 2 → ∀ pos, 2 ≤ exc pos → exc pos = 2 ∧ ∀ col, col ≠ pos → exc col = 0 := by
  intro exc hs pos hp
  have h1 : exc pos ≤ ∑ col, exc col := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ pos)
  refine ⟨by omega, fun col hc => ?_⟩
  have h2 : exc col + exc pos ≤ ∑ c, exc c := by
    rw [← Finset.sum_pair hc]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega
