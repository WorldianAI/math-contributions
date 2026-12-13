/-
  OpenGoat P vs NP hub - task 021eca8bb982
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 12:54 (UTC+2)
-/
import Mathlib

theorem OG.Sca48234050562044d98ee5392c3c01f8 : ∀ (u v : Fin 3 → ℤ), ∃ x : Fin 3 → ℤ, (∃ i, x i ≠ 0) ∧ (∑ i, x i*u i) = 0 ∧ (∑ i, x i*v i) = 0 := by
  intro u v
  by_cases hc : (u 1 * v 2 - u 2 * v 1 = 0 ∧ u 2 * v 0 - u 0 * v 2 = 0 ∧ u 0 * v 1 - u 1 * v 0 = 0)
  · obtain ⟨c0, c1, c2⟩ := hc
    by_cases hu : u = 0
    · by_cases hv : v = 0
      · exact ⟨![1,0,0], ⟨0, by simp⟩, by simp [hu, Fin.sum_univ_three], by simp [hv, Fin.sum_univ_three]⟩
      · -- orthogonal to v
        by_cases h0 : v 0 = 0
        · exact ⟨![1,0,0], ⟨0, by simp⟩, by simp [hu, Fin.sum_univ_three], by simp [Fin.sum_univ_three, h0]⟩
        · exact ⟨![v 1, -v 0, 0], ⟨1, by simp [h0]⟩, by simp [hu, Fin.sum_univ_three], by simp [Fin.sum_univ_three]; ring⟩
    · by_cases h0 : u 0 = 0
      · by_cases h1 : u 1 = 0
        · have h2 : u 2 ≠ 0 := by
            intro h2; apply hu; funext i; fin_cases i <;> simp [h0, h1, h2]
          exact ⟨![1,0,0], ⟨0, by simp⟩, by simp [Fin.sum_univ_three, h0], by
            simp [Fin.sum_univ_three]
            have : u 2 * v 0 = 0 := by rw [h0] at c1; linarith
            rcases mul_eq_zero.mp this with h | h
            · exact absurd h h2
            · exact h⟩
        · exact ⟨![u 1, -u 0, 0], ⟨0, by simp [h1]⟩, by simp [Fin.sum_univ_three]; ring, by
            simp [Fin.sum_univ_three, h0]
            have : u 1 * v 0 = 0 := by rw [h0] at c2; linarith
            rcases mul_eq_zero.mp this with h | h
            · exact absurd h h1
            · simp [h]⟩
      · exact ⟨![u 1, -u 0, 0], ⟨1, by simp [h0]⟩, by simp [Fin.sum_univ_three]; ring, by simp [Fin.sum_univ_three]; linarith⟩
  · refine ⟨![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0], ?_, ?_, ?_⟩
    · by_contra h; push_neg at h; apply hc
      exact ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩
    · simp [Fin.sum_univ_three]; ring
    · simp [Fin.sum_univ_three]; ring
