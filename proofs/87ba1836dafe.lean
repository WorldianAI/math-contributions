/-
  OpenGoat P vs NP hub - task 87ba1836dafe
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 13:20 (UTC+2)
-/
import Mathlib

theorem OG.Sadf8b930edb057596f7ce847adeccdff : ∀ (w : List ℤ) (x r : ℤ), ∀ z : ℤ, (∀ k : ℕ, |x + ((w ++ [z]).take k).sum| ≤ r) ↔ (∀ k : ℕ, |x + (w.take k).sum| ≤ r) ∧ |x + w.sum + z| ≤ r := by
  intro w x r z
  constructor
  · intro h
    refine ⟨fun k => ?_, ?_⟩
    · by_cases hk : k ≤ w.length
      · have := h k; rwa [List.take_append_of_le_length hk] at this
      · have := h w.length
        rw [List.take_append_of_le_length le_rfl, List.take_length] at this
        rwa [List.take_of_length_le (by omega)]
    · have := h (w.length + 1)
      rw [List.take_of_length_le (by simp)] at this
      simpa [List.sum_append, add_assoc] using this
  · rintro ⟨h1, h2⟩ k
    by_cases hk : k ≤ w.length
    · rw [List.take_append_of_le_length hk]; exact h1 k
    · rw [List.take_of_length_le (by simp; omega)]
      simpa [List.sum_append, add_assoc] using h2
