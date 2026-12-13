/-
  OpenGoat P vs NP hub - task 01f7b1caf192
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 12:50 (UTC+2)
-/
import Mathlib

theorem OG.Sd0aba74c9668e939da8f922edf96ca64 : ∀ (n : ℕ) (a b : (Fin n → Bool)) (d : (Fin n → Bool) → ℕ), a ≠ b → let M : Matrix (Fin n → Bool) (Fin n → Bool) ℚ := fun i j => if i = j then (d i : ℚ) else if i = a ∧ j = b then 1 else 0; ∀ i, (∃ j, M i j ≠ 0) ↔ d i ≠ 0 ∨ i = a := by
  intro n a b d hab M i
  constructor
  · rintro ⟨j, hj⟩
    simp only [M] at hj
    by_cases hij : i = j
    · subst hij; simp at hj; left; exact_mod_cast hj
    · rw [if_neg hij] at hj
      by_cases h2 : i = a ∧ j = b
      · right; exact h2.1
      · rw [if_neg h2] at hj; exact absurd rfl hj
  · rintro (h | rfl)
    · exact ⟨i, by simp [M]; exact_mod_cast h⟩
    · exact ⟨b, by simp [M, hab]⟩
