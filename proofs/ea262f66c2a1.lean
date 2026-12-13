/-
  OpenGoat P vs NP hub - task ea262f66c2a1
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 13:36 (UTC+2)
-/
import Mathlib

theorem OG.Sf456921d888efb931c7be1ea3d7e4457 : ∀ (n : ℕ) (a b : (Fin n → Bool)) (d : (Fin n → Bool) → ℕ), a ≠ b → let M : Matrix (Fin n → Bool) (Fin n → Bool) ℚ := fun i j => if i = j then (d i : ℚ) else if i = a ∧ j = b then 1 else 0; ∀ j, (∃ i, M i j ≠ 0) ↔ d j ≠ 0 ∨ j = b := by
  intro n a b d hab M j
  constructor
  · rintro ⟨i, hi⟩
    simp only [M] at hi
    by_cases hij : i = j
    · subst hij; simp at hi; left; exact_mod_cast hi
    · rw [if_neg hij] at hi
      by_cases h2 : i = a ∧ j = b
      · right; exact h2.2
      · rw [if_neg h2] at hi; exact absurd rfl hi
  · rintro (h | rfl)
    · exact ⟨j, by simp [M]; exact_mod_cast h⟩
    · exact ⟨a, by simp [M, hab]⟩
