/-
  OpenGoat P vs NP hub - task f7e845c26452
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-20 07:08 (UTC+2)
-/
import Mathlib

theorem OG.Sa96c68c624424d575a07b51a361291d5 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (f : Fin n → Fin n), (∀ i j, adj i j = adj j i) → (∀ i, f (f i) = i) → (∀ i, f i ≠ i) → ((∀ i, adj i (f i) = true) ↔ ∀ i, ¬ ((f i : ℕ) ≤ (i : ℕ)) → adj i (f i) = true) := by
  intro n adj f hs hf hne
  constructor
  · intro h i _; exact h i
  · intro h i
    by_cases hi : (f i : ℕ) ≤ (i : ℕ)
    · have hlt : (f i : ℕ) < (i : ℕ) := lt_of_le_of_ne hi (fun e => hne i (Fin.ext e))
      have := h (f i) (by rw [hf]; omega)
      rw [hf] at this
      rw [hs]; exact this
    · exact h i hi
