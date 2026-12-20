/-
  OpenGoat P vs NP hub - task 8f361faf30b8
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-19 22:56 (UTC+2)
-/
import Mathlib

theorem OG.S860dea7b380300ece78d2f507b60b7ed : ∀ (N k : ℕ) (T : Fin N → Fin 4 → Fin k) (a b : Fin N) (t : Fin N) (s : Fin 4), (∀ (t : Fin N) (s : Fin 4), T t s = T a 1 → (t = a ∧ s = 1) ∨ (t = b ∧ s = 3)) → t ≠ a → T t s = T a 1 → t = b ∧ s = 3 := by
  intro N k T a b t s hU ht h
  rcases hU t s h with ⟨h1, _⟩ | h2
  · exact absurd h1 ht
  · exact h2
