/-
  OpenGoat P vs NP hub - task 2f17d8cb5e0e
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 12:04 (UTC+2)
-/
import Mathlib

theorem OG.Sef580ac673ad94336f08127dbdf0b93c : ∀ n : ℕ, ∀ T : ℕ → (Fin 5 → ℤ) → (Fin 5 → ℤ), ∀ a b : ℕ → Fin 5 → ℤ, a 0 = b 0 → (∀ j, j < n → a (j+1) = T j (a j)) → (∀ j, j < n → b (j+1) = T j (b j)) → ∀ j, j ≤ n → a j = b j := by
  intro n T a b h0 ha hb j
  induction j with
  | zero => intro _; exact h0
  | succ j ih => intro hj; rw [ha j (by omega), hb j (by omega), ih (by omega)]
