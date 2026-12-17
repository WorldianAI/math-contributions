/-
  OpenGoat P vs NP hub - task 8f52667dafd3
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 04:05 (UTC+2)
-/
import Mathlib

theorem OG.S266b7e3696b64caf63c78c3903cfb6f2 : ∀ (t : ℕ → ℕ) (r a b : ℕ), t 0 ≤ a → (∀ i < r, t (i+1) ≤ t i + b) → t r ≤ a + r*b := by
  intro t r a b h0 h
  have key : ∀ k, k ≤ r → t k ≤ a + k*b := by
    intro k
    induction k with
    | zero => intro _; simpa using h0
    | succ k ih =>
      intro hk
      have := h k (by omega)
      have := ih (by omega)
      rw [Nat.succ_mul]; omega
  exact key r le_rfl
