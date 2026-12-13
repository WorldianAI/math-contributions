/-
  OpenGoat P vs NP hub - task ba7ff507f6cb
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 10:59 (UTC+2)
-/
import Mathlib

theorem OG.S9643ad9b08ee1e12b502146830b470fb : ∀ (k m : ℕ) (C : ℕ → ℕ), m ≤ k → C 0 = 0 → (∀ i < m, C (i+1) ≤ C i + i) → 2*C m ≤ k*(k-1) := by
  intro k m C hmk h0 hC
  have aux : ∀ i ≤ m, 2 * C i + i ≤ i * i := by
    intro i
    induction i with
    | zero => intro _; simp [h0]
    | succ j ih =>
      intro hj
      have := ih (by omega)
      have := hC j (by omega)
      nlinarith
  have ha := aux m le_rfl
  rcases k with _ | j
  · have : m = 0 := by omega
    subst this; simp [h0]
  · simp only [Nat.add_sub_cancel]
    nlinarith
