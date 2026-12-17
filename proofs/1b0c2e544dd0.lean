/-
  OpenGoat P vs NP hub - task 1b0c2e544dd0
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 04:18 (UTC+2)
-/
import Mathlib

theorem OG.S3487155d1e662bf80cd97f6899eafa3e : ∀ (b m r : ℕ) (G : ℕ → ℕ → Prop), m ≤ b+r → (∀ i, b ≤ i → i < m → G i i) → ∃ f : ℕ → ℕ, (∀ i, b ≤ i → i < m → f i < r) ∧ ∀ i j, b ≤ i → i ≤ j → j < m → f i ≤ f j ∧ (f i = f j → G i j) := by
  intro b m r G hm hd
  refine ⟨fun i => i - b, fun i hi1 hi2 => by simp only; omega, fun i j hi hij hj => ⟨by simp only; omega, fun e => ?_⟩⟩
  simp only at e
  have : i = j := by omega
  subst this; exact hd i hi hj
