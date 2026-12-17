/-
  OpenGoat P vs NP hub - task fcc0db308e2f
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 04:14 (UTC+2)
-/
import Mathlib

theorem OG.S372135d7d5fd31143a5a4de70b4505d0 : ∀ (b m x : ℕ) (L : ℕ → ℕ), b < m → ∃ z, b ≤ z ∧ z < m ∧ (L z = x ∨ L z = L b) ∧ ∀ k, z < k → k < m → L k ≠ x ∧ L k ≠ L b := by
  intro b m x L hbm
  classical
  have hPz := Nat.findGreatest_spec (P := fun k => b ≤ k ∧ (L k = x ∨ L k = L b)) (m := b) (n := m-1) (by omega) ⟨le_rfl, Or.inr rfl⟩
  have hz := Nat.findGreatest_le (P := fun k => b ≤ k ∧ (L k = x ∨ L k = L b)) (m-1)
  refine ⟨_, hPz.1, by omega, hPz.2, fun k hk1 hk2 => ?_⟩
  have hn := Nat.findGreatest_is_greatest hk1 (by omega : k ≤ m-1)
  simp only [not_and, not_or] at hn
  exact hn (by omega)
