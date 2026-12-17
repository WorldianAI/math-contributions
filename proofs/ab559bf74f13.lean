/-
  OpenGoat P vs NP hub - task ab559bf74f13
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 05:13 (UTC+2)
-/
import Mathlib

theorem OG.S293ebc67dafea9baa2a9296b76d317be : ∀ (a m : ℕ) (L : ℕ → ℕ), (∃ i, a ≤ i ∧ i < m ∧ L i ≠ L a) → ∃ b, a < b ∧ b < m ∧ L b ≠ L a ∧ ∀ k, a ≤ k → k < b → L k = L a := by
  intro a m L h
  classical
  obtain ⟨i, hi1, hi2, hi3⟩ := h
  have ex : ∃ i, a < i ∧ i < m ∧ L i ≠ L a := ⟨i, lt_of_le_of_ne hi1 (by rintro rfl; exact hi3 rfl), hi2, hi3⟩
  refine ⟨Nat.find ex, (Nat.find_spec ex).1, (Nat.find_spec ex).2.1, (Nat.find_spec ex).2.2, fun k hk1 hk2 => ?_⟩
  by_contra hne
  rcases eq_or_lt_of_le hk1 with rfl | hlt
  · exact hne rfl
  · exact Nat.find_min ex hk2 ⟨hlt, by have := (Nat.find_spec ex).2.1; omega, hne⟩
