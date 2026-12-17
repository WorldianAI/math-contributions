/-
  OpenGoat P vs NP hub - task 81f3979f5ee2
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-16 16:23 (UTC+2)
-/
import Mathlib

theorem OG.Sa21189a2bad0ce24d10415f14c4528c9 : ∀ (x : ℚ) (a b c d L : ℕ), 0 ≤ x → x ≠ 0 → x ≤ 1 → x ≠ 1 → 3 ≤ L → 1 ≤ a → a + 1 ≤ c → 1 ≤ b → b ≤ L → 1 ≤ d → d ≤ L → x^a ≤ x ∧ x^c ≤ x^2 ∧ x^L ≤ x^b ∧ x^b ≤ x ∧ x^L ≤ x^d ∧ x^d ≤ x := by
  intro x a b c d L h0 _ h1 _ _ ha hc hb hbL hd hdL
  have P : ∀ m n : ℕ, m ≤ n → x^n ≤ x^m := fun m n hmn => pow_le_pow_of_le_one h0 h1 hmn
  have hx1 : x = x^1 := (pow_one x).symm
  refine ⟨?_, P 2 c (by omega), P b L hbL, ?_, P d L hdL, ?_⟩
  · have := P 1 a ha; rwa [pow_one] at this
  · have := P 1 b hb; rwa [pow_one] at this
  · have := P 1 d hd; rwa [pow_one] at this
