/-
  OpenGoat P vs NP hub - task 32e2b4c291af
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 00:17 (UTC+2)
-/
import Mathlib

theorem OG.Sbe418774e07205ac8066af4dbcb76384 : ∀ (d k : ℕ) (enc dec : ℕ → ℕ), (∀ s ≤ d, enc s < 2^k) → (∀ s ≤ d, dec (enc s) = s) → d < 2^k := by
  intro d k enc dec h1 h2
  have hc : (Finset.range (d+1)).card ≤ (Finset.range (2^k)).card := by
    apply Finset.card_le_card_of_injOn enc
    · intro s hs
      rw [Finset.mem_coe, Finset.mem_range] at hs ⊢
      exact h1 s (by omega)
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      rw [← h2 a (by omega), ← h2 b (by omega), hab]
  simp only [Finset.card_range] at hc
  omega
