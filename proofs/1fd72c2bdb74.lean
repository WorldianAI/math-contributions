/-
  OpenGoat P vs NP hub - task 1fd72c2bdb74
  Points: 48
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 04:16 (UTC+2)
-/
import Mathlib

theorem OG.Sb0b157a45f452d044f5118dceffb5af2 : ∀ (T : Finset ℝ) (p N D : ℝ → ℝ) (c : ℝ), (∀ t ∈ T, 0 ≤ p t ∧ 0 ≤ N t ∧ 0 ≤ D t) → 0 < (∑ t ∈ T, p t * D t) → (∑ t ∈ T, p t * N t) ≤ c * (∑ t ∈ T, p t * D t) → ∃ t ∈ T, 0 < p t ∧ 0 < D t ∧ N t ≤ c * D t := by
  intro T p N D c hnn hpos hle
  by_contra hc
  push_neg at hc
  have hge : ∀ t ∈ T, c * (p t * D t) ≤ p t * N t := by
    intro t ht
    obtain ⟨hp, hN, hD⟩ := hnn t ht
    rcases hp.eq_or_lt with h0 | hp'
    · rw [← h0]; simp
    rcases hD.eq_or_lt with h0 | hD'
    · rw [← h0]; simp only [mul_zero]; exact mul_nonneg hp hN
    have := hc t ht hp' hD'
    nlinarith
  obtain ⟨t0, ht0, hpd⟩ : ∃ t ∈ T, 0 < p t * D t := by
    by_contra hh
    push_neg at hh
    have : ∑ t ∈ T, p t * D t ≤ 0 := Finset.sum_nonpos hh
    linarith
  have hstrict : c * (p t0 * D t0) < p t0 * N t0 := by
    obtain ⟨hp, hN, hD⟩ := hnn t0 ht0
    have hp' : 0 < p t0 := lt_of_le_of_ne hp (fun h => by rw [← h, zero_mul] at hpd; exact lt_irrefl 0 hpd)
    have hD' : 0 < D t0 := lt_of_le_of_ne hD (fun h => by rw [← h, mul_zero] at hpd; exact lt_irrefl 0 hpd)
    have := hc t0 ht0 hp' hD'
    nlinarith
  have := Finset.sum_lt_sum hge ⟨t0, ht0, hstrict⟩
  rw [← Finset.mul_sum] at this
  linarith
