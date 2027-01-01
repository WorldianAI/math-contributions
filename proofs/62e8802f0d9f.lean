/-
  OpenGoat P vs NP hub - task 62e8802f0d9f
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-21 08:33 (UTC+2)
-/
import Mathlib

theorem OG.S28fb450ffce7e31f9fba59421e1c24da : ∀ Q : Finset (ℚ × ℚ), let J := fun (l : ℝ × ℝ × ℝ) (q : ℚ × ℚ) ↦ l.1*(q.1 : ℝ) + l.2.1*(q.2 : ℝ) = l.2.2; let A := fun z : (ℚ × ℚ) × (ℚ × ℚ) ↦ if z.1 = z.2 then ((1 : ℝ), (0 : ℝ), (z.1.1 : ℝ)) else ((↑z.1.2 - ↑z.2.2 : ℝ), (↑z.2.1 - ↑z.1.1 : ℝ), (↑z.2.1 * ↑z.1.2 - ↑z.1.1 * ↑z.2.2 : ℝ)); ∀ l : ℝ × ℝ × ℝ, (l.1 ≠ 0 ∨ l.2.1 ≠ 0) → (∃ x ∈ Q, J l x) → ∃ z ∈ Q ×ˢ Q, ∀ x ∈ Q, J l x → J (A z) x := by
  intro Q J A l hl ⟨p, hpQ, hp⟩
  obtain ⟨l1, l2, c⟩ := l
  by_cases hex : ∃ q ∈ Q, J (l1, l2, c) q ∧ q ≠ p
  · obtain ⟨q, hqQ, hq, hqp⟩ := hex
    refine ⟨(p, q), Finset.mem_product.2 ⟨hpQ, hqQ⟩, fun x _ hx => ?_⟩
    have hne : p ≠ q := fun h => hqp h.symm
    simp only [A, J, if_neg hne] at hp hq hx ⊢
    rcases hl with h1 | h2
    · apply mul_left_cancel₀ h1
      linear_combination ((p.2:ℝ) - q.2) * hx + ((x.2:ℝ) - p.2) * hq + ((q.2:ℝ) - x.2) * hp
    · apply mul_left_cancel₀ h2
      linear_combination (-1:ℝ) * (((p.1:ℝ) - q.1) * hx + ((x.1:ℝ) - p.1) * hq + ((q.1:ℝ) - x.1) * hp)
  · refine ⟨(p, p), Finset.mem_product.2 ⟨hpQ, hpQ⟩, fun x hxQ hx => ?_⟩
    have : x = p := by
      by_contra hxp
      exact hex ⟨x, hxQ, hx, hxp⟩
    subst this
    simp [A, J]
