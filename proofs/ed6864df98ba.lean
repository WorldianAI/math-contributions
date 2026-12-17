/-
  OpenGoat P vs NP hub - task ed6864df98ba
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 12:27 (UTC+2)
-/
import Mathlib

theorem OG.S1077da7755a47934bf979f937997b3bf : ∀ (k : ℕ) (a b c : Fin k → ℚ) (r s : ℚ), 0 ≤ r → 0 ≤ s → (Finset.univ : Finset (Fin k)).sum (fun d => (b d - a d) ^ 2) = r ^ 2 → (Finset.univ : Finset (Fin k)).sum (fun d => (c d - b d) ^ 2) = s ^ 2 → (Finset.univ : Finset (Fin k)).sum (fun d => (c d - a d) ^ 2) = (r + s) ^ 2 → ∀ d : Fin k, s * (b d - a d) = r * (c d - b d) := by
  intro k a b c r s hr hs h1 h2 h3 d
  have e1 : (Finset.univ : Finset (Fin k)).sum (fun d => (c d - a d) ^ 2) = (Finset.univ : Finset (Fin k)).sum (fun d => (b d - a d) ^ 2) + 2 * (Finset.univ : Finset (Fin k)).sum (fun d => (b d - a d) * (c d - b d)) + (Finset.univ : Finset (Fin k)).sum (fun d => (c d - b d) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _; ring
  have huv : (Finset.univ : Finset (Fin k)).sum (fun d => (b d - a d) * (c d - b d)) = r * s := by
    linear_combination (-(1/2):ℚ) * e1 + (1/2) * h3 - (1/2) * h1 - (1/2) * h2
  have e2 : (Finset.univ : Finset (Fin k)).sum (fun d => (s * (b d - a d) - r * (c d - b d)) ^ 2) = s ^ 2 * (Finset.univ : Finset (Fin k)).sum (fun d => (b d - a d) ^ 2) - 2 * r * s * (Finset.univ : Finset (Fin k)).sum (fun d => (b d - a d) * (c d - b d)) + r ^ 2 * (Finset.univ : Finset (Fin k)).sum (fun d => (c d - b d) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _; ring
  have hz : (Finset.univ : Finset (Fin k)).sum (fun d => (s * (b d - a d) - r * (c d - b d)) ^ 2) = 0 := by
    rw [e2, h1, h2, huv]; ring
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg (s * (b x - a x) - r * (c x - b x)))).1 hz d (Finset.mem_univ _)
  have h00 : s * (b d - a d) - r * (c d - b d) = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
  linarith
