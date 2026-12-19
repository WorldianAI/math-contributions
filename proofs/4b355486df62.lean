/-
  OpenGoat P vs NP hub - task 4b355486df62
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-18 19:45 (UTC+2)
-/
import Mathlib

theorem OG.Sa3d7761a4eeafe4590c0501256e58fb5 : ∀ (n : ℕ) (d : ℕ → ℝ) (B : ℝ), 1 ≤ B → (∀ i, i < n → 0 ≤ d i ∧ d i ≤ B ^ (i + 1)) → ∏ i ∈ Finset.range n, d i ≤ B ^ (n * (n + 1) / 2) := by
  intro n d B hB hd
  have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, (i + 1) = n * (n + 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
      have e : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
      rw [e]
      omega
  calc ∏ i ∈ Finset.range n, d i ≤ ∏ i ∈ Finset.range n, B ^ (i + 1) := by
        refine Finset.prod_le_prod₀ (fun i hi => (hd i (Finset.mem_range.1 hi)).1) (fun i hi => (hd i (Finset.mem_range.1 hi)).2)
    _ = B ^ (∑ i ∈ Finset.range n, (i + 1)) := Finset.prod_pow_eq_pow_sum _ _ _
    _ = B ^ (n * (n + 1) / 2) := by rw [hsum]
