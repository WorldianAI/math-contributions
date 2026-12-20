/-
  OpenGoat P vs NP hub - task d7371e44e656
  Points: 42
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-20 01:45 (UTC+2)
-/
import Mathlib

theorem OG.S772ea6c335cacf54f2928154bc923bbf : ∀ (n w : ℕ) (z : ℕ → ℤ) (k : ℤ), let d := 2 * (w + 2); let B := fun (j : ℕ) ↦ (2 : ℤ)^j; let P := fun (m : ℕ) ↦ (∑ i ∈ Finset.range m, z i * B (d*i)) * B w + k; 0 ≤ k → k < B w → (∀ i, i < n → 0 ≤ z i ∧ z i < B d) → ∀ j : ℕ, j < n → ∃ a b : ℤ, 0 ≤ a ∧ a < B (d*j+w) ∧ P n = a + (z j + b * B d) * B (d*j+w) := by
  intro n w z k d B P hk0 hk1 hz
  have hS : ∀ m, m ≤ n → 0 ≤ ∑ i ∈ Finset.range m, z i * B (d*i) ∧ ∑ i ∈ Finset.range m, z i * B (d*i) < B (d*m) := by
    intro m
    induction m with
    | zero => intro _; simp [B]
    | succ m ih =>
      intro hm
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨z0, z1⟩ := hz m (by omega)
      rw [Finset.sum_range_succ]
      have e : B (d*(m+1)) = B (d*m) * B d := by
        show (2:ℤ) ^ (d*(m+1)) = 2 ^ (d*m) * 2 ^ d
        rw [← pow_add]; ring_nf
      have hpos : (0:ℤ) < B (d*m) := by show (0:ℤ) < 2 ^ (d*m); positivity
      constructor
      · nlinarith [mul_nonneg z0 hpos.le]
      · rw [e]; nlinarith [mul_le_mul_of_nonneg_right (show z m ≤ B d - 1 by omega) hpos.le]
  have hBw : (0:ℤ) < B w := by show (0:ℤ) < 2 ^ w; positivity
  intro j hj
  obtain ⟨s0, s1⟩ := hS j hj.le
  have e : B (d*j+w) = B (d*j) * B w := by show (2:ℤ) ^ (d*j+w) = 2 ^ (d*j) * 2 ^ w; rw [pow_add]
  obtain ⟨r, hr⟩ : ∃ r, n = j + 1 + r := ⟨n - j - 1, by omega⟩
  refine ⟨(∑ i ∈ Finset.range j, z i * B (d*i)) * B w + k, ∑ i ∈ Finset.range r, z (j+1+i) * B (d*i), ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg s0 hBw.le]
  · rw [e]; nlinarith [mul_le_mul_of_nonneg_right (show ∑ i ∈ Finset.range j, z i * B (d*i) ≤ B (d*j) - 1 by omega) hBw.le]
  · have e2 : ∑ i ∈ Finset.range r, z (j+1+i) * B (d*(j+1+i)) = B (d*j) * B d * ∑ i ∈ Finset.range r, z (j+1+i) * B (d*i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      show z (j+1+i) * (2:ℤ) ^ (d*(j+1+i)) = 2 ^ (d*j) * 2 ^ d * (z (j+1+i) * 2 ^ (d*i))
      rw [show d*(j+1+i) = d*j + d + d*i by ring, pow_add, pow_add]; ring
    show (∑ i ∈ Finset.range n, z i * B (d*i)) * B w + k = _
    rw [hr, Finset.sum_range_add, Finset.sum_range_succ, e2, e]
    ring
