/-
  OpenGoat P vs NP hub - task 936aa5288a77
  Points: 72
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-21 11:02 (UTC+2)
-/
import Mathlib

theorem OG.S4976967b2d91997794a1301215b0a86d : ∀ (v : ℕ) (D E F : Fin v → Fin v → ℕ) (p : Fin v → ℕ), (∀ x, (∑ y, (D x y + E x y)) = ∑ y, (D y x + E y x)) → (∀ x y, E x y ≠ 0 → p y ≤ p x + 1) → (∀ x y, F x y ≤ E x y) → ∀ k : ℕ, (∀ x y, F x y ≠ 0 → p y + k ≤ p x) → (∑ x, ∑ y, D x y * p x) + (k+1)*(∑ x, ∑ y, F x y) = (∑ x, ∑ y, D x y * p y) + (∑ x, ∑ y, E x y) → ∀ x y, F x y ≠ E x y → p y = p x + 1 := by
  intro v D E F p hc hE hFE k hF heq
  have cons : ∑ x, ∑ y, (D x y + E x y) * p x = ∑ x, ∑ y, (D x y + E x y) * p y := by
    calc ∑ x, ∑ y, (D x y + E x y) * p x = ∑ x, p x * ∑ y, (D x y + E x y) := by
            simp [Finset.mul_sum, mul_comm]
      _ = ∑ x, p x * ∑ y, (D y x + E y x) := by simp only [hc]
      _ = ∑ x, ∑ y, (D y x + E y x) * p x := by simp [Finset.mul_sum, mul_comm]
      _ = ∑ x, ∑ y, (D x y + E x y) * p y := Finset.sum_comm
  have consZ := congrArg (Nat.cast : ℕ → ℤ) cons
  push_cast at consZ
  simp only [add_mul, Finset.sum_add_distrib] at consZ
  have heqZ := congrArg (Nat.cast : ℕ → ℤ) heq
  push_cast at heqZ
  have hk : ((k:ℤ) + 1) * ∑ x, ∑ y, (F x y : ℤ) = ∑ x, ∑ y, ((F x y : ℤ) * k + F x y) := by
    simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _; ring
  rw [hk] at heqZ
  set a : Fin v → Fin v → ℤ := fun x y => (F x y : ℤ) * (p x - p y - k) with ha
  set b : Fin v → Fin v → ℤ := fun x y => ((E x y : ℤ) - F x y) * (1 + p x - p y) with hb
  have ann : ∀ x y, 0 ≤ a x y := by
    intro x y
    by_cases h : F x y = 0
    · simp [a, h]
    · have := hF x y h
      apply mul_nonneg (by positivity); omega
  have bnn : ∀ x y, 0 ≤ b x y := by
    intro x y
    have hf := hFE x y
    by_cases h : E x y = 0
    · have : F x y = 0 := by omega
      simp [b, h, this]
    · have := hE x y h
      apply mul_nonneg (by omega); omega
  have expand : ∑ x, ∑ y, (a x y + b x y) = ∑ x, ∑ y, (E x y : ℤ) + ∑ x, ∑ y, (E x y : ℤ) * p x - ∑ x, ∑ y, (E x y : ℤ) * p y - ∑ x, ∑ y, ((F x y : ℤ) * k + F x y) := by
    simp only [a, b, sub_mul, mul_sub, mul_add, add_mul, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hzero : ∑ x, ∑ y, (a x y + b x y) = 0 := by rw [expand]; linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => add_nonneg (ann x y) (bnn x y)))).1 hzero
  intro x y hne
  have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => add_nonneg (ann x y) (bnn x y))).1 (hall x (Finset.mem_univ x)) y (Finset.mem_univ y)
  have hb0 : b x y = 0 := by have := ann x y; have := bnn x y; linarith
  have hf := hFE x y
  have hpos : (0:ℤ) < (E x y : ℤ) - F x y := by
    have : F x y < E x y := lt_of_le_of_ne hf hne
    omega
  simp only [b] at hb0
  rcases mul_eq_zero.1 hb0 with h | h
  · linarith
  · omega
