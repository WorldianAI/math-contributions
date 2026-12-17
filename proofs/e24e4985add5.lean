/-
  OpenGoat P vs NP hub - task e24e4985add5
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 23:22 (UTC+2)
-/
import Mathlib

theorem OG.S5cf8f6b0a09f3b28e696a1b16ca59fcf : ∀ (f : ℕ → ℕ), f 0 = 1 → (∀ i, f (i+1) = (i+1)*f i) → ∀ n k H W : ℕ, k ≤ n → H*(f k*f (n-k)) ≤ W*f n → H*(f (n/2)*f (n-n/2)) ≤ W*f n := by
  intro f h0 hs
  have hf : ∀ i, f i = i.factorial := by
    intro i
    induction i with
    | zero => simpa using h0
    | succ i ih => rw [hs, ih, Nat.factorial_succ]
  intro n k H W hk h
  simp only [hf] at h ⊢
  have e1 : n.choose k * (k.factorial * (n-k).factorial) = n.factorial := by
    rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hk
  have e2 : n.choose (n/2) * ((n/2).factorial * (n-n/2).factorial) = n.factorial := by
    rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial (Nat.div_le_self n 2)
  have hc : n.choose k ≤ n.choose (n/2) := Nat.choose_le_middle k n
  have hle : (n/2).factorial * (n-n/2).factorial ≤ k.factorial * (n-k).factorial := by
    by_contra hlt
    push_neg at hlt
    have a1 : n.choose (n/2) * (k.factorial * (n-k).factorial) < n.choose (n/2) * ((n/2).factorial * (n-n/2).factorial) :=
      Nat.mul_lt_mul_of_pos_left hlt (Nat.choose_pos (Nat.div_le_self n 2))
    have a2 : n.choose k * (k.factorial * (n-k).factorial) ≤ n.choose (n/2) * (k.factorial * (n-k).factorial) :=
      Nat.mul_le_mul_right _ hc
    omega
  calc H * ((n/2).factorial * (n-n/2).factorial) ≤ H * (k.factorial * (n-k).factorial) := Nat.mul_le_mul_left _ hle
    _ ≤ W * n.factorial := h
