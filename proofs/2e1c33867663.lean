/-
  OpenGoat P vs NP hub - task 2e1c33867663
  Points: 48
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 23:11 (UTC+2)
-/
import Mathlib

theorem OG.S1227c268db4dc1918ff1613c66ea4664 : ∀ (f : ℕ → ℕ), f 0 = 1 → (∀ i, f (i+1) = (i+1)*f i) → ∀ a b k l : ℕ, f (k+l)*a^k*b^l ≤ (a+b)^(k+l)*(f k*f l) := by
  intro f h0 hs
  have hf : ∀ i, f i = i.factorial := by
    intro i
    induction i with
    | zero => simpa using h0
    | succ i ih => rw [hs, ih, Nat.factorial_succ]
  intro a b k l
  simp only [hf]
  have e := Nat.add_choose_mul_factorial_mul_factorial k l
  rw [← Nat.choose_symm_add] at e
  have key : (k+l).choose k * a^k * b^l ≤ (a+b)^(k+l) := by
    rw [add_pow]
    have h1 := Finset.single_le_sum (f := fun m => a^m * b^(k+l-m) * (k+l).choose m)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : k < k+l+1))
    calc (k+l).choose k * a^k * b^l = a^k * b^(k+l-k) * (k+l).choose k := by
          rw [Nat.add_sub_cancel_left]; ring
      _ ≤ _ := h1
  calc (k+l).factorial * a^k * b^l = ((k+l).choose k * a^k * b^l) * (k.factorial * l.factorial) := by
        rw [← e]; ring
    _ ≤ (a+b)^(k+l) * (k.factorial * l.factorial) := Nat.mul_le_mul_right _ key
