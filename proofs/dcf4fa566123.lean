/-
  OpenGoat P vs NP hub - task dcf4fa566123
  Points: 60
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 21:21 (UTC+2)
-/
import Mathlib

theorem OG.S355f672309f7b072a0334a3c58971ea1 : ∀ (R t d : ℕ) (L : Finset (Finset (Fin R))), t*d ≤ R → (∀ x : Finset (Fin R), x ∈ L ↔ x.card = t) → d^t ≤ L.card := by
  intro R t d L htd hL
  have hLeq : L = Finset.powersetCard t Finset.univ := by
    ext x; simp [hL]
  rw [hLeq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have key : ∀ k, k ≤ t → d^k * t.descFactorial k ≤ R.descFactorial k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
      have h2 : d * (t - k) ≤ R - k := by
        rcases Nat.eq_zero_or_pos d with hd0 | hd
        · rw [hd0]; simp
        · have hb : k ≤ d * k := Nat.le_mul_of_pos_left k hd
          have hsum : d*(t-k) + d*k = t*d := by
            rw [← mul_add, Nat.sub_add_cancel (by omega : k ≤ t), mul_comm]
          apply Nat.le_sub_of_add_le
          linarith
      calc d^k * d * ((t - k) * t.descFactorial k) = (d*(t-k)) * (d^k * t.descFactorial k) := by ring
        _ ≤ (R - k) * R.descFactorial k := Nat.mul_le_mul h2 h1
  have h := key t le_rfl
  rw [Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose, mul_comm (d^t)] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.factorial_pos t)
