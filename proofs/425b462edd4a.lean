/-
  OpenGoat P vs NP hub - task 425b462edd4a
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 08:14 (UTC+2)
-/
import Mathlib

theorem OG.Se08686b0ccf292118b232178514a9062 : ∀ k p r : ℕ, p ≤ 1 → 2*r+p < 2^k → ∃ a b : ℕ → ℕ, a 0 = 0 ∧ b 0 = 0 ∧ (∀ i < k, (a (i+1) = 2*a i+1 ∧ b (i+1) = 2*b i) ∨ (a (i+1) = 2*a i ∧ b (i+1) = 2*b i+1)) ∧ 2^k-1+p+a k = b k+(2*r+p) ∧ 2^k+p+a k = b k+(2*r+p+1) := by
  intro k p r hp hr
  have hrk : r < 2^k := by omega
  refine ⟨fun i => r / 2^(k-i), fun i => 2^i - 1 - r / 2^(k-i), ?_, ?_, ?_, ?_⟩
  · simp only [Nat.sub_zero]
    exact Nat.div_eq_of_lt hrk
  · simp [Nat.div_eq_of_lt hrk]
  · intro i hi
    beta_reduce
    set q := r / 2^(k-(i+1)) with hq
    have hdiv : r / 2^(k-i) = q / 2 := by
      rw [hq, Nat.div_div_eq_div_mul, ← pow_succ]
      congr 2
      omega
    have hlt : q / 2 < 2^i := by
      rw [← hdiv, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      calc r < 2^k := hrk
        _ = 2^(i + (k-i)) := by congr 1; omega
    have hP : 2^(i+1) = 2 * 2^i := by ring
    rw [hdiv, hP]
    have hm := Nat.div_add_mod q 2
    have hm2 := Nat.mod_lt q (by norm_num : 0 < 2)
    rcases Nat.lt_or_ge (q % 2) 1 with h0 | h1
    · right
      constructor <;> omega
    · left
      constructor <;> omega
  · simp only [Nat.sub_self, pow_zero, Nat.div_one]
    constructor <;> omega
