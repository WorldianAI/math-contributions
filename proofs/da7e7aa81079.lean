/-
  OpenGoat P vs NP hub - task da7e7aa81079
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 12:55 (UTC+2)
-/
import Mathlib

theorem OGkrt_L1 (b c : ℕ) : ∀ k : ℕ, (b + c) ^ (k + 1) ≤ b ^ (k + 1) + (k + 1) * c * (b + c) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : b ^ (k + 1) ≤ (b + c) ^ (k + 1) := Nat.pow_le_pow_left (Nat.le_add_right b c) _
    calc (b + c) ^ (k + 1 + 1) = (b + c) * (b + c) ^ (k + 1) := by ring
      _ ≤ (b + c) * (b ^ (k + 1) + (k + 1) * c * (b + c) ^ k) := Nat.mul_le_mul_left _ ih
      _ = b ^ (k + 1 + 1) + c * b ^ (k + 1) + (k + 1) * c * (b + c) ^ (k + 1) := by ring
      _ ≤ b ^ (k + 1 + 1) + c * (b + c) ^ (k + 1) + (k + 1) * c * (b + c) ^ (k + 1) := by
          have := Nat.mul_le_mul_left c h1; omega
      _ = b ^ (k + 1 + 1) + (k + 1 + 1) * c * (b + c) ^ (k + 1) := by ring

theorem OGkrt_L2 (b c : ℕ) : ∀ n : ℕ, b ^ n * (b + c + n * c) ≤ (b + c) ^ (n + 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    calc b ^ (n + 1) * (b + c + (n + 1) * c) = b * (b ^ n * (b + c + n * c)) + c * (b ^ (n+1)) := by ring
      _ ≤ b * (b + c) ^ (n + 1) + c * (b + c) ^ (n + 1) := by
          have h1 : b ^ (n + 1) ≤ (b + c) ^ (n + 1) := Nat.pow_le_pow_left (Nat.le_add_right b c) _
          exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.mul_le_mul_left _ h1)
      _ = (b + c) ^ (n + 1 + 1) := by ring

theorem OG.Sefffc21f302026db85fe4f8d1ddb2057 : ∀ (k m D A : ℕ), A ≤ D → D ^ (k * m) ≤ (D ^ m - (D - A) ^ m) ^ k + k * (D - A) ^ m * D ^ ((k - 1) * m) ∧ (D - A) ^ m * (D + m * A) ≤ D ^ (m + 1) := by
  intro k m D A hAD
  obtain ⟨B, rfl⟩ : ∃ B, D = A + B := ⟨D - A, by omega⟩
  have hB : A + B - A = B := by omega
  rw [hB]
  refine ⟨?_, ?_⟩
  · have hY : B ^ m ≤ (A + B) ^ m := Nat.pow_le_pow_left (Nat.le_add_left B A) _
    rcases k with _ | k
    · simp
    · have := OGkrt_L1 ((A + B) ^ m - B ^ m) (B ^ m) k
      rw [Nat.sub_add_cancel hY] at this
      have e1 : (A + B) ^ ((k + 1) * m) = ((A + B) ^ m) ^ (k + 1) := by rw [← pow_mul, mul_comm]
      have e2 : (A + B) ^ ((k + 1 - 1) * m) = ((A + B) ^ m) ^ k := by
        rw [Nat.add_sub_cancel, ← pow_mul, mul_comm]
      rw [e1, e2]; push_cast; linarith
  · have := OGkrt_L2 B A m
    calc B ^ m * (A + B + m * A) = B ^ m * (B + A + m * A) := by ring
      _ ≤ (B + A) ^ (m + 1) := this
      _ = (A + B) ^ (m + 1) := by ring
