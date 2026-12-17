/-
  OpenGoat P vs NP hub - task 6cc3d9bdfba5
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 01:22 (UTC+2)
-/
import Mathlib

theorem OG.S7333e774ed7fa2adaaf74e620ffd67e0 : ∀ m a b Z T : ℕ, 3 ≤ m → Z ≤ a*b → a*b ≤ (m^2 / 4)^2 → (m-2)*(a+b) ≤ 2*T → 4*(m-2)*Z ≤ m^2*T := by
  intro m a b Z T hm hZ hab hT
  have hq : 4 * (m^2/4) ≤ m^2 := Nat.mul_div_le _ _
  generalize m^2/4 = q at hab hq
  generalize hk : m - 2 = k at hT
  have key : 2*(a*b) ≤ q*(a+b) := by
    rcases le_total a q with h1 | h1 <;> rcases le_total b q with h2 | h2
    · nlinarith [Nat.mul_le_mul_right b h1, Nat.mul_le_mul_left a h2]
    · nlinarith [Nat.mul_le_mul h1 h2, Nat.mul_le_mul (le_refl a) h2]
    · nlinarith [Nat.mul_le_mul h2 h1, Nat.mul_le_mul (le_refl b) h1]
    · nlinarith [Nat.mul_le_mul h1 h2]
  have s1 : 4*k*Z ≤ 4*k*(a*b) := Nat.mul_le_mul_left _ hZ
  have s2 : 4*k*(a*b) ≤ 2*k*(q*(a+b)) := by nlinarith [Nat.mul_le_mul_left (2*k) key]
  have s3 : 2*k*(q*(a+b)) ≤ m^2*T := by
    have : 4*q*(k*(a+b)) ≤ m^2*(2*T) := Nat.mul_le_mul hq hT
    nlinarith
  exact le_trans s1 (le_trans s2 s3)
