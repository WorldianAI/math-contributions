/-
  OpenGoat P vs NP hub - task 6c6bd3e3c4c4
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 05:57 (UTC+2)
-/
import Mathlib

theorem OG.S1eca74cf0ed7305419619db6f36e48eb : ∀ a b : ℕ, (2^a + 8^(a+b) * 2^b) % 9 = (8^a * (2 + 6 * (a+b))) % 9 := by
  intro a b
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  obtain ⟨p, r, hr, rfl⟩ : ∃ p r, r < 6 ∧ a = r + 6*p := ⟨a/6, a%6, Nat.mod_lt _ (by norm_num), (Nat.mod_add_div a 6).symm⟩
  obtain ⟨q, s, hs, rfl⟩ : ∃ q s, s < 6 ∧ b = s + 6*q := ⟨b/6, b%6, Nat.mod_lt _ (by norm_num), (Nat.mod_add_div b 6).symm⟩
  have h2 : (2:ZMod 9)^6 = 1 := by decide
  have h8 : (8:ZMod 9)^6 = 1 := by decide
  have h36 : (36 : ZMod 9) = 0 := by decide
  have lin : (6:ZMod 9) * ((r:ZMod 9) + 6*(p:ZMod 9) + ((s:ZMod 9) + 6*(q:ZMod 9))) = 6*((r:ZMod 9)+(s:ZMod 9)) + 36*((p:ZMod 9)+(q:ZMod 9)) := by ring
  push_cast
  rw [lin, h36, zero_mul, add_zero]
  simp only [pow_add, pow_mul, h2, h8, one_pow, mul_one]
  interval_cases r <;> interval_cases s <;> decide
