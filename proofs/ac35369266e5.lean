/-
  OpenGoat P vs NP hub - task ac35369266e5
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 03:18 (UTC+2)
-/
import Mathlib

theorem OG.Saa9d649ea83a57c1ba3b135362d6d6e6 : ∀ (I C : Type) (A B : I → C → ZMod 3) (u w : I → ZMod 3) (v z : C → ZMod 3), let X := fun i c => A i c + u i * v c; let Y := fun i c => B i c + w i * z c; (∀ i c, A i c * B i c ≠ 0) → ∀ (t : C) (e : I → Bool), (∀ i c, X i c * Y i c ≠ 0 ↔ e i = true ∧ c = t) → ∀ i j c, e i = false → e j = true → w i = 0 → w j = 0 → c ≠ t → A i t*A j c ≠ A i c*A j t := by
  intro I C A B u w v z
  dsimp only
  intro hAB t e hX i j c hi hj hwi hwj hct
  have hA : ∀ i c, A i c ≠ 0 := fun i c h => hAB i c (by rw [h, zero_mul])
  have hB : ∀ i c, B i c ≠ 0 := fun i c h => hAB i c (by rw [h, mul_zero])
  have hXi : ∀ c, A i c + u i * v c = 0 := by
    intro c'
    by_contra hne
    have := (hX i c').mp (mul_ne_zero hne (by rw [hwi, zero_mul, add_zero]; exact hB i c'))
    rw [hi] at this
    exact Bool.false_ne_true this.1
  have hXjc : A j c + u j * v c = 0 := by
    by_contra hne
    have := (hX j c).mp (mul_ne_zero hne (by rw [hwj, zero_mul, add_zero]; exact hB j c))
    exact hct this.2
  have hXjt : A j t + u j * v t ≠ 0 := by
    intro h0
    have := (hX j t).mpr ⟨hj, rfl⟩
    rw [h0, zero_mul] at this
    exact this rfl
  have e1 : A i t = -(u i * v t) := by linear_combination hXi t
  have e2 : A i c = -(u i * v c) := by linear_combination hXi c
  have e3 : A j c = -(u j * v c) := by linear_combination hXjc
  intro heq
  have key : A i c * (A j t + u j * v t) = 0 := by
    linear_combination (-1 : ZMod 3) * heq + A j c * e1 - u i * v t * e3 + u j * v t * e2
  exact mul_ne_zero (hA i c) hXjt key
