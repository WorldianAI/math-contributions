/-
  OpenGoat P vs NP hub - task 9ddc6472e420
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 06:41 (UTC+2)
-/
import Mathlib

theorem OG.Sc47461eea23d77e07c60a026e3d13f4e : ∀ (e : ℚ) (M : Fin 3 → Fin 3 → ℚ) (x y z : ℚ), 0 ≤ e → e < 1/3 → (∀ i j, 0 ≤ M i j ∧ M i j ≤ 1 ∧ (j ≤ i → 1-e ≤ M i j) ∧ (i < j → M i j ≤ e)) → (∀ i, M i 0*x + M i 1*y + M i 2*z = 0) → (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → x*y < 0 ∧ y*z < 0 := by
  intro e M x y z he he3 hM hrow hnz
  have hc : 0 < (1-e)^2 - e := by nlinarith
  have h1e : 0 ≤ 1 - e := by linarith
  -- L1: rows 1 and 2, x,y ≥ 0 forces zero
  have L1 : ∀ d f g h k l x y z : ℚ, 1-e ≤ d → 1-e ≤ f → 0 ≤ g → g ≤ e → 1-e ≤ h → h ≤ 1 → 1-e ≤ k → k ≤ 1 → 1-e ≤ l → l ≤ 1 →
      d*x+f*y+g*z = 0 → h*x+k*y+l*z = 0 → 0 ≤ x → 0 ≤ y → x = 0 ∧ y = 0 ∧ z = 0 := by
    intro d f g h k l x y z hd hf hg0 hg hh hh1 hk hk1 hl hl1 r1 r2 hx hy
    rcases le_or_gt 0 z with hz | hz
    · have a1 : h*x = 0 := by nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ h) hx, mul_nonneg (by linarith : (0:ℚ) ≤ k) hy, mul_nonneg (by linarith : (0:ℚ) ≤ l) hz]
      have a2 : k*y = 0 := by nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ h) hx, mul_nonneg (by linarith : (0:ℚ) ≤ k) hy, mul_nonneg (by linarith : (0:ℚ) ≤ l) hz]
      have a3 : l*z = 0 := by nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ h) hx, mul_nonneg (by linarith : (0:ℚ) ≤ k) hy, mul_nonneg (by linarith : (0:ℚ) ≤ l) hz]
      exact ⟨(mul_eq_zero.mp a1).resolve_left (by linarith), (mul_eq_zero.mp a2).resolve_left (by linarith), (mul_eq_zero.mp a3).resolve_left (by linarith)⟩
    · exfalso
      have nz : 0 ≤ -z := by linarith
      have A : (1-e)*(x+y) ≤ e*(-z) := by
        nlinarith [mul_le_mul_of_nonneg_right hd hx, mul_le_mul_of_nonneg_right hf hy, mul_le_mul_of_nonneg_right hg nz]
      have B : (1-e)*(-z) ≤ x+y := by
        nlinarith [mul_le_mul_of_nonneg_right hl nz, mul_le_mul_of_nonneg_right hh1 hx, mul_le_mul_of_nonneg_right hk1 hy]
      nlinarith [mul_le_mul_of_nonneg_left B h1e, mul_pos hc (show (0:ℚ) < -z by linarith)]
  -- L2: rows 0 and 2, y,z ≥ 0 forces zero
  have L2 : ∀ a b c h k l x y z : ℚ, 1-e ≤ a → 0 ≤ b → b ≤ e → 0 ≤ c → c ≤ e → 1-e ≤ h → h ≤ 1 → 1-e ≤ k → k ≤ 1 → 1-e ≤ l → l ≤ 1 →
      a*x+b*y+c*z = 0 → h*x+k*y+l*z = 0 → 0 ≤ y → 0 ≤ z → x = 0 ∧ y = 0 ∧ z = 0 := by
    intro a b c h k l x y z ha hb0 hb hc0 hc' hh hh1 hk hk1 hl hl1 r0 r2 hy hz
    rcases le_or_gt 0 x with hx | hx
    · have a1 : h*x = 0 := by nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ h) hx, mul_nonneg (by linarith : (0:ℚ) ≤ k) hy, mul_nonneg (by linarith : (0:ℚ) ≤ l) hz]
      have a2 : k*y = 0 := by nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ h) hx, mul_nonneg (by linarith : (0:ℚ) ≤ k) hy, mul_nonneg (by linarith : (0:ℚ) ≤ l) hz]
      have a3 : l*z = 0 := by nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ h) hx, mul_nonneg (by linarith : (0:ℚ) ≤ k) hy, mul_nonneg (by linarith : (0:ℚ) ≤ l) hz]
      exact ⟨(mul_eq_zero.mp a1).resolve_left (by linarith), (mul_eq_zero.mp a2).resolve_left (by linarith), (mul_eq_zero.mp a3).resolve_left (by linarith)⟩
    · exfalso
      have nx : 0 ≤ -x := by linarith
      have A : (1-e)*(-x) ≤ e*(y+z) := by
        nlinarith [mul_le_mul_of_nonneg_right ha nx, mul_le_mul_of_nonneg_right hb hy, mul_le_mul_of_nonneg_right hc' hz]
      have B : (1-e)*(y+z) ≤ -x := by
        nlinarith [mul_le_mul_of_nonneg_right hk hy, mul_le_mul_of_nonneg_right hl hz, mul_le_mul_of_nonneg_right hh1 nx]
      have C : ((1-e)^2 - e)*(y+z) ≤ 0 := by nlinarith [mul_le_mul_of_nonneg_left B h1e]
      have hs : y + z ≤ 0 := by
        by_contra hs; push_neg at hs; nlinarith [mul_pos hc hs]
      nlinarith [mul_pos (show (0:ℚ) < 1-e by linarith) (show (0:ℚ) < -x by linarith)]
  have r0 := hrow 0
  have r1 := hrow 1
  have r2 := hrow 2
  have m00 := (hM 0 0).2.2.1 (by decide)
  have m01 := (hM 0 1).2.2.2 (by decide)
  have m02 := (hM 0 2).2.2.2 (by decide)
  have m10 := (hM 1 0).2.2.1 (by decide)
  have m11 := (hM 1 1).2.2.1 (by decide)
  have m12 := (hM 1 2).2.2.2 (by decide)
  have m20 := (hM 2 0).2.2.1 (by decide)
  have m21 := (hM 2 1).2.2.1 (by decide)
  have m22 := (hM 2 2).2.2.1 (by decide)
  have p01 := (hM 0 1).1
  have p02 := (hM 0 2).1
  have p12 := (hM 1 2).1
  have u20 := (hM 2 0).2.1
  have u21 := (hM 2 1).2.1
  have u22 := (hM 2 2).2.1
  have allz : ¬ (x = 0 ∧ y = 0 ∧ z = 0) := by
    rintro ⟨rfl, rfl, rfl⟩; rcases hnz with h | h | h <;> exact h rfl
  have L1' : ∀ x y z : ℚ, M 1 0*x + M 1 1*y + M 1 2*z = 0 → M 2 0*x + M 2 1*y + M 2 2*z = 0 → 0 ≤ x → 0 ≤ y → x = 0 ∧ y = 0 ∧ z = 0 :=
    fun x y z a b => L1 _ _ _ _ _ _ x y z m10 m11 p12 m12 m20 u20 m21 u21 m22 u22 a b
  have L2' : ∀ x y z : ℚ, M 0 0*x + M 0 1*y + M 0 2*z = 0 → M 2 0*x + M 2 1*y + M 2 2*z = 0 → 0 ≤ y → 0 ≤ z → x = 0 ∧ y = 0 ∧ z = 0 :=
    fun x y z a b => L2 _ _ _ _ _ _ x y z m00 p01 m01 p02 m02 m20 u20 m21 u21 m22 u22 a b
  have neg1 : M 1 0*(-x) + M 1 1*(-y) + M 1 2*(-z) = 0 := by linear_combination -r1
  have neg2 : M 2 0*(-x) + M 2 1*(-y) + M 2 2*(-z) = 0 := by linear_combination -r2
  have neg0 : M 0 0*(-x) + M 0 1*(-y) + M 0 2*(-z) = 0 := by linear_combination -r0
  have allz' : ¬ (-x = 0 ∧ -y = 0 ∧ -z = 0) := fun ⟨a, b, c⟩ => allz ⟨neg_eq_zero.mp a, neg_eq_zero.mp b, neg_eq_zero.mp c⟩
  constructor
  · by_contra H; push_neg at H
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · exact allz (L1' x y z r1 r2 hx hy)
    · rcases mul_eq_zero.mp (le_antisymm (mul_nonpos_of_nonneg_of_nonpos hx hy) H) with h0 | h0
      · exact allz' (L1' (-x) (-y) (-z) neg1 neg2 (neg_nonneg.mpr h0.le) (neg_nonneg.mpr hy))
      · exact allz (L1' x y z r1 r2 hx h0.ge)
    · rcases mul_eq_zero.mp (le_antisymm (mul_nonpos_of_nonpos_of_nonneg hx hy) H) with h0 | h0
      · exact allz (L1' x y z r1 r2 h0.ge hy)
      · exact allz' (L1' (-x) (-y) (-z) neg1 neg2 (neg_nonneg.mpr hx) (neg_nonneg.mpr h0.le))
    · exact allz' (L1' (-x) (-y) (-z) neg1 neg2 (neg_nonneg.mpr hx) (neg_nonneg.mpr hy))
  · by_contra H; push_neg at H
    rcases le_total 0 y with hy | hy <;> rcases le_total 0 z with hz | hz
    · exact allz (L2' x y z r0 r2 hy hz)
    · rcases mul_eq_zero.mp (le_antisymm (mul_nonpos_of_nonneg_of_nonpos hy hz) H) with h0 | h0
      · exact allz' (L2' (-x) (-y) (-z) neg0 neg2 (neg_nonneg.mpr h0.le) (neg_nonneg.mpr hz))
      · exact allz (L2' x y z r0 r2 hy h0.ge)
    · rcases mul_eq_zero.mp (le_antisymm (mul_nonpos_of_nonpos_of_nonneg hy hz) H) with h0 | h0
      · exact allz (L2' x y z r0 r2 h0.ge hz)
      · exact allz' (L2' (-x) (-y) (-z) neg0 neg2 (neg_nonneg.mpr hy) (neg_nonneg.mpr h0.le))
    · exact allz' (L2' (-x) (-y) (-z) neg0 neg2 (neg_nonneg.mpr hy) (neg_nonneg.mpr hz))
