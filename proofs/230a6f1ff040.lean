/-
  OpenGoat P vs NP hub - task 230a6f1ff040
  Points: 42
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-16 12:22 (UTC+2)
-/
import Mathlib

theorem OG.S9640807def15493a23ed37ef1e7a7f8e : ∀ (M : Fin 21 → Fin 18 → ℤ) (a b c k : Fin 21), let I := fun w : Fin 18 → ℤ ↦ ∀ i, i ≠ a → i ≠ b → i ≠ c → ∑ j, w j * M i j = if i = k then 1 else 0; k ≠ a → k ≠ b → k ≠ c → ∀ f g : Fin 21 → ℤ, f a = g a → f b = g b → f c = g c → f k ≠ g k → (∀ j, ∑ i, f i * M i j = ∑ i, g i * M i j) → ¬ ∃ w, I w := by
  intro M a b c k I hka hkb hkc f g hfa hfb hfc hfk hfg
  rintro ⟨w, hw⟩
  have hcol : ∀ j, ∑ i, (f i - g i) * M i j = 0 := by
    intro j
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hfg j, sub_self]
  have e1 : ∑ i, (f i - g i) * ∑ j, w j * M i j = 0 := by
    calc ∑ i, (f i - g i) * ∑ j, w j * M i j = ∑ i, ∑ j, (f i - g i) * (w j * M i j) := by simp only [Finset.mul_sum]
      _ = ∑ j, ∑ i, (f i - g i) * (w j * M i j) := Finset.sum_comm
      _ = ∑ j, w j * ∑ i, (f i - g i) * M i j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = 0 := by simp [hcol]
  have e2 : ∑ i, (f i - g i) * ∑ j, w j * M i j = f k - g k := by
    rw [Finset.sum_eq_single k]
    · rw [hw k hka hkb hkc, if_pos rfl, mul_one]
    · intro i _ hik
      by_cases h1 : i = a
      · rw [h1, hfa, sub_self, zero_mul]
      · by_cases h2 : i = b
        · rw [h2, hfb, sub_self, zero_mul]
        · by_cases h3 : i = c
          · rw [h3, hfc, sub_self, zero_mul]
          · rw [hw i h1 h2 h3, if_neg hik, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ k) h
  exact hfk (sub_eq_zero.1 (e2 ▸ e1))
