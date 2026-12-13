/-
  OpenGoat P vs NP hub - task c6c7c6886006
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 09:58 (UTC+2)
-/
import Mathlib

theorem OG.Se6c68fb8fc6ad9a0644660e5056759cc : ∀ {V I : Type} [Fintype V] (a b : I → V) (w : I → ℝ) (E : Finset I) (N : ℕ), let B := fun z : V → ℝ => ∑ i ∈ E, w i * (z (a i)^2 + z (b i)^2); let Q := fun z : V → ℝ => ∑ i ∈ E, w i * (z (a i) + z (b i))^2; let C := fun f : V → ℤ => ∀ v, f v ∈ Finset.Icc (-(N : ℤ)) (N : ℤ); let X := fun f : V → ℤ => fun v => (f v : ℝ); ∀ (f : V → ℤ) (h : ℝ), 0 < h → 0 < B (X f) → let y := fun v => X f v * h; 0 < B y ∧ Q y / B y = Q (X f) / B (X f) := by
  intro V I _ a b w E N B Q C X f h hh hB y
  have eB : B y = h^2 * B (X f) := by
    simp only [B, y, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have eQ : Q y = h^2 * Q (X f) := by
    simp only [Q, y, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hh2 : 0 < h^2 := by positivity
  refine ⟨by rw [eB]; positivity, ?_⟩
  rw [eB, eQ, mul_div_mul_left _ _ hh2.ne']
