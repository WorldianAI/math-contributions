/-
  OpenGoat P vs NP hub - task 8cfa160bece7
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 06:13 (UTC+2)
-/
import Mathlib

theorem OG.S34668c09b043c6d95887beb1fa0a428f : ∀ {V I : Type} [DecidableEq V] (a b : I → V) (w : I → ℝ) (E : Finset I), let A := E.filter (fun i => 0 < w i); let L := (A.image a ∪ A.image b).toList; ∀ D : ℕ, let k : ℕ := 128 * L.length * D^4; 0 < D → 128 * (L.length : ℝ) ≤ (k : ℝ) * (1 / (D : ℝ))^4 ∧ (1 / (D : ℝ))^2 / 8 = 1 / (8 * (D : ℝ)^2) := by
  intro V I _ a b w E A L D k hD
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  constructor
  · apply le_of_eq
    simp only [k]
    push_cast
    field_simp
  · field_simp
