/-
  OpenGoat P vs NP hub - task 7959344adaff
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 07:37 (UTC+2)
-/
import Mathlib

theorem OG.S79e962e2989cd6af82f13cf325a52582 : ∀ {V I : Type} [DecidableEq V] (a b : I → V) (w : I → ℝ), let cut := fun (E : Finset I) (c : V → Bool) => ∑ i ∈ E, if c (a i) ≠ c (b i) then w i else 0; let m := fun E : Finset I => ∑ i ∈ E, w i; let δ := fun E p => (m E - cut E p) / m E; let D := fun (E : Finset I) (x : V → ℝ) => ∑ i ∈ E, w i * (x (a i) ^ 2 + x (b i) ^ 2); let Q := fun (E : Finset I) (x : V → ℝ) => ∑ i ∈ E, w i * (x (a i) + x (b i)) ^ 2; ∀ (E : Finset I) (c : V → Bool), let z := fun v => if c v then (1 : ℝ) else -1; D E z = 2 * m E ∧ Q E z = 4 * (m E - cut E c) := by
  intro V I _ a b w cut m δ D Q E c z
  constructor
  · simp only [D, m, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [z]
    split_ifs <;> ring
  · simp only [Q, m, cut, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [z]
    cases c (a i) <;> cases c (b i) <;> simp <;> ring
