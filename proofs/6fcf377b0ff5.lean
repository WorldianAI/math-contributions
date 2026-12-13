/-
  OpenGoat P vs NP hub - task 6fcf377b0ff5
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 07:45 (UTC+2)
-/
import Mathlib

theorem OG.Sb97395c25273e05b4dbc2810a1a8c0db : ∀ {V I : Type} [DecidableEq V] (a b : I → V) (w : I → ℝ), let cut := fun (E : Finset I) (c : V → Bool) => ∑ i ∈ E, if c (a i) ≠ c (b i) then w i else 0; let m := fun E : Finset I => ∑ i ∈ E, w i; let δ := fun E p => (m E - cut E p) / m E; let D := fun (E : Finset I) (x : V → ℝ) => ∑ i ∈ E, w i * (x (a i) ^ 2 + x (b i) ^ 2); let Q := fun (E : Finset I) (x : V → ℝ) => ∑ i ∈ E, w i * (x (a i) + x (b i)) ^ 2; ∀ S : Finset I, (∀ i ∈ S, 0 ≤ w i) → ∀ X : Finset I → V → ℝ, (∀ E ⊆ S, 0 < m E → D E (X E) = 1 ∧ ∀ z : V → ℝ, Q E (X E) * D E z ≤ Q E z) → (∀ E ⊆ S, 0 < m E → D E (X E) = 1 ∧ ∀ c : V → Bool, Q E (X E) ≤ 2 * δ E c) := by
  intro V I _ a b w cut m δ D Q S hw X hX E hE hm
  obtain ⟨h1, h2⟩ := hX E hE hm
  refine ⟨h1, fun c => ?_⟩
  let z : V → ℝ := fun v => if c v then (1 : ℝ) else -1
  have hD : D E z = 2 * m E := by
    simp only [D, m, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [z]
    split_ifs <;> ring
  have hQ : Q E z = 4 * (m E - cut E c) := by
    simp only [Q, m, cut, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [z]
    cases c (a i) <;> cases c (b i) <;> simp <;> ring
  have h3 := h2 z
  rw [hD, hQ] at h3
  show Q E (X E) ≤ 2 * ((m E - cut E c) / m E)
  rw [mul_div_assoc', le_div_iff₀ hm]
  linarith
