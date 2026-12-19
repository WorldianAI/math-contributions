/-
  OpenGoat P vs NP hub - task d2e07ad580d9
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-18 19:05 (UTC+2)
-/
import Mathlib

theorem OG.Sa99608241e04b8dd819d1ea3e684a3f6 : ∀ (m : ℕ) (a : Fin m → Fin m → Bool), (∀ x y : Fin m, a x y = a y x) → (∀ x : Fin m, a x x = false) → (¬ ∃ f : Fin 5 → Fin m, Function.Injective f ∧ ∀ i j : Fin 5, (a (f i) (f j) = true ↔ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1))) → ∀ (p : Fin 4 → Fin m), Function.Injective p → (∀ i j : Fin 4, (a (p i) (p j) = true ↔ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1))) → ∀ u : Fin m, a u (p 0) = true → a u (p 1) = true ∨ a u (p 2) = true ∨ a u (p 3) = true := by
  intro m a hs hd hno p pinj hp u hu
  by_contra hc
  simp only [not_or, Bool.not_eq_true] at hc
  obtain ⟨h1, h2, h3⟩ := hc
  have T : ∀ i j : Fin 4, (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) → a (p i) (p j) = true := fun i j h => (hp i j).2 h
  have F : ∀ i j : Fin 4, ¬ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) → a (p i) (p j) = false :=
    fun i j h => Bool.eq_false_iff.2 (fun e => h ((hp i j).1 e))
  have t01 := T 0 1 (by decide); have t10 := T 1 0 (by decide); have t12 := T 1 2 (by decide)
  have t21 := T 2 1 (by decide); have t23 := T 2 3 (by decide); have t32 := T 3 2 (by decide)
  have f02 := F 0 2 (by decide); have f20 := F 2 0 (by decide); have f03 := F 0 3 (by decide)
  have f30 := F 3 0 (by decide); have f13 := F 1 3 (by decide); have f31 := F 3 1 (by decide)
  have d0 := hd (p 0); have d1 := hd (p 1); have d2 := hd (p 2); have d3 := hd (p 3); have du := hd u
  have hu' : a (p 0) u = true := (hs _ _).trans hu
  have h1' : a (p 1) u = false := (hs _ _).trans h1
  have h2' : a (p 2) u = false := (hs _ _).trans h2
  have h3' : a (p 3) u = false := (hs _ _).trans h3
  have n0 : u ≠ p 0 := fun e => by rw [e, d0] at hu; exact Bool.false_ne_true hu
  have n1 : u ≠ p 1 := fun e => by rw [e, t12] at h2; simp at h2
  have n2 : u ≠ p 2 := fun e => by rw [e, f20] at hu; exact Bool.false_ne_true hu
  have n3 : u ≠ p 3 := fun e => by rw [e, f30] at hu; exact Bool.false_ne_true hu
  refine hno ⟨![u, p 0, p 1, p 2, p 3], fun i j e => ?_, fun i j => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp at e <;>
      first | rfl | exact absurd (pinj e) (by decide) | exact absurd e n0 | exact absurd e n1 | exact absurd e n2 | exact absurd e n3 | exact absurd e.symm n0 | exact absurd e.symm n1 | exact absurd e.symm n2 | exact absurd e.symm n3
  · fin_cases i <;> fin_cases j <;> simp [t01, t10, t12, t21, t23, t32, f02, f20, f03, f30, f13, f31, d0, d1, d2, d3, du, hu, hu', h1, h2, h3, h1', h2', h3']
