/-
  OpenGoat P vs NP hub - task ff6c8f9836ac
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 07:34 (UTC+2)
-/
import Mathlib

theorem OG.S0d5d137cb126431d8357f2436e16e97f : ∀ (V I : Type) (E : Finset I) (a b : I → V) (w : I → ℝ) (x : V → ℝ), let s := fun (t : ℝ) (v : V) => decide (t ≤ x v ^ 2); let c := fun (t : ℝ) (d : V → Bool) (v : V) => if s t v then decide (0 ≤ x v) else d v; let R := fun (t : ℝ) => E.filter (fun i => s t (a i) = false ∧ s t (b i) = false); let C := fun (F : Finset I) (d : V → Bool) => ∑ i ∈ F, if d (a i) ≠ d (b i) then w i else 0; let flip := fun (t : ℝ) (d : V → Bool) (v : V) => Bool.xor (c t d v) (s t v); ∀ (t : ℝ) (d : V → Bool), C (R t) (c t d) = C (R t) d ∧ C (R t) (flip t d) = C (R t) d := by
  intro V I E a b w x s c R C flip t d
  have key : ∀ (e : V → Bool), (∀ i ∈ R t, e (a i) = d (a i) ∧ e (b i) = d (b i)) → C (R t) e = C (R t) d := by
    intro e he
    exact Finset.sum_congr rfl (fun i hi => by rw [(he i hi).1, (he i hi).2])
  have hs : ∀ i ∈ R t, s t (a i) = false ∧ s t (b i) = false := fun i hi => (Finset.mem_filter.mp hi).2
  constructor
  · apply key
    intro i hi
    obtain ⟨h1, h2⟩ := hs i hi
    constructor <;> simp only [c, h1, h2, Bool.false_eq_true, if_false]
  · apply key
    intro i hi
    obtain ⟨h1, h2⟩ := hs i hi
    constructor <;> simp only [flip, c, h1, h2, Bool.false_eq_true, if_false, Bool.xor_false]
