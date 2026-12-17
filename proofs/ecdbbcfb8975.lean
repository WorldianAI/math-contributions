/-
  OpenGoat P vs NP hub - task ecdbbcfb8975
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 12:56 (UTC+2)
-/
import Mathlib

theorem OG.S647984d870f949db8e0c15e3aea4ce73 : ∀ (n : ℕ) (L : Fin n → Fin n → Fin n) (r₁ r₂ c₁ c₂ : Fin n), r₁ ≠ r₂ → c₁ ≠ c₂ → (∀ r, Function.Bijective (L r)) → (∀ c, Function.Bijective (fun r => L r c)) → L r₁ c₁ = L r₂ c₂ → L r₁ c₂ = L r₂ c₁ → ∃ L2 : Fin n → Fin n → Fin n, L2 ≠ L ∧ (∀ r, Function.Bijective (L2 r)) ∧ (∀ c, Function.Bijective (fun r => L2 r c)) ∧ (∀ r c, (r, c) ≠ (r₁, c₁) → (r, c) ≠ (r₁, c₂) → (r, c) ≠ (r₂, c₁) → (r, c) ≠ (r₂, c₂) → L2 r c = L r c) := by
  intro n L r₁ r₂ c₁ c₂ hrb hcb hr hc h0 h1
  let σ := Equiv.swap r₁ r₂
  let τ := Equiv.swap c₁ c₂
  refine ⟨fun r c => if c = c₁ ∨ c = c₂ then L (σ r) c else L r c, ?_, ?_, ?_, ?_⟩
  · intro heq
    have := congrFun (congrFun heq r₁) c₁
    simp only [true_or, if_true, σ, Equiv.swap_apply_left] at this
    exact hrb ((hc c₁).1 this).symm
  · intro r
    by_cases a1 : r = r₁
    · subst a1
      have e : (fun c => if c = c₁ ∨ c = c₂ then L (σ r) c else L r c) = L r ∘ τ := by
        funext c
        by_cases e1 : c = c₁
        · subst e1
          simp only [true_or, if_true, σ, τ, Equiv.swap_apply_left, Function.comp]
          exact h1.symm
        · by_cases e2 : c = c₂
          · subst e2
            simp only [or_true, if_true, σ, τ, Equiv.swap_apply_left, Equiv.swap_apply_right, Function.comp]
            exact h0.symm
          · simp only [e1, e2, or_self, if_false, τ, Function.comp, Equiv.swap_apply_of_ne_of_ne e1 e2]
      show Function.Bijective (fun c => if c = c₁ ∨ c = c₂ then L (σ r) c else L r c)
      rw [e]
      exact (hr r).comp τ.bijective
    · by_cases a2 : r = r₂
      · subst a2
        have e : (fun c => if c = c₁ ∨ c = c₂ then L (σ r) c else L r c) = L r ∘ τ := by
          funext c
          by_cases e1 : c = c₁
          · subst e1
            simp only [true_or, if_true, σ, τ, Equiv.swap_apply_left, Equiv.swap_apply_right, Function.comp]
            exact h0
          · by_cases e2 : c = c₂
            · subst e2
              simp only [or_true, if_true, σ, τ, Equiv.swap_apply_right, Function.comp]
              exact h1
            · simp only [e1, e2, or_self, if_false, τ, Function.comp, Equiv.swap_apply_of_ne_of_ne e1 e2]
        show Function.Bijective (fun c => if c = c₁ ∨ c = c₂ then L (σ r) c else L r c)
        rw [e]
        exact (hr r).comp τ.bijective
      · have hs : σ r = r := Equiv.swap_apply_of_ne_of_ne a1 a2
        have e : (fun c => if c = c₁ ∨ c = c₂ then L (σ r) c else L r c) = L r := by
          funext c
          rw [hs, ite_self]
        show Function.Bijective (fun c => if c = c₁ ∨ c = c₂ then L (σ r) c else L r c)
        rw [e]
        exact hr r
  · intro c
    by_cases hcc : c = c₁ ∨ c = c₂
    · have e : (fun r => if c = c₁ ∨ c = c₂ then L (σ r) c else L r c) = (fun r => L r c) ∘ σ := by
        funext r
        simp only [if_pos hcc, Function.comp]
      show Function.Bijective (fun r => if c = c₁ ∨ c = c₂ then L (σ r) c else L r c)
      rw [e]
      exact (hc c).comp σ.bijective
    · have e : (fun r => if c = c₁ ∨ c = c₂ then L (σ r) c else L r c) = (fun r => L r c) := by
        funext r
        simp only [if_neg hcc]
      show Function.Bijective (fun r => if c = c₁ ∨ c = c₂ then L (σ r) c else L r c)
      rw [e]
      exact hc c
  · intro r c q1 q2 q3 q4
    show (if c = c₁ ∨ c = c₂ then L (σ r) c else L r c) = L r c
    by_cases hcc : c = c₁ ∨ c = c₂
    · rw [if_pos hcc]
      rcases hcc with rfl | rfl
      · have a1 : r ≠ r₁ := fun h => q1 (by rw [h])
        have a2 : r ≠ r₂ := fun h => q3 (by rw [h])
        rw [show σ r = r from Equiv.swap_apply_of_ne_of_ne a1 a2]
      · have a1 : r ≠ r₁ := fun h => q2 (by rw [h])
        have a2 : r ≠ r₂ := fun h => q4 (by rw [h])
        rw [show σ r = r from Equiv.swap_apply_of_ne_of_ne a1 a2]
    · rw [if_neg hcc]
