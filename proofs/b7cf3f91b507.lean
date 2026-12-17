/-
  OpenGoat P vs NP hub - task b7cf3f91b507
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 05:29 (UTC+2)
-/
import Mathlib

theorem OG.S26a8952c1aff597df6a764282ae075ac : ∀ (n m : ℕ) (q : Fin n → List Bool) (s : ℕ → ℕ) (P : ℕ → ℕ → (List Bool → Bool) → Prop) (C : Finset (Fin n → Bool)) (B : ℕ → ℕ → Finset (Fin n → Bool)), (∀ i j, q i = q j → i = j) → (∀ a < m, ∀ k < m, s a ≤ k → ∀ X : List Bool → Bool, ¬ P a k X → (fun i => X (q i)) ∈ B a k) → (∃ x ∈ C, ∀ a < m, ∀ k < m, s a ≤ k → x ∉ B a k) → ∃ X : List Bool → Bool, (fun i => X (q i)) ∈ C ∧ ∀ a < m, ∀ k < m, s a ≤ k → P a k X := by
  intro n m q s P C B hq hB ⟨x, hxC, hx⟩
  classical
  let X : List Bool → Bool := fun l => if h : ∃ i, q i = l then x h.choose else false
  have hX : (fun i => X (q i)) = x := by
    funext i
    have hex : ∃ j, q j = q i := ⟨i, rfl⟩
    simp only [X, dif_pos hex]
    rw [hq _ _ hex.choose_spec]
  refine ⟨X, by rw [hX]; exact hxC, fun a ha k hk hsk => ?_⟩
  by_contra hP
  have := hB a ha k hk hsk X hP
  rw [hX] at this
  exact hx a ha k hk hsk this
