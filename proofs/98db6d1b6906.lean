/-
  OpenGoat P vs NP hub - task 98db6d1b6906
  Points: 42
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 04:09 (UTC+2)
-/
import Mathlib

theorem OG.Saf7bef85a3de478a254b63df53bb1808 : ∀ (f : ℕ → ℕ → ℤ), (∀ i j, f i j = 0 → f (i+1) j = 0 → f (i+2) j = 0 → f (i+3) j = 0 → f (i+4) j = 0) → (∀ i j, f i j = 0 → f i (j+1) = 0 → f i (j+2) = 0 → f i (j+3) = 0 → f i (j+4) = 0) → (∀ i j, 1 ≤ i → i ≤ 4 → 1 ≤ j → j ≤ 4 → f i j = 0) → ∀ i j, 1 ≤ i → 1 ≤ j → f i j = 0 := by
  intro f hr hc h0
  have prop : ∀ g : ℕ → Prop, (∀ i, g i → g (i+1) → g (i+2) → g (i+3) → g (i+4)) → g 0 → g 1 → g 2 → g 3 → ∀ n, g n := by
    intro g hg a0 a1 a2 a3
    have : ∀ n, g n ∧ g (n+1) ∧ g (n+2) ∧ g (n+3) := by
      intro n
      induction n with
      | zero => exact ⟨a0, a1, a2, a3⟩
      | succ n ih => exact ⟨ih.2.1, ih.2.2.1, ih.2.2.2, hg n ih.1 ih.2.1 ih.2.2.1 ih.2.2.2⟩
    exact fun n => (this n).1
  have rows : ∀ j, j < 4 → ∀ i, f (i+1) (j+1) = 0 := fun j hj =>
    prop (fun i => f (i+1) (j+1) = 0) (fun i => by
        intro a b c d; have := hr (i+1) (j+1) a b c d; simpa [Nat.add_right_comm] using this)
      (h0 1 (j+1) (by omega) (by omega) (by omega) (by omega)) (h0 2 (j+1) (by omega) (by omega) (by omega) (by omega))
      (h0 3 (j+1) (by omega) (by omega) (by omega) (by omega)) (h0 4 (j+1) (by omega) (by omega) (by omega) (by omega))
  have all : ∀ i j, f (i+1) (j+1) = 0 := by
    intro i
    exact prop (fun j => f (i+1) (j+1) = 0) (fun j => by
        intro a b c d; have := hc (i+1) (j+1) a b c d; simpa [Nat.add_right_comm] using this)
      (rows 0 (by omega) i) (rows 1 (by omega) i) (rows 2 (by omega) i) (rows 3 (by omega) i)
  intro i j hi hj
  obtain ⟨i', rfl⟩ : ∃ i', i = i'+1 := ⟨i-1, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j'+1 := ⟨j-1, by omega⟩
  exact all i' j'
