/-
  OpenGoat P vs NP hub - task 91d4af568f7f
  Points: 42
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 04:24 (UTC+2)
-/
import Mathlib

theorem OG.S57a6dc36278784cb501a7df6c0ed0383 : ∀ (f : ℕ → ℕ → ℤ), (∀ i j, f i j = 0 → f (i+1) j = 0 → f (i+2) j = 0 → f (i+3) j = 0 → f (i+4) j = 0) → (∀ i j, f i j = 0 → f i (j+1) = 0 → f i (j+2) = 0 → f i (j+3) = 0 → f i (j+4) = 0) → (∀ i j, i < 4 → j < 4 → f i j = 0) → ∀ i j, f i j = 0 := by
  intro f hr hc h0
  have prop : ∀ g : ℕ → Prop, (∀ i, g i → g (i+1) → g (i+2) → g (i+3) → g (i+4)) → g 0 → g 1 → g 2 → g 3 → ∀ n, g n := by
    intro g hg a0 a1 a2 a3
    have : ∀ n, g n ∧ g (n+1) ∧ g (n+2) ∧ g (n+3) := by
      intro n
      induction n with
      | zero => exact ⟨a0, a1, a2, a3⟩
      | succ n ih => exact ⟨ih.2.1, ih.2.2.1, ih.2.2.2, hg n ih.1 ih.2.1 ih.2.2.1 ih.2.2.2⟩
    exact fun n => (this n).1
  have rows : ∀ j, j < 4 → ∀ i, f i j = 0 := fun j hj =>
    prop (fun i => f i j = 0) (fun i => hr i j) (h0 0 j (by omega) hj) (h0 1 j (by omega) hj) (h0 2 j (by omega) hj) (h0 3 j (by omega) hj)
  intro i
  exact prop (fun j => f i j = 0) (fun j => hc i j) (rows 0 (by omega) i) (rows 1 (by omega) i) (rows 2 (by omega) i) (rows 3 (by omega) i)
