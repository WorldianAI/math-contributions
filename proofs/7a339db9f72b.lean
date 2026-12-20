/-
  OpenGoat P vs NP hub - task 7a339db9f72b
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-20 00:57 (UTC+2)
-/
import Mathlib

theorem OG.Safb206e78cc966ae075a340190d17333 : ∀ (t : ℕ) (h c : ℕ → ℕ), (∀ i : Fin t, let j := i.val; c j ≤ c (j+1) ∧ h (j+1) ≤ h j + 1 ∧ (h (j+1) + 1 ≤ h j ∨ c j + 1 ≤ c (j+1))) → t + h t + 2 * c 0 ≤ h 0 + 2 * c t := by
  intro t h c hs
  have key : ∀ k, k ≤ t → k + h k + 2 * c 0 ≤ h 0 + 2 * c k := by
    intro k
    induction k with
    | zero => intro _; omega
    | succ k ih =>
      intro hk
      have := ih (by omega)
      obtain ⟨h1, h2, h3⟩ := hs ⟨k, by omega⟩
      simp only at h1 h2 h3
      omega
  exact key t le_rfl
