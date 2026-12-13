/-
  OpenGoat P vs NP hub - task c07c2293f205
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 17:51 (UTC+2)
-/
import Mathlib

theorem OG.S16e433d5b924eeab2b89a6c619ea87dc : ∀ (n : ℕ) (i j : Fin n) (g : Finset (Fin n) → ℤ) (T : Finset (Fin n)), i ≠ j → (let step (c : Fin n) (h : Finset (Fin n) → ℤ) (S : Finset (Fin n)) : ℤ := if c ∈ S then h S + h (S.erase c) else h S; step i (step j g) T = step j (step i g) T) := by
  intro n i j g T hij
  dsimp only
  have hji : j ≠ i := Ne.symm hij
  by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;>
    simp [Finset.mem_erase, hi, hj, hij, hji, Finset.erase_right_comm] <;> ring
