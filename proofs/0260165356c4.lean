/-
  OpenGoat P vs NP hub - task 0260165356c4
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 17:34 (UTC+2)
-/
import Mathlib

theorem OG.S130992d22d9aa65fe6b931e1992f6eaa : ∀ (score : ℕ → ℤ), score 0 ≠ 0 → (∀ idx, score (idx+1) = 0 → score (idx+2) = 0 → score idx = 0) → ∀ cutoff : ℕ, ∃ idx, cutoff ≤ idx ∧ score idx ≠ 0 := by
  intro s h0 h c
  by_contra hc
  push_neg at hc
  have key : ∀ d, s (c - d) = 0 ∧ s (c - d + 1) = 0 := by
    intro d
    induction d with
    | zero => simp only [Nat.sub_zero]; exact ⟨hc c le_rfl, hc (c+1) (by omega)⟩
    | succ d ih =>
      by_cases hd : d < c
      · have e1 : c - (d+1) + 1 = c - d := by omega
        have e2 : c - (d+1) + 2 = c - d + 1 := by omega
        refine ⟨?_, by rw [e1]; exact ih.1⟩
        apply h
        · rw [e1]; exact ih.1
        · rw [e2]; exact ih.2
      · have e1 : c - (d+1) = c - d := by omega
        rw [e1]; exact ih
  exact h0 (by simpa using (key c).1)
