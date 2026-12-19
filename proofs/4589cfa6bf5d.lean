/-
  OpenGoat P vs NP hub - task 4589cfa6bf5d
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-19 07:09 (UTC+2)
-/
import Mathlib

theorem OG.S4cb843519a3ab23ce58c47be2794e835 : ∀ (m : ℕ) (C : Set (Fin m → ZMod 5)) (c : ZMod 5), c ≠ 0 → (∀ U ∈ C, ∀ V ∈ C, ∀ Z ∈ C, U + Z = V + V → U = Z) → ∀ U ∈ (fun v => c • v) '' C, ∀ V ∈ (fun v => c • v) '' C, ∀ Z ∈ (fun v => c • v) '' C, U + Z = V + V → U = Z := by
  rintro m C c hc h _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ _ ⟨z, hz, rfl⟩ e
  have : u + z = v + v := by
    have e2 : c • (u + z) = c • (v + v) := by simpa [smul_add] using e
    have hc1 : c ^ 3 * c = 1 := by
      fin_cases c
      · exact absurd rfl hc
      all_goals decide
    have := congrArg (fun w => (c ^ 3) • w) e2
    simpa [smul_smul, hc1] using this
  simp [h u hu v hv z hz this]
