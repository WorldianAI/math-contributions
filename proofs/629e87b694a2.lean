/-
  OpenGoat P vs NP hub - task 629e87b694a2
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 04:16 (UTC+2)
-/
import Mathlib

theorem OG.S77afff0def8715a79232c3dac159477e : ∀ r b d : ℕ, d≤b → b≤r → ∃ t : ℕ, t≤b ∧ 2*t≤r ∧ d*(r-d)=t*(r-t) := by
  intro r b d hdb hbr
  by_cases h : 2*d ≤ r
  · exact ⟨d, hdb, h, rfl⟩
  · refine ⟨r-d, by omega, by omega, ?_⟩
    rw [show r - (r-d) = d by omega, Nat.mul_comm]
