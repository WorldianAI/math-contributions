/-
  OpenGoat P vs NP hub - task 662e3c7734f1
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 04:33 (UTC+2)
-/
import Mathlib

theorem OG.Saa02904df98e79b03a13fcace1248400 : ∀ r b d internal cross : ℕ, d≤b → b≤r → internal≤(b-d)*d → cross≤(r-b)*d → internal+cross≤d*(r-d) := by
  intro r b d i c h1 h2 h3 h4
  have e : (b-d)*d + (r-b)*d = d*(r-d) := by
    rw [← add_mul, Nat.mul_comm]; congr 1; omega
  omega
