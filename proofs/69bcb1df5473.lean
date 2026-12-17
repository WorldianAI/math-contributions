/-
  OpenGoat P vs NP hub - task 69bcb1df5473
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-16 13:00 (UTC+2)
-/
import Mathlib

theorem OG.S4b8e17d3d979c7bd0fece16fe1d69b4b : ∀ (fb fg : ℤ), fb ≠ 0 → fg ≠ 0 → ∀ a c fn u v w : ℤ, (a+u*fn)*((v*fb)*(c+w*fg)-(v*fg)*(w*fb)) - u*fb*((v*fn)*(c+w*fg)-(v*fg)*(w*fn)) + u*fg*((v*fn)*(w*fb)-(v*fb)*(w*fn)) = a*c*v*fb := by
  intros
  ring
