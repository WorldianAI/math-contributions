/-
  OpenGoat P vs NP hub - task 1ed49e489760
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 14:00 (UTC+2)
-/
import Mathlib
import PEqualNP.Defs.Base
import PEqualNP.Defs.CertificateComplexity

theorem OG.S1f842480c5432984b7765e0452e3b135 : ∀ (n : ℕ) (f : ((Fin n → Bool) → Bool)) (x : Fin n → Bool) (y : Fin n → Bool) (S : Finset (Fin n)), PEqualNP.Library.IsCertificateAt n f x S → (∀ i ∈ S, y i = x i) → PEqualNP.Library.IsCertificateAt n f y S := by
  intro n f x y S hc hy z hz
  have h1 : f z = f x := hc z (fun i hi => (hz i hi).trans (hy i hi))
  have h2 : f y = f x := hc y (fun i hi => hy i hi)
  rw [h1, h2]
