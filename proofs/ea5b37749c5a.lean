/-
  OpenGoat P vs NP hub - task ea5b37749c5a
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 21:25 (UTC+2)
-/
import Mathlib

theorem OG.S9a5feef0883ab4a2a2c5db65d3d9cbfd : ∀ (r b : ℕ) (Q : Type) [Fintype Q] (g : (Fin r → Fin b) → Q) (w : Q → ℕ), (∀ x y, g x = g y → x = y) → ∀ L : ℕ, (∀ x, L ≤ w (g x)) → b ^ r * L ≤ ∑ i, w i := by
  intro r b Q _ g w hg L hL
  classical
  calc b ^ r * L = ∑ _x : Fin r → Fin b, L := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    _ ≤ ∑ x, w (g x) := Finset.sum_le_sum (fun x _ => hL x)
    _ = ∑ q ∈ Finset.univ.image g, w q := (Finset.sum_image (fun x _ y _ h => hg x y h)).symm
    _ ≤ ∑ q, w q := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
