/-
  OpenGoat P vs NP hub - task c89b04f82d63
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 14:04 (UTC+2)
-/
import Mathlib

theorem OG.S7d0efd0060f07c41b0bb5d79274a014a : ∀ (n k : ℕ) (x : Fin n → ℝ) (c : Fin k → ℝ) (a : Fin n → Fin k), StrictMono x → Function.Injective c → (∀ (i : Fin n) (j : Fin k), (x i - c (a i)) ^ 2 ≤ (x i - c j) ^ 2) → ∀ (i1 i2 i3 : Fin n), i1 < i2 → i2 < i3 → a i1 = a i3 → a i2 = a i1 := by
  intro n k x c a hx hc ha i1 i2 i3 h12 h23 h13
  by_contra hne
  have hx12 := hx h12
  have hx23 := hx h23
  have h1 := ha i1 (a i2)
  have h2 := ha i2 (a i1)
  have h3 := ha i3 (a i2)
  rw [← h13] at h3
  have hd : c (a i2) ≠ c (a i1) := fun h => hne (hc h)
  rcases lt_or_gt_of_ne hd with hlt | hgt
  · nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 hx12)]
  · nlinarith [mul_pos (sub_pos.2 hgt) (sub_pos.2 hx23)]
