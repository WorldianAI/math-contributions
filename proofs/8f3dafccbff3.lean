/-
  OpenGoat P vs NP hub - task 8f3dafccbff3
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 06:07 (UTC+2)
-/
import Mathlib

theorem OG.S24424c59a1ad7ae1e7623e3e1fb56df1 : ∀ (r c : ℕ) (h w x y : Fin 14 → ℕ), (∀ i, x i ≤ h i) → (∀ i, y i ≤ w i) → (∑ i, h i * w i) = 680 → ((∑ i, (x i * w i + h i * y i)) + r*c ≤ 24*r + 20*c + 80 + (∑ i, x i * y i) ↔ 600 + r*c ≤ 24*r + 20*c + (∑ i, (h i - x i) * (w i - y i))) := by
  intro r c h w x y hx hy hs
  have term : ∀ i, (h i - x i) * (w i - y i) + (x i * w i + h i * y i) = h i * w i + x i * y i := by
    intro i
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (hx i)
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (hy i)
    rw [ha, hb, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    ring
  have key : (∑ i, (h i - x i) * (w i - y i)) + (∑ i, (x i * w i + h i * y i)) = 680 + (∑ i, x i * y i) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun i _ => term i), Finset.sum_add_distrib, hs]
  omega
