/-
  OpenGoat P vs NP hub - task 8bedb427bdc9
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 21:37 (UTC+2)
-/
import Mathlib

theorem OG.S32406cde198c2bdaf6ede195be17f23c : let W := fun (n : ℕ) (w : ℕ → Bool → ℕ) (x : ℕ → Bool) => Finset.sum (Finset.univ : Finset (Fin n)) (fun i => w i.val (x i.val)); ∀ n t B (w : ℕ → Bool → ℕ), t < n → (∀ i, i ≤ t → B < w i false) → ∀ x, W n w x ≤ B → ∀ i, i ≤ t → x i = true := by
  intro W n t B w htn hB x hW i hi
  by_contra hx
  have hxf : x i = false := by simpa using hx
  have hle : w i (x i) ≤ W n w x := by
    simp only [W]
    exact Finset.single_le_sum (f := fun j : Fin n => w j.val (x j.val)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨i, by omega⟩)
  rw [hxf] at hle
  have := hB i hi
  omega
