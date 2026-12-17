/-
  OpenGoat P vs NP hub - task ded5175dd4e4
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-16 17:43 (UTC+2)
-/
import Mathlib

theorem OG.S62972e25be08c82f441ba53262fd4bf2 : ∀ (a : List ℤ) (t : ℤ),
let L : List ℤ := t :: t :: a.map (fun z ↦ -z)
let digit := fun (z : ℤ) (i : ℕ) ↦ if z.natAbs.bits.getD i false then z.sign else (0 : ℤ)
let S := fun i : ℕ ↦ (L.map (fun z ↦ digit z i)).sum
let C := fun i : ℕ ↦ Nat.rec (motive := fun _ ↦ ℤ) 0 (fun j r ↦ (r + S j) / 2) i
∀ i : ℕ, (C i).natAbs ≤ a.length + 2 := by
  intro a t L digit S C
  have hd : ∀ z i, |digit z i| ≤ 1 := by
    intro z i
    simp only [digit]
    split_ifs
    · rcases Int.sign_trichotomy z with h | h | h <;> rw [h] <;> norm_num
    · norm_num
  have hsum : ∀ (M : List ℤ) i, |(M.map (fun z ↦ digit z i)).sum| ≤ M.length := by
    intro M i
    induction M with
    | nil => simp
    | cons z M ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      push_cast
      calc |digit z i + (M.map (fun z ↦ digit z i)).sum| ≤ |digit z i| + |(M.map (fun z ↦ digit z i)).sum| := abs_add_le _ _
        _ ≤ 1 + M.length := add_le_add (hd z i) ih
        _ = M.length + 1 := by ring
  have hS : ∀ i, |S i| ≤ (a.length + 2 : ℕ) := by
    intro i
    have := hsum L i
    simp only [L, List.length_cons, List.length_map] at this
    exact this
  intro i
  have key : ∀ i, |C i| ≤ (a.length + 2 : ℕ) := by
    intro i
    induction i with
    | zero => simp [C]; omega
    | succ j ih =>
      show |(C j + S j) / 2| ≤ ((a.length + 2 : ℕ) : ℤ)
      have h1 := abs_le.1 ih
      have h2 := abs_le.1 (hS j)
      rw [abs_le]
      constructor <;> omega
  have := key i
  rw [Int.abs_eq_natAbs] at this
  exact_mod_cast this
