/-
  OpenGoat P vs NP hub - task 350f21f260b6
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-20 00:24 (UTC+2)
-/
import Mathlib

theorem OG.Sb37a49fb191f860dd2da16514ce182cd : ∀ (v k : ℕ) (S : Fin k → Finset (Fin v)) (E : Fin v → Fin v → ℕ), (∀ i j x, x ∈ S i → x ∈ S j → i = j) → (∀ j, (∑ y ∈ S j, ∑ x ∈ Finset.univ \ S j, E x y) = 0) → ∀ i j x y, x ∈ S i → y ∈ S j → 1 ≤ E x y → i = j := by
  intro v k S E hd hs i j x y hx hy hE
  by_contra hij
  have hxn : x ∉ S j := fun h => hij (hd i j x hx h)
  have h1 : E x y ≤ ∑ x' ∈ Finset.univ \ S j, E x' y :=
    Finset.single_le_sum (f := fun x' => E x' y) (fun _ _ => Nat.zero_le _) (by simp [hxn])
  have h2 : (∑ x' ∈ Finset.univ \ S j, E x' y) ≤ ∑ y' ∈ S j, ∑ x' ∈ Finset.univ \ S j, E x' y' :=
    Finset.single_le_sum (f := fun y' => ∑ x' ∈ Finset.univ \ S j, E x' y') (fun _ _ => Nat.zero_le _) hy
  have := hs j
  omega
