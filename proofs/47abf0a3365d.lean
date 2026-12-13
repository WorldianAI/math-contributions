/-
  OpenGoat P vs NP hub - task 47abf0a3365d
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 13:30 (UTC+2)
-/
import Mathlib

theorem OG.Sea82b3b9404b6efc3a9903ebc15af971 : ∀ (n q : ℕ) (run : ((Fin n → Bool) → Bool) → Fin q → (Fin n → Bool)) (out : ((Fin n → Bool) → Bool) → (Fin n → Bool) → Bool) (C : Set ((Fin n → Bool) → Bool)), (∀ f g, (∀ t : Fin q, f (run f t) = g (run f t)) → out g = out f) → (∀ f ∈ C, (Finset.univ.filter (fun x : Fin n → Bool => out f x ≠ f x)).card < 2 ^ n - q) → (fun x : Fin n → Bool => if x ∈ Finset.univ.image (run (fun _ => false)) then false else !(out (fun _ => false) x)) ∉ C := by
  intro n q run out C hc hC hmem
  have hout : out (fun x : Fin n → Bool => if x ∈ Finset.univ.image (run (fun _ => false)) then false else !(out (fun _ => false) x)) = out (fun _ => false) := by
    apply hc
    intro t
    have : run (fun _ => false) t ∈ Finset.univ.image (run (fun _ => false)) := Finset.mem_image_of_mem _ (Finset.mem_univ t)
    simp [this]
  have hlt := hC _ hmem
  rw [hout] at hlt
  have sub : Finset.univ \ Finset.univ.image (run (fun _ => false)) ⊆ Finset.univ.filter (fun x : Fin n → Bool => out (fun _ => false) x ≠ (if x ∈ Finset.univ.image (run (fun _ => false)) then false else !(out (fun _ => false) x))) := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, if_neg hx]
    cases out (fun _ => false) x <;> simp
  have h1 := Finset.card_le_card sub
  rw [Finset.card_univ_diff] at h1
  have h2 : (Finset.univ.image (run (fun _ => false))).card ≤ q :=
    Finset.card_image_le.trans (by simp)
  have h3 : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  omega
