/-
  OpenGoat P vs NP hub - task 775004325755
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 00:24 (UTC+2)
-/
import Mathlib

theorem OG.Sf4e80b2cbed2edf23eecac6df32aa793 : ∀ (m d e : ℕ) (f g : Finset (Fin m) → ℤ), (∀ s : Finset (Fin m), d < s.card → f s = 0) → (∀ s : Finset (Fin m), e < s.card → g s = 0) → d + e = m → let C := fun a : Finset (Fin m) => Finset.sum (Finset.univ : Finset (Fin m)).powerset (fun t => if a ⊆ t then (-1 : ℤ)^(a.card + t.card) * f t else 0); (∀ s, (g (Finset.univ \ s) - Finset.sum s.powerset C) % 3 = 0) → (∀ a : Finset (Fin m), a.card < d → C a % 3 = 0) → (∀ a : Finset (Fin m), a.card = d → C a = f a) → ∀ a : Finset (Fin m), a.card = d → (g (Finset.univ \ a) - f a) % 3 = 0 := by
  intro m d e f g hf hg hde C h1 h2 h3 a ha
  have hs := h1 a
  have hsplit : ∑ b ∈ a.powerset, C b = C a + ∑ b ∈ a.powerset.erase a, C b :=
    (Finset.add_sum_erase _ _ (Finset.mem_powerset_self a)).symm
  have hrest : (∑ b ∈ a.powerset.erase a, C b) % 3 = 0 := by
    rw [← Int.dvd_iff_emod_eq_zero]
    apply Finset.dvd_sum
    intro b hb
    have hb' := Finset.mem_erase.mp hb
    have hsub := Finset.mem_powerset.mp hb'.2
    have hlt : b.card < d := ha ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hb'.1⟩)
    exact Int.dvd_of_emod_eq_zero (h2 b hlt)
  rw [hsplit, h3 a ha] at hs
  omega
