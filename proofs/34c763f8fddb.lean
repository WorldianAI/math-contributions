/-
  OpenGoat P vs NP hub - task 34c763f8fddb
  Points: 48
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 03:45 (UTC+2)
-/
import Mathlib

theorem OG.S596d77745d913532b8dabec303304a49 : ∀ (V : Type) (E : V → V → Prop) (s : ∀ x y, E x y → E y x) (c : V → Fin 3) (h : ∀ x y, E x y → c x ≠ c y) (a b : V) (ab : a ≠ b) (f : ∀ d : V → Fin 3, (∀ x y, E x y → d x ≠ d y) → d a = d b) (U : V → Prop) (ua : U a) (ub : ¬ U b) (z : V) (sep : ∀ x y, U x → ¬ U y → E x y → y = z), c z = c a := by
  intro V E s c h a b ab f U ua ub z sep
  classical
  have hab : c a = c b := f c h
  by_contra hne
  obtain ⟨w, hwa, hwz⟩ : ∃ w : Fin 3, w ≠ c a ∧ w ≠ c z := by
    by_contra hc
    push_neg at hc
    have hsub : (Finset.univ : Finset (Fin 3)) ⊆ {c a, c z} := fun x _ => by
      by_cases hx : x = c a
      · simp [hx]
      · simp [hc x hx]
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.card_le_two (a := c a) (b := c z)
    omega
  have hσz : Equiv.swap (c a) w (c z) = c z := Equiv.swap_apply_of_ne_of_ne hne (Ne.symm hwz)
  let d : V → Fin 3 := fun x => if U x then Equiv.swap (c a) w (c x) else c x
  have hd : ∀ x y, E x y → d x ≠ d y := by
    intro x y hxy
    simp only [d]
    by_cases hx : U x <;> by_cases hy : U y <;> simp only [hx, hy, if_true, if_false]
    · exact (Equiv.swap (c a) w).injective.ne (h x y hxy)
    · have hyz := sep x y hx hy hxy
      rw [hyz, ← hσz]
      exact (Equiv.swap (c a) w).injective.ne (hyz ▸ h x y hxy)
    · have hxz := sep y x hy hx (s x y hxy)
      rw [hxz, ← hσz]
      exact (Equiv.swap (c a) w).injective.ne (hxz ▸ h x y hxy)
    · exact h x y hxy
  have hdab := f d hd
  simp only [d, ua, ub, if_true, if_false, Equiv.swap_apply_left] at hdab
  exact hwa (hdab.trans hab.symm)
