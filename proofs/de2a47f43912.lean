/-
  OpenGoat P vs NP hub - task de2a47f43912
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 00:13 (UTC+2)
-/
import Mathlib

theorem OG.Scaa5d46a4df734836bef447e21b538e5 : ∀ (N : ℕ) (c : Finset (Fin N) → ZMod 2), ∀ T : Finset (Fin N), T.powerset.sum (fun X => X.powerset.sum c) = c T := by
  intro N c T
  rw [Finset.sum_comm' (t' := T.powerset) (s' := fun Y => Finset.Icc Y T)]
  · rw [Finset.sum_eq_single T]
    · simp
    · intro Y hY hne
      rw [Finset.sum_const, Finset.card_Icc_finset (Finset.mem_powerset.mp hY), nsmul_eq_mul]
      have hlt : Y.card < T.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hY, hne⟩)
      obtain ⟨k, hk⟩ : ∃ k, T.card - Y.card = k + 1 := ⟨T.card - Y.card - 1, by omega⟩
      rw [hk]
      push_cast
      rw [pow_succ, show (2 : ZMod 2) = 0 by decide]
      simp
    · intro h; exact absurd (Finset.mem_powerset_self T) h
  · intro X Y
    simp only [Finset.mem_powerset, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h2, h1⟩, h2.trans h1⟩
    · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨h2, h1⟩
