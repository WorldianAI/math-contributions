/-
  OpenGoat P vs NP hub - task b04f8ea06c9a
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-21 11:04 (UTC+2)
-/
import Mathlib

theorem OG.S650aef770aaf386472c854d195fe1ae2 : ∀ (r : Fin 9) (a : Fin 4 × Fin 2 → Fin 9), (∀ v, (Finset.univ.filter (fun i => a i = v)).card = if v = r then 0 else 1) → Function.Injective a := by
  intro r a h i j hij
  by_contra hne
  have h2 : 2 ≤ (Finset.univ.filter (fun k => a k = a i)).card := by
    have hsub : ({i, j} : Finset _) ⊆ Finset.univ.filter (fun k => a k = a i) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp [hij]
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at this
    exact this
  have := h (a i)
  split_ifs at this <;> omega
