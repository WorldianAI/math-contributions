/-
  OpenGoat P vs NP hub - task 811c61558a36
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-17 18:34 (UTC+2)
-/
import Mathlib

theorem OG.Sc39ad55f87e70597114176aa5acf203b : ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 2))), G.Adj 0 1 → Nat.card {c : Fin (n + 2) → Fin 3 // ∀ u v, G.Adj u v → c u ≠ c v} = 6 * Nat.card {c : Fin (n + 2) → Fin 3 // (∀ u v, G.Adj u v → c u ≠ c v) ∧ c 0 = 0 ∧ c 1 = 1} := by
  intro n G h01
  classical
  have ex : ∀ a b : Fin 3, a ≠ b → ∃ σ : Equiv.Perm (Fin 3), σ 0 = a ∧ σ 1 = b := by decide
  have uq : ∀ σ τ : Equiv.Perm (Fin 3), σ 0 = τ 0 → σ 1 = τ 1 → σ = τ := by decide
  let sig : {c : Fin (n + 2) → Fin 3 // ∀ u v, G.Adj u v → c u ≠ c v} → Equiv.Perm (Fin 3) :=
    fun c => Classical.choose (ex (c.1 0) (c.1 1) (c.2 0 1 h01))
  have sig_spec : ∀ c, sig c 0 = c.1 0 ∧ sig c 1 = c.1 1 :=
    fun c => Classical.choose_spec (ex (c.1 0) (c.1 1) (c.2 0 1 h01))
  let e : Equiv.Perm (Fin 3) × {c : Fin (n + 2) → Fin 3 // (∀ u v, G.Adj u v → c u ≠ c v) ∧ c 0 = 0 ∧ c 1 = 1} ≃ {c : Fin (n + 2) → Fin 3 // ∀ u v, G.Adj u v → c u ≠ c v} :=
  { toFun := fun p => ⟨fun v => p.1 (p.2.1 v), fun u v huv h => p.2.2.1 u v huv (p.1.injective h)⟩
    invFun := fun c => (sig c, ⟨fun v => (sig c).symm (c.1 v), fun u v huv h => c.2 u v huv ((sig c).symm.injective h),
      by show (sig c).symm (c.1 0) = 0; rw [← (sig_spec c).1]; exact Equiv.symm_apply_apply _ _,
      by show (sig c).symm (c.1 1) = 1; rw [← (sig_spec c).2]; exact Equiv.symm_apply_apply _ _⟩)
    left_inv := by
      rintro ⟨σ, t⟩
      have key : sig ⟨fun v => σ (t.1 v), fun u v huv h => t.2.1 u v huv (σ.injective h)⟩ = σ := by
        apply uq
        · rw [(sig_spec _).1]; simp [t.2.2.1]
        · rw [(sig_spec _).2]; simp [t.2.2.2]
      refine Prod.ext key (Subtype.ext (funext fun v => ?_))
      show (sig ⟨fun v => σ (t.1 v), _⟩).symm (σ (t.1 v)) = t.1 v
      rw [key]; exact Equiv.symm_apply_apply _ _
    right_inv := fun c => Subtype.ext (funext fun v => Equiv.apply_symm_apply _ _) }
  rw [← Nat.card_congr e, Nat.card_prod]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_perm]
  rfl
