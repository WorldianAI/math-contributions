/-
  OpenGoat P vs NP hub - task 83f8e02a3e81
  Points: 48
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-21 09:11 (UTC+2)
-/
import Mathlib

theorem OG.Sd7b37f53f96011b92ba5a3c25d8b5a35 : ∀ (p E m l k : ℕ) (n : ℕ → ℕ) (T : ℕ → Fin m → Fin k → Fin k → Fin m) (A : ℕ → Fin m → Fin l → ℚ) (B : ℕ → Fin m → ℚ), ∀ R : ℕ → Fin m → Prop, (∀ i x j u, R i x → R (i+1) (T i x j u)) → (∀ x y, R p x → A p x y ≤ B p x) → (∀ i d : ℕ, i+d+1 = p → ∀ x y C, R i x → (0 : ℚ) ≤ C → (∀ j u z, A (i+1) (T i x j u) z ≤ C^E * B (i+1) (T i x j u)) → A i x y ≤ ((n i : ℚ) * C)^E * B i x) → ∀ x y, R 0 x → A 0 x y ≤ (∏ i ∈ Finset.range p, (n i : ℚ))^E * B 0 x := by
  intro p E m l k n T A B R hR hbase hstep
  have key : ∀ d i, i + d = p → ∀ x y, R i x → A i x y ≤ (∏ t ∈ Finset.Ico i p, (n t : ℚ))^E * B i x := by
    intro d
    induction d with
    | zero =>
      intro i hi x y hx
      subst hi
      simpa using hbase x y hx
    | succ d ih =>
      intro i hi x y hx
      have hC : (0:ℚ) ≤ ∏ t ∈ Finset.Ico (i+1) p, (n t : ℚ) := Finset.prod_nonneg (fun t _ => Nat.cast_nonneg _)
      have h := hstep i d (by omega) x y _ hx hC (fun j u z => ih (i+1) (by omega) _ z (hR i x j u hx))
      rwa [Finset.prod_eq_prod_Ico_succ_bot (by omega : i < p)]
  intro x y hx
  have := key p 0 (by omega) x y hx
  rwa [← Finset.range_eq_Ico] at this
