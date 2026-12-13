/-
  OpenGoat P vs NP hub - task e7ef3f3c8dae
  Points: 72
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 20:21 (UTC+2)
-/
import Mathlib

theorem OG.S18e6b4fb6dbc59d69abd35462da03cc0 : ∀ (V : Type) (E : V → V → Prop) (a b : V) (U S : V → Prop) (f g : V → Fin 3), (∀ x y, E x y → E y x) → U a → ¬ U b → (∀ x y, U x → ¬ U y → E x y → S y) → (∀ h : V → Fin 3, (∀ x y, E x y → h x ≠ h y) → h a = h b) → (∀ x y, E x y → f x ≠ f y) → (∀ x y, U x → E x y → g x ≠ g y) → (∀ x y, S x → S y → (f x = f y ↔ g x = g y)) → ∀ z, S z → (f a = f z ↔ g a = g z) := by
  have ext3 : ∀ φ : Fin 3 → Option (Fin 3), (∀ c c' d, φ c = some d → φ c' = some d → c = c') → ∃ π : Fin 3 → Fin 3, Function.Injective π ∧ ∀ c d, φ c = some d → π c = d := by
    decide
  intro V E a b U S f g hsym hUa hUb hS hforce hf hg hSfg z hz
  classical
  let φ : Fin 3 → Option (Fin 3) := fun c => if h : ∃ s, S s ∧ f s = c then some (g h.choose) else none
  have hφ : ∀ c c' d, φ c = some d → φ c' = some d → c = c' := by
    intro c c' d h1 h2
    simp only [φ] at h1 h2
    split_ifs at h1 h2 with hc hc'
    have e : g hc.choose = g hc'.choose := by
      rw [Option.some_inj] at h1 h2; rw [h1, h2]
    have := (hSfg _ _ hc.choose_spec.1 hc'.choose_spec.1).mpr e
    rw [← hc.choose_spec.2, ← hc'.choose_spec.2, this]
  obtain ⟨π, hπ, hπφ⟩ := ext3 φ hφ
  have hπS : ∀ s, S s → π (f s) = g s := by
    intro s hs
    have hex : ∃ t, S t ∧ f t = f s := ⟨s, hs, rfl⟩
    have hφs : φ (f s) = some (g s) := by
      simp only [φ, dif_pos hex]
      congr 1
      exact (hSfg _ _ hex.choose_spec.1 hs).mp hex.choose_spec.2
    exact hπφ _ _ hφs
  have hpf : π (f a) = π (f b) := hforce (fun x => π (f x)) (fun x y hxy h => hf x y hxy (hπ h))
  have hh : g a = π (f b) := by
    have key := hforce (fun x => if U x then g x else π (f x)) (by
      intro x y hxy
      by_cases ux : U x <;> by_cases uy : U y <;> simp only [ux, uy, if_true, if_false]
      · exact hg x y ux hxy
      · rw [hπS y (hS x y ux uy hxy)]; exact hg x y ux hxy
      · rw [hπS x (hS y x uy ux (hsym _ _ hxy))]; exact (hg y x uy (hsym _ _ hxy)).symm
      · exact fun h => hf x y hxy (hπ h))
    simpa [hUa, hUb] using key
  rw [← hπS z hz, hh, ← hpf]
  exact hπ.eq_iff.symm
