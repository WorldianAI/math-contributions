/-
  OpenGoat P vs NP hub - task ef81ebcf7e20
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 13:17 (UTC+2)
-/
import Mathlib

theorem OG.S896a350638d011453cc406b8558480f4 : ∀ (n : ℕ) (L : Fin n → Fin n → Fin n), (∀ r, Function.Bijective (L r)) → (∀ c, Function.Bijective (fun r => L r c)) → ∃ L2 : Fin n → Fin n → Fin n, (∀ r, Function.Bijective (L2 r)) ∧ (∀ c, Function.Bijective (fun r => L2 r c)) ∧ (∀ r c v, L r c = v ↔ L2 v c = r) := by
  intro n L hr hc
  let e : Fin n → (Fin n ≃ Fin n) := fun c => Equiv.ofBijective (fun r => L r c) (hc c)
  refine ⟨fun v c => (e c).symm v, ?_, ?_, ?_⟩
  · intro v
    constructor
    · intro c c' h
      have h' : (e c).symm v = (e c').symm v := h
      have h1 : L ((e c).symm v) c = v := (e c).apply_symm_apply v
      have h2 : L ((e c').symm v) c' = v := (e c').apply_symm_apply v
      rw [h'] at h1
      exact (hr _).1 (h1.trans h2.symm)
    · intro r
      obtain ⟨c, hc'⟩ := (hr r).2 v
      refine ⟨c, ?_⟩
      show (e c).symm v = r
      rw [Equiv.symm_apply_eq]
      exact hc'.symm
  · intro c
    exact (e c).symm.bijective
  · intro r c v
    show L r c = v ↔ (e c).symm v = r
    rw [Equiv.symm_apply_eq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
