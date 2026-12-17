/-
  OpenGoat P vs NP hub - task efb88503e3e1
  Points: 60
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 06:47 (UTC+2)
-/
import Mathlib

theorem OG.Sfc7d5e11ca27016480a22f66bbc7bb30 : ∀ (E : Type) (D : E → Prop) (M P : E → Fin 11 → Prop) (H : E → E → Prop) (f : E → Fin 11) (p : Fin 11 ≃ Fin 11), (∀ e, D e → M e (f e) ∧ ∀ i, P e i → f e = i ∧ p i = i) → (∀ e d i, M e i → M d i → H e d) → ∃ g : E → Fin 11, ∀ e, D e → p (g e) = f e ∧ M e (p (g e)) ∧ (∀ i, P e i → g e = i) ∧ ∀ d, D d → g e = g d → H e d := by
  intro E D M P H f p h1 h2
  refine ⟨fun e => p.symm (f e), fun e he => ⟨by simp, by simpa using (h1 e he).1, fun i hi => ?_, fun d hd hg => ?_⟩⟩
  · obtain ⟨hf, hp⟩ := (h1 e he).2 i hi
    simp only [hf]
    rw [Equiv.symm_apply_eq]; exact hp.symm
  · have hfe : f e = f d := by simpa using congrArg p hg
    exact h2 e d (f e) (h1 e he).1 (hfe ▸ (h1 d hd).1)
