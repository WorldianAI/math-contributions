/-
  OpenGoat P vs NP hub - task a23acd65726f
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 05:35 (UTC+2)
-/
import Mathlib

theorem OG.S40cffce9388b76a234fc9017dd47bd71 : ∀ (T : ℕ → ℕ → (List Bool → Bool) → Bool), (∀ a i, ∃ d : ℕ, ∀ X Y : List Bool → Bool, (∀ w : List Bool, w.length ≤ d → X w = Y w) → T a i X = T a i Y) → ∀ a (l : ℕ), ∃ d : ℕ, ∀ X Y : List Bool → Bool, (∀ w : List Bool, w.length ≤ d → X w = Y w) → ∀ F : (Fin l → Bool) → Prop, F (fun i => T a i X) ↔ F (fun i => T a i Y) := by
  intro T h a l
  choose d hd using h
  refine ⟨(Finset.univ : Finset (Fin l)).sup (fun i => d a i.val), fun X Y hXY F => ?_⟩
  have e : (fun i : Fin l => T a i X) = (fun i : Fin l => T a i Y) := by
    funext i
    exact hd a i X Y (fun w hw => hXY w (le_trans hw (Finset.le_sup (f := fun i : Fin l => d a i.val) (Finset.mem_univ i))))
  rw [e]
