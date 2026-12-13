/-
  OpenGoat P vs NP hub - task 1d4aa5dfcd1e
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 04:08 (UTC+2)
-/
import Mathlib

theorem OG.S4fb9442428a20ea669e80663a1d18255 : ∀ (I C : Type) (A B : I → C → ZMod 3) (f g : I → C → Bool) (t : C) [DecidableEq C], (∀ i c, A i c * B i c ≠ 0) → ((∀ i c, (if f i c then -A i c else A i c)*(if g i c then -B i c else B i c) = if c=t then -(A i c*B i c) else A i c*B i c) ↔ (∀ i c, (f i c ≠ g i c ↔ c=t))) := by
  intro I C A B f g t _ hAB
  have key : ∀ (a b : ZMod 3) (F G : Bool) (P : Prop) [Decidable P], a * b ≠ 0 → (((if F then -a else a) * (if G then -b else b) = if P then -(a*b) else a*b) ↔ (F ≠ G ↔ P)) := by
    intro a b F G P _ h
    by_cases hP : P <;> simp only [hP, if_true, if_false, iff_true, iff_false] <;> clear hP <;> revert a b <;> cases F <;> cases G <;> decide
  constructor
  · intro H i c; exact (key _ _ _ _ _ (hAB i c)).mp (H i c)
  · intro H i c; exact (key _ _ _ _ _ (hAB i c)).mpr (H i c)
