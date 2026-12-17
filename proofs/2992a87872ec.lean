/-
  OpenGoat P vs NP hub - task 2992a87872ec
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-16 18:10 (UTC+2)
-/
import Mathlib

theorem OG.S8f1b5977267bf689d369d1c6b41c2fe1 : ∀ (n : ℕ) (p : Fin n → Fin n), (∀ i, p (p i) = i) → ∀ x y : Fin n, p x = x → p y = y → x ≠ y → ∀ a b, p a = b → a ≠ b → ∃ q : Fin n → Fin n, (∀ i, q (q i) = i) ∧ q x = a ∧ q y = b ∧ (∀ i, i ≠ x → i ≠ y → i ≠ a → i ≠ b → q i = p i) := by
  intro n p hp x y hx hy hxy a b hab hne
  have hba : p b = a := by rw [← hab, hp]
  have hax : a ≠ x := by intro h; subst h; exact hne (hx.symm.trans hab)
  have hay : a ≠ y := by intro h; subst h; exact hne (hy.symm.trans hab)
  have hbx : b ≠ x := by intro h; subst h; exact hne (hba.symm.trans hx)
  have hby : b ≠ y := by intro h; subst h; exact hne (hba.symm.trans hy)
  let q : Fin n → Fin n := fun i => if i = x then a else if i = a then x else if i = y then b else if i = b then y else p i
  have hpi : ∀ i, i ≠ x → i ≠ y → i ≠ a → i ≠ b → p i ≠ x ∧ p i ≠ y ∧ p i ≠ a ∧ p i ≠ b := by
    intro i h1 h2 h3 h4
    refine ⟨fun h => h1 ?_, fun h => h2 ?_, fun h => h4 ?_, fun h => h3 ?_⟩
    · rw [← hp i, h, hx]
    · rw [← hp i, h, hy]
    · rw [← hp i, h, hab]
    · rw [← hp i, h, hba]
  refine ⟨q, ?_, by simp [q], by simp [q, hxy.symm, hay.symm], ?_⟩
  · intro i
    by_cases h1 : i = x
    · simp [q, h1, hax, hay, hbx, hby, hxy, hne, hax.symm, hay.symm, hbx.symm, hby.symm, hxy.symm, hne.symm]
    by_cases h3 : i = a
    · simp [q, h3, hax, hay, hbx, hby, hxy, hne, hax.symm, hay.symm, hbx.symm, hby.symm, hxy.symm, hne.symm]
    by_cases h2 : i = y
    · simp [q, h2, hax, hay, hbx, hby, hxy, hne, hax.symm, hay.symm, hbx.symm, hby.symm, hxy.symm, hne.symm]
    by_cases h4 : i = b
    · simp [q, h4, hax, hay, hbx, hby, hxy, hne, hax.symm, hay.symm, hbx.symm, hby.symm, hxy.symm, hne.symm]
    obtain ⟨k1, k2, k3, k4⟩ := hpi i h1 h2 h3 h4
    simp [q, h1, h2, h3, h4, k1, k2, k3, k4, hp]
  · intro i h1 h2 h3 h4
    simp [q, h1, h2, h3, h4]
