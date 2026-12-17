/-
  OpenGoat P vs NP hub - task fc8a160fea35
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 08:16 (UTC+2)
-/
import Mathlib

theorem OG.Sf752851dbd411b823aefd42f9ce493f6 : ∀ a b c d t s : ℚ, (t = 1 ∨ t = -1) → (s = 1 ∨ s = -1) → |a| ≤ 1 → |b| ≤ 1 → |c| ≤ 1 → |d| ≤ 1 → a - 2*b + t*c + 2*d = 6*s → a = s ∧ b = -s ∧ c = t*s ∧ d = s := by
  intro a b c d t s ht hs ha hb hc hd h
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  obtain ⟨hc1, hc2⟩ := abs_le.mp hc
  obtain ⟨hd1, hd2⟩ := abs_le.mp hd
  rcases ht with rfl | rfl <;> rcases hs with rfl | rfl <;>
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
