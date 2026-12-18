/-
  OpenGoat P vs NP hub - task 40795a3d3449
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-18 01:49 (UTC+2)
-/
import Mathlib

theorem OG.S5070b7e53eef8b0c37880c484260cb67 : open Classical Finset in
∀ {H V : Type} [Fintype H] [Nonempty H] (s : H → V), ∃ g : V, ∀ w : V, #{h | s h = w} ≤ #{h | s h = g} := by
  intro H V _ _ s
  classical
  obtain ⟨g, -, hg⟩ := Finset.exists_max_image (Finset.univ.image s) (fun w => (Finset.univ.filter (fun h => s h = w)).card) (Finset.univ_nonempty.image s)
  refine ⟨g, fun w => ?_⟩
  by_cases hw : w ∈ Finset.univ.image s
  · convert hg w hw
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hw
    simp [hw]
