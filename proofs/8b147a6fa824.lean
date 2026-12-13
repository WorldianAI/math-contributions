/-
  OpenGoat P vs NP hub - task 8b147a6fa824
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 14:46 (UTC+2)
-/
import Mathlib

theorem OG.Se6b80d99adbbba648f65c0490cb6d7ca : ∀ (W L : List ℕ), ∀ b, (∀ x ∈ L, x ≤ b) → ∀ y ∈ (W.foldl (fun S w => S ++ S.map (fun x => x + w)) L), y ≤ b+W.sum := by
  intro W
  induction W with
  | nil => intro L b hL y hy; simpa using hL y hy
  | cons w W ih =>
    intro L b hL y hy
    simp only [List.foldl_cons] at hy
    have h := ih (L ++ L.map (fun x => x + w)) (b + w) (by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · have := hL x h; omega
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h; have := hL z hz; omega) y hy
    simp only [List.sum_cons]; omega
