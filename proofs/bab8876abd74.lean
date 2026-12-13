/-
  OpenGoat P vs NP hub - task bab8876abd74
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 23:38 (UTC+2)
-/
import Mathlib
import PEqualNP.Defs.Search
import PEqualNP.Defs.ProofComplexity

theorem OG.Sb4f3cd2380522871924b21d09fcd16a3 : ∀ (f h : PEqualNP.Search.CNF), let lift := fun (c : PEqualNP.Search.Clause) => c.map (fun l => (l.1 + 1, l.2)); let left := f.map (fun c => (0, false) :: lift c); let right := h.map (fun c => (0, true) :: lift c); let g := left ++ right; ∀ σ : PEqualNP.Search.Assignment, σ 0 = false → PEqualNP.Search.CNF.eval σ g = true → PEqualNP.Search.CNF.eval (fun j => σ (j+1)) h = true := by
  intro f h
  dsimp only
  intro σ h0 hg
  simp only [PEqualNP.Search.CNF.eval, PEqualNP.Search.Clause.eval, PEqualNP.Search.Literal.eval, List.all_append, List.all_map, List.any_map, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Function.comp_def] at hg ⊢
  intro c hc
  obtain ⟨l, hl, e⟩ := hg.2 c hc
  rcases List.mem_cons.mp hl with rfl | hl'
  · simp [h0] at e
  · simp only [List.mem_map] at hl'
    obtain ⟨l', hl'', rfl⟩ := hl'
    exact ⟨l', hl'', e⟩
