/-
  OpenGoat P vs NP hub - task 17fd634f9222
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 23:22 (UTC+2)
-/
import Mathlib
import PEqualNP.Defs.Search
import PEqualNP.Defs.ProofComplexity

theorem OG.S4ad22f529d687d3efa427c47e022bffd : ∀ (f h : PEqualNP.Search.CNF), let g := (f.map (fun c => c.map (fun l => (2*l.1,l.2)))) ++ (h.map (fun c => c.map (fun l => (2*l.1+1,l.2)))); ∀ σ : PEqualNP.Search.Assignment, PEqualNP.Search.CNF.eval σ g = true → PEqualNP.Search.CNF.eval (fun j => σ (2*j+1)) h = true := by
  intro f h
  dsimp only
  intro σ hg
  simp only [PEqualNP.Search.CNF.eval, PEqualNP.Search.Clause.eval, PEqualNP.Search.Literal.eval, List.all_append, List.all_map, List.any_map, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Function.comp_def] at hg ⊢
  intro c hc
  obtain ⟨l, hl, e⟩ := hg.2 c hc
  exact ⟨l, hl, e⟩
