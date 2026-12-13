/-
  OpenGoat P vs NP hub - task 615482c343d5
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 23:32 (UTC+2)
-/
import Mathlib
import PEqualNP.Defs.Search
import PEqualNP.Defs.ProofComplexity

theorem OG.Sbc47f73ef761fcd18d774b1842f382fd : ∀ (f h : PEqualNP.Search.CNF), let g := (f.map (fun c => c.map (fun l => (2*l.1,l.2)))) ++ (h.map (fun c => c.map (fun l => (2*l.1+1,l.2)))); ∀ σ τ : PEqualNP.Search.Assignment, PEqualNP.Search.CNF.eval σ f = true → PEqualNP.Search.CNF.eval τ h = true → PEqualNP.Search.CNF.eval (fun j => if j%2 = 0 then σ (j/2) else τ (j/2)) g = true := by
  intro f h
  dsimp only
  intro σ τ hf hh
  have e0 : ∀ x : ℕ, (2 * x) % 2 = 0 := fun x => by omega
  have e1 : ∀ x : ℕ, (2 * x) / 2 = x := fun x => by omega
  have e2 : ∀ x : ℕ, (2 * x + 1) % 2 = 1 := fun x => by omega
  have e3 : ∀ x : ℕ, (2 * x + 1) / 2 = x := fun x => by omega
  simp only [PEqualNP.Search.CNF.eval, PEqualNP.Search.Clause.eval, PEqualNP.Search.Literal.eval, List.all_append, List.all_map, List.any_map, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Function.comp_def] at hf hh ⊢
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨l, hl, e⟩ := hf c hc
    exact ⟨l, hl, by simpa [e0, e1] using e⟩
  · obtain ⟨l, hl, e⟩ := hh c hc
    exact ⟨l, hl, by simpa [e2, e3] using e⟩
