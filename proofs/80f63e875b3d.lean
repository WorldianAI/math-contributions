/-
  OpenGoat P vs NP hub - task 80f63e875b3d
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 23:27 (UTC+2)
-/
import Mathlib
import PEqualNP.Defs.Search
import PEqualNP.Defs.ProofComplexity

theorem OG.S0da73e6cd9e5a7903e71f3a2576cafb8 : ∀ (f h : PEqualNP.Search.CNF), let g := (f.map (fun c => c.map (fun l => (2*l.1,l.2)))) ++ (h.map (fun c => c.map (fun l => (2*l.1+1,l.2)))); ∀ n, (∀ c ∈ f, ∀ l ∈ c, l.1 < n) → (∀ c ∈ h, ∀ l ∈ c, l.1 < n) → ∀ c ∈ g, ∀ l ∈ c, l.1 < 2*n := by
  intro f h
  dsimp only
  intro n hf hh c hc l hl
  simp only [List.mem_append, List.mem_map] at hc
  rcases hc with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩ <;> simp only [List.mem_map] at hl <;>
    obtain ⟨l', hl', rfl⟩ := hl
  · have := hf c' hc' l' hl'; simp only; omega
  · have := hh c' hc' l' hl'; simp only; omega
