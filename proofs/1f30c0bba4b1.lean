/-
  OpenGoat P vs NP hub - task 1f30c0bba4b1
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-20 05:33 (UTC+2)
-/
import Mathlib

theorem OG.S824d11dcdcdf9919a063b709f47cdc3e : ∀ (w : List Bool) (n k : ℕ), let U := fun o m : ℕ ↦ (List.finRange m).all (fun i ↦ w[o + i.val]? == some true) && (w[o + m]? == some false); let F := fun o : ℕ ↦ (List.range w.length).find? (U o); let P := (F 0).bind (fun a ↦ (F (a+1)).map (fun b ↦ (a,b))); P = some (n,k) → w.length = n+1+k+1+n*n → w = List.replicate n true ++ [false] ++ List.replicate k true ++ [false] ++ w.drop (n+1+k+1) ∧ (w.drop (n+1+k+1)).length = n*n := by
  intro w n k U F P hP hlen
  simp only [P, F, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hP
  obtain ⟨a, ha, b, hb, rfl, rfl⟩ := hP
  have h1 := List.find?_some ha
  have h2 := List.find?_some hb
  simp only [U, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h1 h2
  refine ⟨?_, by simp; omega⟩
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_append, List.length_append, List.length_replicate, List.length_singleton, List.getElem?_replicate, List.getElem?_drop, List.getElem?_singleton]
  split_ifs with c1 c2 c3 c4 c5 c6 c7 c8
  all_goals first
    | (have := h1.1 ⟨i, by omega⟩; simpa using this)
    | (have := h1.2; rw [show i = 0 + a by omega]; simpa using this)
    | (have := h2.1 ⟨i - (a+1), by omega⟩; rw [show i = a + 1 + (i - (a+1)) by omega]; simpa using this)
    | (have := h2.2; rw [show i = a + 1 + b by omega]; simpa using this)
    | (congr 1; omega)
