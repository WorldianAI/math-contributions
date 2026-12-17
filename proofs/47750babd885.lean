/-
  OpenGoat P vs NP hub - task 47750babd885
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-16 17:46 (UTC+2)
-/
import Mathlib

theorem OG.Sdacaf2b5670bb6959843a1863cdc294e : ∀ (l : List Bool),
let enc := fun (s : List Bool) (j : ℕ) ↦ ((none :: s.reverse.map some)[j]?).join
∀ b : Bool, enc l = fun j ↦ if j = l.length + 1 then none else enc (b :: l) j := by
  intro l enc b
  funext j
  simp only [enc]
  rcases j with _ | k
  · simp
  · simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.getElem?_cons_succ]
    by_cases hk : k < l.length
    · rw [List.getElem?_append_left (by simpa using hk), if_neg (by omega)]
    · by_cases hk2 : k = l.length
      · subst hk2; simp
      · rw [if_neg (by omega), List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
