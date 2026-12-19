/-
  OpenGoat P vs NP hub - task faa6f524cac1
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-18 19:34 (UTC+2)
-/
import Mathlib

theorem OG.S9df4ff340a5acb8fe8e7d70513a48032 : ∀ k : ℕ, 2 ≤ k → ∀ A : Option (Fin k × Fin 3) → Option (Fin k × Fin 3) → Prop, (∀ u v, A u v ↔ (∃ i : Fin k, (u = none ∧ v = some (i, 0)) ∨ (u = some (i, 0) ∧ v = none)) ∨ (∃ i : Fin k, ∃ j j2 : Fin 3, u = some (i, j) ∧ v = some (i, j2) ∧ (j.val + 1 = j2.val ∨ j2.val + 1 = j.val))) → ∃ (cv : Option (Fin k × Fin 3) → Fin (k + 1)) (ce : Option (Fin k × Fin 3) → Option (Fin k × Fin 3) → Fin (k + 1)), (∀ u v, A u v → ce u v = ce v u) ∧ (∀ u v, A u v → cv u ≠ cv v) ∧ (∀ u v, A u v → cv u ≠ ce u v) ∧ (∀ u v w, A u v → A u w → v ≠ w → ce u v ≠ ce u w) := by
  intro k hk A hA
  refine ⟨fun u => match u with
      | none => ⟨0, by omega⟩
      | some (i, j) => ⟨if j.val = 0 then (if i.val = 0 then 2 else 1) else if j.val = 1 then i.val + 1 else 0, by
          have := i.isLt; split_ifs <;> omega⟩,
    fun u v => match u, v with
      | none, none => ⟨0, by omega⟩
      | none, some (i, _) => ⟨i.val + 1, by have := i.isLt; omega⟩
      | some (i, _), none => ⟨i.val + 1, by have := i.isLt; omega⟩
      | some (i, j), some (_, j2) => ⟨if j.val = 0 ∨ j2.val = 0 then 0 else (if i.val = 0 then 2 else 1), by
          split_ifs <;> omega⟩, ?_, ?_, ?_, ?_⟩
  · intro u v h
    rw [hA] at h
    rcases u with _ | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ <;> rcases v with _ | ⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩ <;>
      simp at h <;> (try simp only [Fin.ext_iff, Fin.val_zero, Fin.mk.injEq] at h) <;> simp only [Fin.ext_iff] <;> (try dsimp only) <;> (try split_ifs) <;> first | omega | simp
  · intro u v h
    rw [hA] at h
    rcases u with _ | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ <;> rcases v with _ | ⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩ <;>
      simp at h <;> (try simp only [Fin.ext_iff, Fin.val_zero, Fin.mk.injEq] at h) <;> simp only [Fin.ext_iff, ne_eq] <;> (try dsimp only) <;> (try split_ifs) <;> first | omega | simp
  · intro u v h
    rw [hA] at h
    rcases u with _ | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ <;> rcases v with _ | ⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩ <;>
      simp at h <;> (try simp only [Fin.ext_iff, Fin.val_zero, Fin.mk.injEq] at h) <;> simp only [Fin.ext_iff, ne_eq] <;> (try dsimp only) <;> (try split_ifs) <;> first | omega | simp
  · intro u v w h1 h2 hne
    rw [hA] at h1 h2
    rcases u with _ | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ <;> rcases v with _ | ⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩ <;>
      rcases w with _ | ⟨⟨i'', hi''⟩, ⟨j'', hj''⟩⟩ <;>
      simp at h1 h2 hne <;> (try simp only [Fin.ext_iff, Fin.val_zero, Fin.mk.injEq] at h1 h2 hne) <;> simp only [Fin.ext_iff, ne_eq] <;> (try dsimp only) <;> (try split_ifs) <;> first | omega | simp
