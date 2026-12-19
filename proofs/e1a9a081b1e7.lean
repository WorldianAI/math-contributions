/-
  OpenGoat P vs NP hub - task e1a9a081b1e7
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-18 18:47 (UTC+2)
-/
import Mathlib

theorem OG.S4efc7bcc550dcf33d7f81dec7f2c200b : ∀ k : ℕ, ∀ A : Bool × Option (Fin (k+1)) → Bool × Option (Fin (k+1)) → Prop, (∀ u v, A u v ↔ ((u.2 = none ∧ v.2 = none ∧ u.1 ≠ v.1) ∨ (u.1 = v.1 ∧ (u.2 = none ↔ v.2 ≠ none)))) → ∃ (cv : Bool × Option (Fin (k+1)) → Fin (k+3)) (ce : Bool × Option (Fin (k+1)) → Bool × Option (Fin (k+1)) → Fin (k+3)), (∀ u v, A u v → ce u v = ce v u) ∧ (∀ u v, A u v → cv u ≠ cv v) ∧ (∀ u v, A u v → cv u ≠ ce u v) ∧ (∀ u v w, A u v → A u w → v ≠ w → ce u v ≠ ce u w) := by
  intro k A hA
  let g : Bool → Fin (k + 1) → Fin (k + 3) := fun b i =>
    if b then ⟨if i.val = 0 then 1 else i.val + 2, by split_ifs <;> omega⟩ else ⟨i.val + 2, by omega⟩
  refine ⟨fun u => match u with
      | (false, none) => ⟨1, by omega⟩
      | (true, none) => ⟨2, by omega⟩
      | (_, some _) => ⟨0, by omega⟩,
    fun u v => match u, v with
      | (_, none), (_, none) => ⟨0, by omega⟩
      | (b, some i), _ => g b i
      | (_, none), (b, some i) => g b i, ?_, ?_, ?_, ?_⟩
  · intro u v h
    rcases u with ⟨_ | _, _ | i⟩ <;> rcases v with ⟨_ | _, _ | j⟩ <;> rw [hA] at h <;> simp at h <;> rfl
  · intro u v h
    rcases u with ⟨_ | _, _ | i⟩ <;> rcases v with ⟨_ | _, _ | j⟩ <;> rw [hA] at h <;> simp at h <;> simp [Fin.ext_iff]
  · intro u v h
    rcases u with ⟨_ | _, _ | i⟩ <;> rcases v with ⟨_ | _, _ | j⟩ <;> rw [hA] at h <;> simp at h <;>
      dsimp only [g] <;> simp only [ne_eq, Fin.ext_iff, Bool.false_eq_true, ite_true, ite_false] <;> (try split_ifs) <;> first | omega | simp
  · intro u v w h1 h2 hne
    rcases u with ⟨_ | _, _ | i⟩ <;> rcases v with ⟨_ | _, _ | j⟩ <;> rcases w with ⟨_ | _, _ | l⟩ <;>
      rw [hA] at h1 h2 <;> simp at h1 h2 <;>
      simp [Fin.ext_iff] at hne <;>
      dsimp only [g] <;> simp only [ne_eq, Fin.ext_iff, Bool.false_eq_true, ite_true, ite_false] <;>
      (try split_ifs) <;> first | omega | simp
