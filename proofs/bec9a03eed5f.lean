/-
  OpenGoat P vs NP hub - task bec9a03eed5f
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-18 16:38 (UTC+2)
-/
import Mathlib

theorem OG.Sd104f00f683a650c92de5c62b706d153 : ∀ n : ℕ, 3 ∣ n + 3 → ∃ cv ce : Fin (n + 3) → Fin 3, ∀ i : Fin (n + 3), cv i ≠ cv (i + 1) ∧ ce i ≠ ce (i + 1) ∧ cv i ≠ ce i ∧ cv (i + 1) ≠ ce i := by
  intro n h
  refine ⟨fun i => ⟨i.val % 3, Nat.mod_lt _ (by norm_num)⟩, fun i => ⟨(i.val + 2) % 3, Nat.mod_lt _ (by norm_num)⟩, fun i => ?_⟩
  have e1 : ((1 : Fin (n + 3)) : ℕ) = 1 := Fin.val_one (n + 1)
  have h1 : ((i + 1 : Fin (n + 3)) : ℕ) % 3 = (i.val + 1) % 3 := by
    rw [Fin.val_add, e1, Nat.mod_mod_of_dvd _ h]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [ne_eq, Fin.ext_iff] <;> omega
