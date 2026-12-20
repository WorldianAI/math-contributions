/-
  OpenGoat P vs NP hub - task eefea74db99a
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-20 05:48 (UTC+2)
-/
import Mathlib

theorem OG.Sf5e6fa672a7e2c1cbc78915268b57248 : ∀ (n k : ℕ) (S : ℕ → Finset (Fin n)) (v : ℕ → Fin n), (∀ i, i + 1 ≤ k → v i ∈ S i ∧ S (i+1) = (S i).erase (v i)) → 2 * (∑ i ∈ Finset.range k, (S (i+1)).card) + (S k).card * ((S k).card - 1) = (S 0).card * ((S 0).card - 1) := by
  intro n k S v h
  have aux : ∀ x : ℕ, 2 * x + x * (x - 1) = (x + 1) * (x + 1 - 1) := by
    intro x; cases x with
    | zero => simp
    | succ y => simp only [Nat.add_sub_cancel]; ring
  have key : ∀ m, m ≤ k → 2 * (∑ i ∈ Finset.range m, (S (i+1)).card) + (S m).card * ((S m).card - 1) = (S 0).card * ((S 0).card - 1) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      obtain ⟨hv, he⟩ := h m hm
      have hc : (S (m+1)).card + 1 = (S m).card := by rw [he]; exact Finset.card_erase_add_one hv
      have ha := aux (S (m+1)).card
      rw [hc] at ha
      rw [Finset.sum_range_succ]
      linarith
  exact key k le_rfl
