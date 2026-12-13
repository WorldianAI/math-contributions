/-
  OpenGoat P vs NP hub - task ee038dc7a988
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 14:58 (UTC+2)
-/
import Mathlib

theorem OGW_hit : ∀ (n K L len : ℕ) (adj : Fin n → Fin n → Bool) (f : Equiv.Perm (Fin n)) (p : Fin (len + 1) → Fin n), (∀ u v, adj u v = true → (f u).val ≤ (f v).val + K ∧ (f v).val ≤ (f u).val + K) → (∀ (i : ℕ) (hi : i < len), adj (p ⟨i, Nat.lt_succ_of_lt hi⟩) (p ⟨i + 1, Nat.succ_lt_succ hi⟩) = true) → (f (p ⟨0, Nat.zero_lt_succ len⟩)).val < L → L + K ≤ (f (p ⟨len, Nat.lt_succ_self len⟩)).val → ∃ t : Fin (len + 1), L ≤ (f (p t)).val ∧ (f (p t)).val < L + K  := by
  intro n K L len adj f p hK hp h0 hlen
  by_contra hne
  push_neg at hne
  have key : ∀ m (hm : m ≤ len), (f (p ⟨m, Nat.lt_succ_of_le hm⟩)).val < L := by
    intro m
    induction m with
    | zero => intro _; exact h0
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := (hK _ _ (hp m (by omega))).2
      have h3 := hne ⟨m + 1, Nat.lt_succ_of_le hm⟩
      by_contra h4
      push_neg at h4
      have := h3 h4
      omega
  have := key len le_rfl
  omega

theorem OG.S8b4b6fcc2f6819307d84200f2d8bb7b3 : ∀ (n K L len : ℕ) (adj : Fin n → Fin n → Bool) (f : Equiv.Perm (Fin n)) (p : Fin (len + 1) → Fin n), (∀ u v, adj u v = true → (f u).val ≤ (f v).val + K ∧ (f v).val ≤ (f u).val + K) → (∀ (i : ℕ) (hi : i < len), adj (p ⟨i, Nat.lt_succ_of_lt hi⟩) (p ⟨i + 1, Nat.succ_lt_succ hi⟩) = true) → (f (p ⟨0, Nat.zero_lt_succ len⟩)).val < L → L + K ≤ (f (p ⟨len, Nat.lt_succ_self len⟩)).val → ∃ t : Fin (len + 1), L ≤ (f (p t)).val ∧ (f (p t)).val < L + K := by
  exact OGW_hit
