/-
  OpenGoat P vs NP hub - task 37afe8b58e17
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 13:56 (UTC+2)
-/
import Mathlib

theorem OG.S5454a4ed2a29cb9423952282708eddd3 : ∀ (m n₁ n₂ C : ℕ) (N₁ E₁ S₁ W₁ : Fin (m + 1) → Fin (n₁ + 1) → Fin (C + 1)) (N₂ E₂ S₂ W₂ : Fin (m + 1) → Fin (n₂ + 1) → Fin (C + 1)), (∀ r, W₁ r 0 = 0 ∧ E₂ r (Fin.last n₂) = 0 ∧ E₁ r (Fin.last n₁) = W₂ r 0) → (∀ c, N₁ 0 c = 0 ∧ S₁ (Fin.last m) c = 0) → (∀ c, N₂ 0 c = 0 ∧ S₂ (Fin.last m) c = 0) → (∀ (r : Fin (m + 1)) (c : Fin n₁), E₁ r c.castSucc = W₁ r c.succ) → (∀ (r : Fin (m + 1)) (c : Fin n₂), E₂ r c.castSucc = W₂ r c.succ) → (∀ (r : Fin m) (c : Fin (n₁ + 1)), S₁ r.castSucc c = N₁ r.succ c) → (∀ (r : Fin m) (c : Fin (n₂ + 1)), S₂ r.castSucc c = N₂ r.succ c) → ∃ N E S W : Fin (m + 1) → Fin (n₁ + n₂ + 2) → Fin (C + 1), (∀ r, W r 0 = 0 ∧ E r (Fin.last (n₁ + n₂ + 1)) = 0) ∧ (∀ c, N 0 c = 0 ∧ S (Fin.last m) c = 0) ∧ (∀ (r : Fin (m + 1)) (c : Fin (n₁ + n₂ + 1)), E r c.castSucc = W r c.succ) ∧ (∀ (r : Fin m) (c : Fin (n₁ + n₂ + 2)), S r.castSucc c = N r.succ c) := by
  intro m n₁ n₂ C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩
