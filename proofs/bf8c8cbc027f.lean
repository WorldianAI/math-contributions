/-
  OpenGoat P vs NP hub - task bf8c8cbc027f
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 02:55 (UTC+2)
-/
import Mathlib

theorem OG.Se43da8a9a272fe204471b52d52cdb5fb : ∀ (n m : ℕ) (v : Fin m → Fin 4 → Fin n), (∀ i j, v i = v j → i = j) → m ≤ n^4 := by
  intro n m v hv
  have := Fintype.card_le_of_injective v (fun i j h => hv i j h)
  simpa [Fintype.card_fin, Fintype.card_fun] using this
