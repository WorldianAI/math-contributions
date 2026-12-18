/-
  OpenGoat P vs NP hub - task 87f5b9dc289e
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-17 18:13 (UTC+2)
-/
import Mathlib

theorem OG.S42e9d75b111aef5ed08f5376d6d53346 : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Colorable 3 ↔ ∃ x y : Fin n → ZMod 2, (∀ v, x v * y v = 0) ∧ ∀ u v, G.Adj u v → (x u + x v + 1) * (y u + y v + 1) = 0 := by
  intro n G
  have hf : ∀ a b c d : ZMod 2, a*b=0 → c*d=0 → (a+c+1)*(b+d+1)=0 → (if a = 1 then (1 : Fin 3) else if b = 1 then 2 else 0) ≠ (if c = 1 then (1 : Fin 3) else if d = 1 then 2 else 0) := by decide
  have h1 : ∀ t : Fin 3, (if t = 1 then (1 : ZMod 2) else 0) * (if t = 2 then (1 : ZMod 2) else 0) = 0 := by decide
  have h2 : ∀ s t : Fin 3, s ≠ t → ((if s = 1 then (1 : ZMod 2) else 0) + (if t = 1 then (1 : ZMod 2) else 0) + 1) * ((if s = 2 then (1 : ZMod 2) else 0) + (if t = 2 then (1 : ZMod 2) else 0) + 1) = 0 := by decide
  constructor
  · rintro ⟨C⟩
    exact ⟨fun v => if C v = 1 then 1 else 0, fun v => if C v = 2 then 1 else 0, fun v => h1 _, fun u v huv => h2 _ _ (C.valid huv)⟩
  · rintro ⟨x, y, hxy, he⟩
    exact ⟨SimpleGraph.Coloring.mk (fun v => if x v = 1 then (1 : Fin 3) else if y v = 1 then 2 else 0) (fun {u v} huv => hf _ _ _ _ (hxy u) (hxy v) (he u v huv))⟩
