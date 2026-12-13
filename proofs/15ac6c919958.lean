/-
  OpenGoat P vs NP hub - task 15ac6c919958
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 02:36 (UTC+2)
-/
import Mathlib

theorem OG.S758eea84ed8bee78e9e586b9d9434889 : let L := Option (Fin 3) × Bool
let V := Fin 2 → ℤ
let ok := fun (w : List L) => (w.filter fun a => a.1.isNone).length ≤ 1
let bad := fun (i : Fin 3) (w : List L) => ∃ a ∈ w, a.2 = false ∧ a.1 ≠ some i
let F := fun (x y : V) (A B : L → Module.End ℤ V) (C : Fin 3 → V →ₗ[ℤ] V →ₗ[ℤ] ℤ) (i : Fin 3) (w : List L) => C i (w.foldl (fun u a => A a u) x) (w.foldl (fun u a => B a u) y)
let good := fun (f : Fin 3 → List L → ℤ) => ∀ i w, ok w → ¬ bad i w → f i w ≠ 0
let pass := fun (f : Fin 3 → List L → ℤ) (k : ℕ) => ∀ i w, ok w → bad i w → w.length ≤ k → f i w = 0
∀ x y A B C, let f := F x y A B C; good f → pass f 1 → ∀ c : Fin 3 → ℤ, (∀ u v : V, ∑ i, c i * C i u v = 0) → ∀ i, c i = 0 := by
  intro L V ok bad F good pass x y A B C f hg hp c hc i
  have hok : ok [((some i, false) : L)] := by simp [ok]
  have hz : ∀ j, j ≠ i → C j (A (some i, false) x) (B (some i, false) y) = 0 := by
    intro j hj
    have hb : bad j [((some i, false) : L)] := ⟨(some i, false), List.mem_singleton_self _, rfl, by simpa using fun h => hj h.symm⟩
    exact hp j [((some i, false) : L)] hok hb (by simp)
  have hnz : C i (A (some i, false) x) (B (some i, false) y) ≠ 0 := by
    have hb : ¬ bad i [((some i, false) : L)] := by
      rintro ⟨b, hb, _, h1⟩
      rw [List.mem_singleton] at hb
      subst hb
      exact h1 rfl
    exact hg i [((some i, false) : L)] hok hb
  have key := hc (A (some i, false) x) (B (some i, false) y)
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [hz j hj, mul_zero]) (by simp)] at key
  exact (mul_eq_zero.mp key).resolve_right hnz
