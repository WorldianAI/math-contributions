/-
  OpenGoat P vs NP hub - task 2b40a92c43c1
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-21 02:31 (UTC+2)
-/
import Mathlib

theorem OG.S532b63f0529bae4419e02dd71d5ad0d8 : ∀ {V : Type} [Fintype V] [DecidableEq V] (m : V → V), Function.Involutive m → (∀ x, m x ≠ x) → ∀ A : Finset V, let c := fun S : Finset V => (S.filter fun x => m x ∉ S).card; c A % 2 = A.card % 2 := by
  intro V _ _ m hm hf A c
  have evn : ∀ (n : ℕ) (A : Finset V), A.card = n → (∀ x ∈ A, m x ∈ A) → Even A.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro A hn hc
      rcases A.eq_empty_or_nonempty with h | ⟨x, hx⟩
      · subst h; simp
      have hmx : m x ∈ A.erase x := Finset.mem_erase.2 ⟨hf x, hc x hx⟩
      set A' := (A.erase x).erase (m x) with hA'
      have hcard : A'.card + 2 = A.card := by
        rw [hA', Finset.card_erase_of_mem hmx, Finset.card_erase_of_mem hx]
        have : 2 ≤ A.card := by
          have := Finset.card_le_card (show ({x, m x} : Finset V) ⊆ A by
            intro y hy; simp at hy; rcases hy with rfl | rfl
            · exact hx
            · exact hc x hx)
          rwa [Finset.card_pair (hf x).symm] at this
        omega
      have hc' : ∀ y ∈ A', m y ∈ A' := by
        intro y hy
        simp only [hA', Finset.mem_erase] at hy ⊢
        obtain ⟨h1, h2, h3⟩ := hy
        refine ⟨fun h => h2 (hm.injective h), fun h => h1 (by rw [← h, hm y]), hc y h3⟩
      have := ih A'.card (by omega) A' rfl hc'
      rw [← hcard]; exact this.add even_two
  have h1 : Even (A.filter fun x => m x ∈ A).card := by
    refine evn _ _ rfl ?_
    intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.2, by rw [hm x]; exact hx.1⟩
  have h2 := Finset.card_filter_add_card_filter_not (s := A) (fun x => m x ∈ A)
  show (A.filter fun x => m x ∉ A).card % 2 = A.card % 2
  obtain ⟨k, hk⟩ := h1
  omega
