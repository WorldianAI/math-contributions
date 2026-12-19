/-
  OpenGoat P vs NP hub - task 25f68cc1b9cc
  Points: 60
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-19 03:20 (UTC+2)
-/
import Mathlib

theorem OG.Sfe3d0130a2e8260b96056c280fcc8c6a : ∀ k : Nat, ∃ (n : Nat) (G : SimpleGraph (Fin n)), (∀ a b c : Fin n, G.Adj a b → G.Adj b c → ¬ G.Adj a c) ∧ ¬ ∃ col : Fin n → Fin k, ∀ u v : Fin n, G.Adj u v → col u ≠ col v := by
  intro k
  set N := 2 ^ k + 1 with hN
  let e : Fin N × Fin N ≃ Fin (N * N) := finProdFinEquiv
  let G : SimpleGraph (Fin (N * N)) := SimpleGraph.fromRel (fun a b =>
    (e.symm a).1.val < (e.symm a).2.val ∧ (e.symm a).2.val = (e.symm b).1.val ∧
      (e.symm b).1.val < (e.symm b).2.val)
  refine ⟨N * N, G, ?_, ?_⟩
  · intro a b c hab hbc hac
    simp only [G, SimpleGraph.fromRel_adj] at hab hbc hac
    rcases hab with ⟨_, h1 | h1⟩ <;> rcases hbc with ⟨_, h2 | h2⟩ <;>
      rcases hac with ⟨_, h3 | h3⟩ <;> omega
  · rintro ⟨col, hcol⟩
    let S : Fin N → Finset (Fin k) := fun i =>
      Finset.univ.filter (fun c => ∃ j : Fin N, i < j ∧ col (e (i, j)) = c)
    have key : ∀ i j : Fin N, i < j → S i ≠ S j := by
      intro i j hij h
      have hm : col (e (i, j)) ∈ S i := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨j, hij, rfl⟩
      rw [h] at hm
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      obtain ⟨l, hjl, hl⟩ := hm
      have adj : G.Adj (e (i, j)) (e (j, l)) := by
        simp only [G, SimpleGraph.fromRel_adj, Equiv.symm_apply_apply]
        refine ⟨fun h => ?_, Or.inl ⟨by simpa [e] using hij, by simp [e], by simpa [e] using hjl⟩⟩
        have := congrArg e.symm h
        simp only [Equiv.symm_apply_apply, Prod.mk.injEq] at this
        exact absurd this.1 (ne_of_lt hij)
      exact hcol _ _ adj hl.symm
    have inj : Function.Injective S := by
      intro i j h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact key i j hlt h
      · exact key j i hlt h.symm
    have := Fintype.card_le_of_injective S inj
    simp only [Fintype.card_fin, Fintype.card_finset] at this
    omega
