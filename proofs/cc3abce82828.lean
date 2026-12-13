/-
  OpenGoat P vs NP hub - task cc3abce82828
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 08:21 (UTC+2)
-/
import Mathlib

theorem OG.S3b9afa978791cc42b972de654046d601 : ∀ (m n q d : ℕ) (p : Fin m → Fin n → Fin q) (S : Finset (Fin n → Fin q)) (i : Fin n) (c : Fin q), (∀ x ∈ S, (Finset.univ.filter fun j => p j = x).card = d) → q * (S.filter fun x => x i = c).card = S.card → let A := Finset.univ.filter fun j => p j ∈ S; q * (A.filter fun j => p j i = c).card = A.card := by
  intro m n q d p S i c hd hq A
  show q * ((Finset.univ.filter fun j => p j ∈ S).filter fun j => p j i = c).card = (Finset.univ.filter fun j => p j ∈ S).card
  have hfib : ∀ (T : Finset (Fin n → Fin q)), T ⊆ S → (Finset.univ.filter fun j => p j ∈ T).card = T.card * d := by
    intro T hT
    have hf : ∀ x ∈ T, ((Finset.univ.filter fun j => p j ∈ T).filter fun j => p j = x).card = d := by
      intro x hx
      rw [← hd x (hT hx)]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨by rw [h]; exact hx, h⟩
    have hc := Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter fun j => p j ∈ T) (t := T) (f := p)
      (fun j hj => by simpa using hj)
    rw [hc, Finset.sum_congr rfl hf, Finset.sum_const, smul_eq_mul]
  have e : ((Finset.univ.filter fun j => p j ∈ S).filter fun j => p j i = c) = Finset.univ.filter (fun j => p j ∈ S.filter fun x => x i = c) := by
    ext j
    simp [Finset.mem_filter]
  rw [e, hfib _ (Finset.filter_subset _ _), hfib S (subset_refl _), ← mul_assoc, hq]
