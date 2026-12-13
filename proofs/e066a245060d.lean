/-
  OpenGoat P vs NP hub - task e066a245060d
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 13:38 (UTC+2)
-/
import Mathlib

theorem OGprf_key (n q : ℕ) (run : ((Fin n → Bool) → Bool) → Fin q → (Fin n → Bool))
    (out : ((Fin n → Bool) → Bool) → (Fin n → Bool) → Bool)
    (hc : ∀ f g, (∀ t : Fin q, f (run f t) = g (run f t)) → run g = run f ∧ out g = out f)
    (x : Fin n → Bool) :
    2 * (Finset.univ.filter (fun f : (Fin n → Bool) → Bool => out f x = f x)).card
      ≤ 2 ^ (2 ^ n) + (Finset.univ.filter (fun f : (Fin n → Bool) → Bool => x ∈ Finset.univ.image (run f))).card := by
  classical
  set N := Finset.univ.filter (fun f : (Fin n → Bool) → Bool => x ∉ Finset.univ.image (run f)) with hN
  set Y := Finset.univ.filter (fun f : (Fin n → Bool) → Bool => x ∈ Finset.univ.image (run f)) with hY
  set A := Finset.univ.filter (fun f : (Fin n → Bool) → Bool => out f x = f x) with hA
  let σ : ((Fin n → Bool) → Bool) → ((Fin n → Bool) → Bool) := fun f => Function.update f x (!f x)
  have hσσ : ∀ f, σ (σ f) = f := by
    intro f; funext z; simp only [σ]
    by_cases hz : z = x
    · subst hz; simp
    · simp [Function.update_of_ne hz]
  have hσ : ∀ f ∈ N, run (σ f) = run f ∧ out (σ f) = out f := by
    intro f hf
    apply hc
    intro t
    have hne : run f t ≠ x := by
      intro h; simp only [hN, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      exact hf (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ t))
    simp [σ, Function.update_of_ne hne]
  have hσN : ∀ f ∈ N, σ f ∈ N := by
    intro f hf
    have := (hσ f hf).1
    simp only [hN, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    rwa [this]
  have hσx : ∀ f, σ f x = !f x := by intro f; simp [σ]
  have hbij : (A ∩ N).card = (N \ A).card := by
    apply Finset.card_nbij' σ σ
    · intro f hf
      simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe] at hf
      simp only [Finset.coe_sdiff, Set.mem_diff, Finset.mem_coe]
      refine ⟨hσN f hf.2, ?_⟩
      have h1 := hf.1; simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
      rw [(hσ f hf.2).2, hσx, h1]; cases f x <;> simp
    · intro f hf
      simp only [Finset.coe_sdiff, Set.mem_diff, Finset.mem_coe] at hf
      simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe]
      refine ⟨?_, hσN f hf.1⟩
      have h1 := hf.2; simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
      rw [(hσ f hf.1).2, hσx]; cases h : f x <;> cases h' : out f x <;> simp_all
    · intro f _; exact hσσ f
    · intro f _; exact hσσ f
  have hsplit : (A ∩ N).card + (N \ A).card = N.card := by
    rw [Finset.inter_comm]; exact Finset.card_inter_add_card_sdiff N A
  have hA_le : A.card ≤ (A ∩ N).card + Y.card := by
    calc A.card ≤ (A ∩ N ∪ Y).card := by
          apply Finset.card_le_card; intro f hf
          simp only [Finset.mem_union, Finset.mem_inter, hN, hY, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h : x ∈ Finset.univ.image (run f)
          · exact Or.inr h
          · exact Or.inl ⟨hf, h⟩
      _ ≤ (A ∩ N).card + Y.card := Finset.card_union_le _ _
  have hNY : N.card + Y.card = 2 ^ (2 ^ n) := by
    have h0 : Y.card + N.card = (Finset.univ : Finset ((Fin n → Bool) → Bool)).card := by
      rw [hY, hN]
      first
        | exact Finset.filter_card_add_filter_neg_card_eq_card _
        | exact Finset.card_filter_add_card_filter_not _
        | exact Finset.card_filter_add_card_filter_neg _
    rw [Finset.card_univ] at h0; simp at h0; omega
  omega

theorem OGprf_main (n q : ℕ) (run : ((Fin n → Bool) → Bool) → Fin q → (Fin n → Bool))
    (out : ((Fin n → Bool) → Bool) → (Fin n → Bool) → Bool)
    (hc : ∀ f g, (∀ t : Fin q, f (run f t) = g (run f t)) → run g = run f ∧ out g = out f) :
    2 * (∑ f : (Fin n → Bool) → Bool, (Finset.univ.filter (fun x : Fin n → Bool => out f x = f x)).card) ≤ 2 ^ (2 ^ n) * (2 ^ n + q) := by
  classical
  have swap1 : (∑ f : (Fin n → Bool) → Bool, (Finset.univ.filter (fun x : Fin n → Bool => out f x = f x)).card)
      = ∑ x : Fin n → Bool, (Finset.univ.filter (fun f : (Fin n → Bool) → Bool => out f x = f x)).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  have swap2 : (∑ x : Fin n → Bool, (Finset.univ.filter (fun f : (Fin n → Bool) → Bool => x ∈ Finset.univ.image (run f))).card)
      = ∑ f : (Fin n → Bool) → Bool, (Finset.univ.image (run f)).card := by
    simp only [Finset.card_filter]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro f _
    rw [← Finset.card_filter]; congr 1; ext x; simp
  have hq : ∀ f : (Fin n → Bool) → Bool, (Finset.univ.image (run f)).card ≤ q :=
    fun f => Finset.card_image_le.trans (by simp)
  rw [swap1, Finset.mul_sum]
  calc ∑ x : Fin n → Bool, 2 * (Finset.univ.filter (fun f : (Fin n → Bool) → Bool => out f x = f x)).card
      ≤ ∑ x : Fin n → Bool, (2 ^ (2 ^ n) + (Finset.univ.filter (fun f : (Fin n → Bool) → Bool => x ∈ Finset.univ.image (run f))).card) :=
        Finset.sum_le_sum (fun x _ => OGprf_key n q run out hc x)
    _ = 2 ^ n * 2 ^ (2 ^ n) + ∑ f : (Fin n → Bool) → Bool, (Finset.univ.image (run f)).card := by
        rw [Finset.sum_add_distrib, swap2]; simp
    _ ≤ 2 ^ n * 2 ^ (2 ^ n) + ∑ _f : (Fin n → Bool) → Bool, q := by
        gcongr with f; exact hq f
    _ = 2 ^ (2 ^ n) * (2 ^ n + q) := by simp; ring

theorem OG.S8b3af3c0bb8adf7f5605cc9b015a3044 : ∀ (n q : ℕ) (run : ((Fin n → Bool) → Bool) → Fin q → (Fin n → Bool)) (out : ((Fin n → Bool) → Bool) → (Fin n → Bool) → Bool), (∀ f g, (∀ t : Fin q, f (run f t) = g (run f t)) → run g = run f ∧ out g = out f) → 2 * (∑ f : (Fin n → Bool) → Bool, (Finset.univ.filter (fun x : Fin n → Bool => out f x = f x)).card) ≤ 2 ^ (2 ^ n) * (2 ^ n + q) := by
  intro n q run out hc
  exact OGprf_main n q run out hc
