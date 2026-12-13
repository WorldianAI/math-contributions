/-
  OpenGoat P vs NP hub - task 0ac879499f91
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 18:16 (UTC+2)
-/
import Mathlib

theorem OG.Sbd77aea17cee43bcd13ecceda93a8079 : ∀ n : ℕ, let V := Fin n → ℚ; ∀ (D : Module.End ℚ V) (a h : ℕ), let G := fun i : ℕ => D ^ (a + h*i); ∀ (x : V) (j : ℕ), ∃ w : Fin n → ℚ, G j x = ∑ i : Fin n, w i • G i.val x := by
  intro n V D a h G x j
  have hG : ∀ i, G i x = ((D^h)^i) ((D^a) x) := by
    intro i
    simp only [G]
    rw [← pow_mul, show a + h*i = h*i + a by ring, pow_add]
    rfl
  simp only [hG]
  generalize D^h = E
  generalize (D^a) x = y
  have hc0 : Polynomial.aeval E E.charpoly = 0 := LinearMap.aeval_self_charpoly E
  have hdeg : E.charpoly.natDegree = n := by rw [LinearMap.charpoly_natDegree]; simp [V]
  have hmon : E.charpoly.Monic := LinearMap.charpoly_monic E
  have hcn : E.charpoly.coeff n = 1 := by have hh := hmon.coeff_natDegree; rwa [hdeg] at hh
  have pw : ∀ m k, (E^m) ((E^k) y) = (E^(m+k)) y := by intro m k; rw [pow_add]; rfl
  have hvec : ∀ m, (E^(m+n)) y = - ∑ k ∈ Finset.range n, E.charpoly.coeff k • (E^(m+k)) y := by
    intro m
    have h1 : (E^m) ((Polynomial.aeval E E.charpoly) y) = 0 := by rw [hc0]; simp
    rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ] at h1
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_add, map_sum, map_smul, pw] at h1
    rw [hcn, one_smul] at h1
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact h1
  have hmem : ∀ j, (E^j) y ∈ Submodule.span ℚ (Set.range fun i : Fin n => (E^(i:ℕ)) y) := by
    intro j
    refine Nat.strong_induction_on j ?_
    intro j ih
    by_cases hj : j < n
    · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    · have hm : j = (j-n)+n := by omega
      rw [hm, hvec]
      apply Submodule.neg_mem
      apply Submodule.sum_mem
      intro k hk
      apply Submodule.smul_mem
      exact ih _ (by simp at hk; omega)
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hmem j)
  exact ⟨w, hw.symm⟩
