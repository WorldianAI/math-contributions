/-
  OpenGoat P vs NP hub - task 31423683811e
  Points: 84
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 01:56 (UTC+2)
-/
import Mathlib

theorem OG.S02b28293ad323a51b24e4f0f90b87c23 : ∀ (K : Type) [Field K] (m : ℕ) (U : Submodule K (Fin m → K)),
Module.finrank K U + 2 ≤ m → ∃ i j : Fin m, i ≠ j ∧
∀ z ∈ U, (∀ r, r ≠ i → r ≠ j → z r = 0) → z = 0 := by
  intro K _ m U hdim
  classical
  let e : Fin m → (Fin m → K) := fun i => Pi.single i 1
  -- some basis vector lies outside U
  have hex : ∃ i0, e i0 ∉ U := by
    by_contra h
    push_neg at h
    have htop : (⊤ : Submodule K (Fin m → K)) ≤ U := by
      rw [← (Pi.basisFun K (Fin m)).span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simpa [e] using h i
    have := Submodule.finrank_mono htop
    rw [finrank_top, Module.finrank_fin_fun] at this
    omega
  obtain ⟨i0, hi0⟩ := hex
  by_contra hcon
  push_neg at hcon
  let S := U ⊔ Submodule.span K {e i0}
  have hall : ∀ j, e j ∈ S := by
    intro j
    by_cases hj : j = i0
    · subst hj; exact Submodule.mem_sup_right (Submodule.subset_span rfl)
    obtain ⟨z, hzU, hsupp, hz0⟩ := hcon i0 j (Ne.symm hj)
    set a := z i0 with ha
    set b := z j with hb
    have hzdec : z = a • e i0 + b • e j := by
      funext r
      by_cases hr0 : r = i0
      · subst hr0; simp [e, Pi.single_apply, Ne.symm hj, hj]; exact ha.symm
      · by_cases hrj : r = j
        · subst hrj; simp [e, Pi.single_apply, hr0]; exact hb.symm
        · simp [e, Pi.single_apply, hr0, hrj, hsupp r hr0 hrj]
    have hzj : b ≠ 0 := by
      intro hzj
      rw [hzj, zero_smul, add_zero] at hzdec
      have hzi : a ≠ 0 := by
        intro h; apply hz0; rw [hzdec, h, zero_smul]
      apply hi0
      have : e i0 = a⁻¹ • z := by rw [hzdec, smul_smul, inv_mul_cancel₀ hzi, one_smul]
      rw [this]; exact U.smul_mem _ hzU
    have : e j = b⁻¹ • (z - a • e i0) := by
      conv_rhs => rw [hzdec]
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hzj, one_smul]
    rw [this]
    apply S.smul_mem
    apply S.sub_mem (Submodule.mem_sup_left hzU)
    exact S.smul_mem _ (Submodule.mem_sup_right (Submodule.subset_span rfl))
  have htop : (⊤ : Submodule K (Fin m → K)) ≤ S := by
    rw [← (Pi.basisFun K (Fin m)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simpa [e] using hall i
  have h1 : m ≤ Module.finrank K (U ⊔ Submodule.span K {e i0} : Submodule K (Fin m → K)) := by
    have := Submodule.finrank_mono htop
    rw [finrank_top, Module.finrank_fin_fun] at this
    exact this
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span K {e i0})
  have h3 : Module.finrank K (Submodule.span K {e i0}) = 1 :=
    finrank_span_singleton (by intro h; apply hi0; rw [h]; exact U.zero_mem)
  omega
