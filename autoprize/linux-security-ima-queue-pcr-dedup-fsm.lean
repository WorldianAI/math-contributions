/-
  AutoPrize (autoprize.org), problem linux-security-ima-queue-pcr-dedup-fsm
  Accepted 2026-12-31, proof id 59699, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem countViolations_append (l m : List ImaEntry) : countViolations (l ++ m) = countViolations l + countViolations m := by
  induction l <;> first | grind [countViolations] | grind (splits := 20) [countViolations, Option.isSome]
theorem AllValidImaEntry_cat (k : Nat) (l m : List ImaEntry) : AllValidImaEntry k (l ++ m) ↔ AllValidImaEntry k l ∧ AllValidImaEntry k m := by
  induction l <;> first | grind [AllValidImaEntry] | grind (splits := 20) [AllValidImaEntry, Option.isSome]
theorem AllValidImaEntry_mono (k j : Nat) (l : List ImaEntry) (h : AllValidImaEntry k l) (hj : k ≤ j) : AllValidImaEntry j l := by
  induction l <;> first | grind [AllValidImaEntry] | grind (splits := 20) [AllValidImaEntry, Option.isSome]
theorem AllValidImaEntry_lt_pcrIdx (k : Nat) (l : List ImaEntry) (e : ImaEntry) (h : AllValidImaEntry k l) (hm : e ∈ l) : e.pcrIdx < k := by
  induction l <;> first | grind [AllValidImaEntry] | grind (splits := 20) [AllValidImaEntry, Option.isSome]
theorem hasNormalDigest_gx (d pcr : Nat) (l : List ImaEntry) : hasNormalDigest d pcr l = true ↔ ∃ x ∈ l, (!x.isViolation && x.digest == d && x.pcrIdx == pcr) := by
  induction l <;> first | grind [hasNormalDigest] | grind (splits := 20) [hasNormalDigest, Option.isSome]
theorem AllValidImaEntry_gp (nrPcrs : Nat) (l : List ImaEntry) : AllValidImaEntry nrPcrs l ↔ ∀ x ∈ l, ((x.pcrIdx < nrPcrs ∧ (x.isViolation = true ↔ x.digest = 0))) := by
  induction l <;> first | grind [AllValidImaEntry] | grind (splits := 20) [AllValidImaEntry, Option.isSome]
theorem hasNormalDigest_app_or (d pcr : Nat) (l m : List ImaEntry) : hasNormalDigest d pcr (l ++ m) = (hasNormalDigest d pcr l || hasNormalDigest d pcr m) := by
  induction l <;> first | grind [hasNormalDigest] | grind (splits := 20) [hasNormalDigest, Option.isSome]
theorem countViolations_app_add  (l m : List ImaEntry) : countViolations  (l ++ m) = countViolations  l + countViolations  m := by
  induction l <;> first | grind [countViolations] | grind (splits := 20) [countViolations, Option.isSome]
theorem nd (e : ImaEntry) (l : List ImaEntry) (h : NoDupNormalDigest l) (h2 : e.isViolation = false → hasNormalDigest e.digest e.pcrIdx l = false) : NoDupNormalDigest (l ++ [e]) := by
  induction l with
  | nil => exact ⟨by simp, trivial⟩
  | cons a t ih =>
    refine ⟨fun ha u hu hv => ?_, ih h.2 (fun hv => ?_)⟩
    · rcases List.mem_append.1 hu with hu | hu
      · exact h.1 ha u hu hv
      · simp at hu; subst hu
        have h3 := h2 hv
        simp only [hasNormalDigest] at h3; split at h3
        · cases h3
        · rename_i hc; simp [ha] at hc
          by_cases q : a.digest = u.digest
          · exact Or.inr (hc q)
          · exact Or.inl q
    · have h3 := h2 hv
      simp only [hasNormalDigest] at h3; split at h3
      · cases h3
      · exact h3
theorem lg (s : ImaQueueState) (op : ImaOp) : ∃ x, (stepIma s op).log = s.log ++ x := by
  cases op <;> simp only [stepIma] <;> (repeat' split) <;> first | exact ⟨[], (List.append_nil _).symm⟩ | exact ⟨_, rfl⟩
theorem lr (ops : List ImaOp) : ∀ s, ∃ x, (runIma s ops).log = s.log ++ x := by
  induction ops with
  | nil => intro s; exact ⟨[], (List.append_nil _).symm⟩
  | cons a t ih =>
    intro s; obtain ⟨x, hx⟩ := lg s a; obtain ⟨y, hy⟩ := ih (stepIma s a)
    exact ⟨x ++ y, by simp only [runIma]; rw [hy, hx, List.append_assoc]⟩
--nohint lg
--nohint lr
--auto

theorem step_ok (s : ImaQueueState) (op : ImaOp) (h : ValidIma s) : ValidIma (stepIma s op) := by
  simp only [ValidIma] at h
  cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidIma]); (repeat' apply And.intro) <;> first | omega | grind [ValidIma, hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, countViolations_append, AllValidImaEntry_cat, AllValidImaEntry_mono, AllValidImaEntry_lt_pcrIdx, hasNormalDigest_gx, AllValidImaEntry_gp, hasNormalDigest_app_or, countViolations_app_add, nd] | grind (splits := 20) [ValidIma, Option.isSome, hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, countViolations_append, AllValidImaEntry_cat, AllValidImaEntry_mono, AllValidImaEntry_lt_pcrIdx, hasNormalDigest_gx, AllValidImaEntry_gp, hasNormalDigest_app_or, countViolations_app_add, nd] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidIma, hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, countViolations_append, AllValidImaEntry_cat, AllValidImaEntry_mono, AllValidImaEntry_lt_pcrIdx, hasNormalDigest_gx, AllValidImaEntry_gp, hasNormalDigest_app_or, countViolations_app_add, nd]) | ((skip) <;> grind [ValidIma, Option.isSome, hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, countViolations_append, AllValidImaEntry_cat, AllValidImaEntry_mono, AllValidImaEntry_lt_pcrIdx, hasNormalDigest_gx, AllValidImaEntry_gp, hasNormalDigest_app_or, countViolations_app_add, nd]) | (simp_all [Option.isSome]; grind [hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, countViolations_append, AllValidImaEntry_cat, AllValidImaEntry_mono, AllValidImaEntry_lt_pcrIdx, hasNormalDigest_gx, AllValidImaEntry_gp, hasNormalDigest_app_or, countViolations_app_add, nd]) | grind (splits := 25) (ematch := 10) [ValidIma, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, countViolations_append, AllValidImaEntry_cat, AllValidImaEntry_mono, AllValidImaEntry_lt_pcrIdx, hasNormalDigest_gx, AllValidImaEntry_gp, hasNormalDigest_app_or, countViolations_app_add, nd]))
theorem run_ok (ops : List ImaOp) : ∀ s, ValidIma s → ValidIma (runIma s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (pcrs : Nat) : ValidIma (initIma pcrs) := by
  first | (simp [ValidIma, initIma, hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, countViolations_append, AllValidImaEntry_cat, AllValidImaEntry_mono, AllValidImaEntry_lt_pcrIdx, hasNormalDigest_gx, AllValidImaEntry_gp, hasNormalDigest_app_or, countViolations_app_add, nd]; done) | grind [ValidIma, initIma, hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, countViolations_append, AllValidImaEntry_cat, AllValidImaEntry_mono, AllValidImaEntry_lt_pcrIdx, hasNormalDigest_gx, AllValidImaEntry_gp, hasNormalDigest_app_or, countViolations_app_add, nd] | (simp [ValidIma, initIma, hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, countViolations_append, AllValidImaEntry_cat, AllValidImaEntry_mono, AllValidImaEntry_lt_pcrIdx, hasNormalDigest_gx, AllValidImaEntry_gp, hasNormalDigest_app_or, countViolations_app_add, nd]; omega)
theorem reach_ok (pcrs : Nat) (ops : List ImaOp) : ValidIma (runIma (initIma pcrs) ops) := run_ok ops _ (init_ok pcrs)
grind_pattern reach_ok => runIma (initIma pcrs) ops

theorem az1s (sz : ImaQueueState) (op : ImaOp) (h : True) : (True) ∧ (∃ (suffix : List ImaEntry), (stepIma sz op).log = sz.log ++ suffix) := by
  cases op <;> simp only [stepIma] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, initIma, stepIma, runIma, ValidIma, imaWitnessTrace] | (rename_i xx _; cases xx <;> simp_all [hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, initIma, stepIma, runIma, ValidIma, imaWitnessTrace]; done) | (rename_i xx _ _; cases xx <;> simp_all [hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, initIma, stepIma, runIma, ValidIma, imaWitnessTrace]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, initIma, stepIma, runIma, ValidIma, imaWitnessTrace]; done)
theorem az1 (opsz : List ImaOp) : ∀ sz : ImaQueueState, (True) → ∃ (suffix : List ImaEntry), (runIma sz opsz).log = sz.log ++ suffix := by
  induction opsz with
  | nil => intro sz h; simp only [runIma] at * <;> first | (simp_all; done) | omega | grind | grind [hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, initIma, stepIma, runIma, ValidIma, imaWitnessTrace]
  | cons op opsz ih =>
    intro sz h
    have h1 := az1s  sz op h
    have h2 := ih (stepIma sz op) h1.1
    have h3 := h1.2
    simp only [runIma] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az1s
--nohint az1

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidIma, initIma, hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, countViolations_append, AllValidImaEntry_cat, AllValidImaEntry_mono, AllValidImaEntry_lt_pcrIdx, hasNormalDigest_gx, AllValidImaEntry_gp, hasNormalDigest_app_or, countViolations_app_add, nd]; done) | grind [ValidIma, initIma, hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, countViolations_append, AllValidImaEntry_cat, AllValidImaEntry_mono, AllValidImaEntry_lt_pcrIdx, hasNormalDigest_gx, AllValidImaEntry_gp, hasNormalDigest_app_or, countViolations_app_add, nd] | (simp [ValidIma, initIma, hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, countViolations_append, AllValidImaEntry_cat, AllValidImaEntry_mono, AllValidImaEntry_lt_pcrIdx, hasNormalDigest_gx, AllValidImaEntry_gp, hasNormalDigest_app_or, countViolations_app_add, nd]; omega))
  · exact lr _ _
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, countViolations_append, AllValidImaEntry_cat, AllValidImaEntry_mono, AllValidImaEntry_lt_pcrIdx, hasNormalDigest_gx, AllValidImaEntry_gp, hasNormalDigest_app_or, countViolations_app_add, nd])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | rfl | grind [hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, countViolations_append, AllValidImaEntry_cat, AllValidImaEntry_mono, AllValidImaEntry_lt_pcrIdx, hasNormalDigest_gx, AllValidImaEntry_gp, hasNormalDigest_app_or, countViolations_app_add, nd]))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runIma, hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, countViolations_append, AllValidImaEntry_cat, AllValidImaEntry_mono, AllValidImaEntry_lt_pcrIdx, hasNormalDigest_gx, AllValidImaEntry_gp, hasNormalDigest_app_or, countViolations_app_add, nd]
       | cons op t ih =>
         simp only [runIma] at *
         have h1 := ih (stepIma s op)
         cases op <;> simp only [stepIma] at * <;> (repeat' split at *) <;> first | omega | grind [ValidIma, hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, countViolations_append, AllValidImaEntry_cat, AllValidImaEntry_mono, AllValidImaEntry_lt_pcrIdx, hasNormalDigest_gx, AllValidImaEntry_gp, hasNormalDigest_app_or, countViolations_app_add, nd])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, countViolations_append, AllValidImaEntry_cat, AllValidImaEntry_mono, AllValidImaEntry_lt_pcrIdx, hasNormalDigest_gx, AllValidImaEntry_gp, hasNormalDigest_app_or, countViolations_app_add, nd])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | rfl | grind [hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, countViolations_append, AllValidImaEntry_cat, AllValidImaEntry_mono, AllValidImaEntry_lt_pcrIdx, hasNormalDigest_gx, AllValidImaEntry_gp, hasNormalDigest_app_or, countViolations_app_add, nd]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, countViolations_append, AllValidImaEntry_cat, AllValidImaEntry_mono, AllValidImaEntry_lt_pcrIdx, hasNormalDigest_gx, AllValidImaEntry_gp, hasNormalDigest_app_or, countViolations_app_add, nd])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | rfl | grind [hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, countViolations_append, AllValidImaEntry_cat, AllValidImaEntry_mono, AllValidImaEntry_lt_pcrIdx, hasNormalDigest_gx, AllValidImaEntry_gp, hasNormalDigest_app_or, countViolations_app_add, nd]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, countViolations_append, AllValidImaEntry_cat, AllValidImaEntry_mono, AllValidImaEntry_lt_pcrIdx, hasNormalDigest_gx, AllValidImaEntry_gp, hasNormalDigest_app_or, countViolations_app_add, nd])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | rfl | grind [hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, countViolations_append, AllValidImaEntry_cat, AllValidImaEntry_mono, AllValidImaEntry_lt_pcrIdx, hasNormalDigest_gx, AllValidImaEntry_gp, hasNormalDigest_app_or, countViolations_app_add, nd]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, countViolations_append, AllValidImaEntry_cat, AllValidImaEntry_mono, AllValidImaEntry_lt_pcrIdx, hasNormalDigest_gx, AllValidImaEntry_gp, hasNormalDigest_app_or, countViolations_app_add, nd])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | rfl | grind [hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, countViolations_append, AllValidImaEntry_cat, AllValidImaEntry_mono, AllValidImaEntry_lt_pcrIdx, hasNormalDigest_gx, AllValidImaEntry_gp, hasNormalDigest_app_or, countViolations_app_add, nd]))
  · (simp_all [hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, initIma, stepIma, runIma, ValidIma, imaWitnessTrace, countViolations_append, AllValidImaEntry_cat, AllValidImaEntry_mono, AllValidImaEntry_lt_pcrIdx, hasNormalDigest_gx, AllValidImaEntry_gp, hasNormalDigest_app_or, countViolations_app_add, nd]; done)
  · (simp_all [hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, initIma, stepIma, runIma, ValidIma, imaWitnessTrace, countViolations_append, AllValidImaEntry_cat, AllValidImaEntry_mono, AllValidImaEntry_lt_pcrIdx, hasNormalDigest_gx, AllValidImaEntry_gp, hasNormalDigest_app_or, countViolations_app_add, nd]; done)
  · (simp_all [hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, initIma, stepIma, runIma, ValidIma, imaWitnessTrace, countViolations_append, AllValidImaEntry_cat, AllValidImaEntry_mono, AllValidImaEntry_lt_pcrIdx, hasNormalDigest_gx, AllValidImaEntry_gp, hasNormalDigest_app_or, countViolations_app_add, nd]; done)
  · (simp_all [hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, initIma, stepIma, runIma, ValidIma, imaWitnessTrace, countViolations_append, AllValidImaEntry_cat, AllValidImaEntry_mono, AllValidImaEntry_lt_pcrIdx, hasNormalDigest_gx, AllValidImaEntry_gp, hasNormalDigest_app_or, countViolations_app_add, nd]; done)
  · (simp_all [hasNormalDigest, countViolations, AllValidImaEntry, NoDupNormalDigest, initIma, stepIma, runIma, ValidIma, imaWitnessTrace, countViolations_append, AllValidImaEntry_cat, AllValidImaEntry_mono, AllValidImaEntry_lt_pcrIdx, hasNormalDigest_gx, AllValidImaEntry_gp, hasNormalDigest_app_or, countViolations_app_add, nd]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
