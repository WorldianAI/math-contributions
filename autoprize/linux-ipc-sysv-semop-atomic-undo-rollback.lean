/-
  AutoPrize (autoprize.org), problem linux-ipc-sysv-semop-atomic-undo-rollback
  Accepted 2026-12-31, proof id 59641, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem set_get (a : SemArray) (i j : SemIdx) (v : Int) : getSem (setSem a i v) j = if j = i then v else getSem a j := by
  cases i <;> cases j <;> simp [getSem, setSem]
theorem batch_ok (M : Int) (ops : List SemBuf) : ∀ v u v' u', (∀ i, 0 ≤ getSem v i ∧ getSem v i ≤ M) → applyBatch M v u ops = some (v', u') → ∀ i, 0 ≤ getSem v' i ∧ getSem v' i ≤ M := by
  induction ops with
  | nil => intro v u v' u' h e; simp [applyBatch] at e; rw [← e.1]; exact h
  | cons o t ih =>
    intro v u v' u' h e
    simp only [applyBatch] at e
    split at e
    · simp at e
    · rename_i a b hab
      refine ih _ _ _ _ ?_ e
      simp only [applyOne] at hab
      split at hab <;> simp at hab
      rename_i hr; simp at hr
      intro i; rw [← hab.1, set_get]; split
      · exact hr
      · exact h i
theorem step_ok (s : SemState) (op : SemAction) (h : ValidSem s) : ValidSem (stepSem s op) := by
  cases op with
  | semopBatch ops =>
    simp only [stepSem]; split
    · rename_i a b hb; exact ⟨h.1, batch_ok _ _ _ _ _ _ h.2 hb⟩
    · exact h
  | exitSem =>
    refine ⟨h.1, ?_⟩
    have h1 := h.1
    intro i; cases i <;> simp only [stepSem, getSem, clampSem, decide_eq_true_eq] <;> (repeat' split) <;> omega
theorem batch_undo (M : Int) (ops : List SemBuf) : ∀ v u v' u', (∀ op ∈ ops, op.undo = true) → applyBatch M v u ops = some (v', u') → ∀ i, getSem v' i + getSem u' i = getSem v i + getSem u i := by
  induction ops with
  | nil => intro v u v' u' _ e; simp [applyBatch] at e; simp [e.1, e.2]
  | cons o t ih =>
    intro v u v' u' h e
    simp only [applyBatch] at e
    split at e
    · simp at e
    · rename_i a b hab
      intro i
      rw [ih _ _ _ _ (fun op ho => h op (List.mem_cons_of_mem _ ho)) e i]
      simp only [applyOne] at hab
      split at hab <;> simp at hab
      have hu := h o List.mem_cons_self
      rw [← hab.1, ← hab.2]; simp only [hu, if_true, set_get]
      split
      · rename_i he; subst he; omega
      · rfl
--nohint batch_ok
--nohint batch_undo
--nohint set_get


theorem run_ok (ops : List SemAction) : ∀ s, ValidSem s → ValidSem (runSem s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ ⟨rfl, by intro i; cases i <;> simp [initSem, getSem, zeroSem]⟩
  · (simp_all [zeroSem, getSem, setSem, applyOne, applyBatch, clampSem, initSem, stepSem, runSem, ValidSem, semWitnessTrace]; done)
  · (simp_all [zeroSem, getSem, setSem, applyOne, applyBatch, clampSem, initSem, stepSem, runSem, ValidSem, semWitnessTrace]; done)
  · (simp_all [zeroSem, getSem, setSem, applyOne, applyBatch, clampSem, initSem, stepSem, runSem, ValidSem, semWitnessTrace]; done)
  · (simp_all [zeroSem, getSem, setSem, applyOne, applyBatch, clampSem, initSem, stepSem, runSem, ValidSem, semWitnessTrace]; done)
  · rename_i s ops v u h1 h2 h3 h4 i
    rw [batch_undo _ _ _ _ _ _ h3 h4 i, h2]
    cases i <;> simp [getSem, zeroSem]
  · rename_i s ops v u h1 h2 h3 h4
    have hb := batch_undo _ _ _ _ _ _ h3 h4
    rw [h2] at hb
    have b0 := hb .s0; have b1 := hb .s1; have b2 := hb .s2
    have v0 := h1.2 .s0; have v1 := h1.2 .s1; have v2 := h1.2 .s2
    simp only [getSem, zeroSem] at b0 b1 b2 v0 v1 v2
    have c : ∀ x, 0 ≤ x → x ≤ s.semvmx → clampSem s.semvmx x = x := by
      intro x a b; simp only [clampSem, decide_eq_true_eq]; (repeat' split) <;> omega
    rw [h2] at h4
    simp only [stepSem, h2, h4]
    rw [c _ (by omega) (by omega), c _ (by omega) (by omega), c _ (by omega) (by omega)]
    rcases hh : s.vals with ⟨a, b, d⟩
    simp only [hh] at *
    simp; omega
  · rfl
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [zeroSem, getSem, setSem, applyOne, applyBatch, clampSem])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSem]) <;> (repeat' split) <;> first | rfl | grind [zeroSem, getSem, setSem, applyOne, applyBatch, clampSem]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [zeroSem, getSem, setSem, applyOne, applyBatch, clampSem])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSem]) <;> (repeat' split) <;> first | rfl | grind [zeroSem, getSem, setSem, applyOne, applyBatch, clampSem]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [zeroSem, getSem, setSem, applyOne, applyBatch, clampSem])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSem]) <;> (repeat' split) <;> first | rfl | grind [zeroSem, getSem, setSem, applyOne, applyBatch, clampSem]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
