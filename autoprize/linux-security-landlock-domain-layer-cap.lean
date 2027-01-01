/-
  AutoPrize (autoprize.org), problem linux-security-landlock-domain-layer-cap
  Accepted 2026-12-30, proof id 59500, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem AllLayersValid_append (l m : List LandlockLayer) : AllLayersValid (l ++ m) ↔ AllLayersValid l ∧ AllLayersValid m := by
  induction l <;> first | grind [AllLayersValid] | grind (splits := 20) [AllLayersValid, Option.isSome]
theorem AllLayersValid_cat (l m : List LandlockLayer) : AllLayersValid (l ++ m) ↔ AllLayersValid l ∧ AllLayersValid m := by
  induction l <;> first | grind [AllLayersValid] | grind (splits := 20) [AllLayersValid, Option.isSome]
theorem dom_mono (r : Nat) (ops : List LandlockOp) : ∀ s, domainAllows (runLandlock s ops).layers r = true → domainAllows s.layers r = true := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih =>
    intro s h
    have h1 := ih _ h
    cases a <;> simp only [stepLandlock] at h1 <;> (repeat' split at h1) <;> simp_all [domainAllows]
--nohint dom_mono

theorem step_ok (s : LandlockState) (op : LandlockOp) (h : ValidLandlock s) : ValidLandlock (stepLandlock s op) := by
  simp only [ValidLandlock] at h
  cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidLandlock]); (repeat' apply And.intro) <;> first | omega | grind [ValidLandlock, layerAllows, domainAllows, AllLayersValid, AllLayersValid_append, AllLayersValid_cat] | grind (splits := 20) [ValidLandlock, Option.isSome, layerAllows, domainAllows, AllLayersValid, AllLayersValid_append, AllLayersValid_cat] | (simp_all; done) | (simp_all [Option.isSome]; grind [layerAllows, domainAllows, AllLayersValid, AllLayersValid_append, AllLayersValid_cat])))
theorem run_ok (ops : List LandlockOp) : ∀ s, ValidLandlock s → ValidLandlock (runLandlock s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (ml : Nat) : ValidLandlock (initLandlock ml) := by
  first | (simp [ValidLandlock, initLandlock, layerAllows, domainAllows, AllLayersValid, AllLayersValid_append, AllLayersValid_cat]; done) | grind [ValidLandlock, initLandlock, layerAllows, domainAllows, AllLayersValid, AllLayersValid_append, AllLayersValid_cat] | (simp [ValidLandlock, initLandlock, layerAllows, domainAllows, AllLayersValid, AllLayersValid_append, AllLayersValid_cat]; omega)
theorem reach_ok (ml : Nat) (ops : List LandlockOp) : ValidLandlock (runLandlock (initLandlock ml) ops) := run_ok ops _ (init_ok ml)
grind_pattern reach_ok => runLandlock (initLandlock ml) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidLandlock, initLandlock, layerAllows, domainAllows, AllLayersValid, AllLayersValid_append, AllLayersValid_cat]; done) | grind [ValidLandlock, initLandlock, layerAllows, domainAllows, AllLayersValid, AllLayersValid_append, AllLayersValid_cat] | (simp [ValidLandlock, initLandlock, layerAllows, domainAllows, AllLayersValid, AllLayersValid_append, AllLayersValid_cat]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [layerAllows, domainAllows, AllLayersValid, AllLayersValid_append, AllLayersValid_cat])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | rfl | grind [layerAllows, domainAllows, AllLayersValid, AllLayersValid_append, AllLayersValid_cat]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [layerAllows, domainAllows, AllLayersValid, AllLayersValid_append, AllLayersValid_cat])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | rfl | grind [layerAllows, domainAllows, AllLayersValid, AllLayersValid_append, AllLayersValid_cat]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [layerAllows, domainAllows, AllLayersValid, AllLayersValid_append, AllLayersValid_cat])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | rfl | grind [layerAllows, domainAllows, AllLayersValid, AllLayersValid_append, AllLayersValid_cat]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [layerAllows, domainAllows, AllLayersValid, AllLayersValid_append, AllLayersValid_cat])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | rfl | grind [layerAllows, domainAllows, AllLayersValid, AllLayersValid_append, AllLayersValid_cat]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [layerAllows, domainAllows, AllLayersValid, AllLayersValid_append, AllLayersValid_cat])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | rfl | grind [layerAllows, domainAllows, AllLayersValid, AllLayersValid_append, AllLayersValid_cat]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [layerAllows, domainAllows, AllLayersValid, AllLayersValid_append, AllLayersValid_cat])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | rfl | grind [layerAllows, domainAllows, AllLayersValid, AllLayersValid_append, AllLayersValid_cat]))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runLandlock, layerAllows, domainAllows, AllLayersValid, AllLayersValid_append, AllLayersValid_cat]
       | cons op t ih =>
         simp only [runLandlock] at *
         have h1 := ih (stepLandlock s op)
         cases op <;> simp only [stepLandlock] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLandlock, layerAllows, domainAllows, AllLayersValid, AllLayersValid_append, AllLayersValid_cat])
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runLandlock, layerAllows, domainAllows, AllLayersValid, AllLayersValid_append, AllLayersValid_cat]
       | cons op t ih =>
         simp only [runLandlock] at *
         have h1 := ih (stepLandlock s op)
         cases op <;> simp only [stepLandlock] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLandlock, layerAllows, domainAllows, AllLayersValid, AllLayersValid_append, AllLayersValid_cat])
  · (simp_all [layerAllows, domainAllows, AllLayersValid, initLandlock, stepLandlock, runLandlock, ValidLandlock, landlockWitnessTrace, AllLayersValid_append, AllLayersValid_cat]; done)
  · (simp_all [layerAllows, domainAllows, AllLayersValid, initLandlock, stepLandlock, runLandlock, ValidLandlock, landlockWitnessTrace, AllLayersValid_append, AllLayersValid_cat]; done)
  · grind [ValidLandlock, stepLandlock, layerAllows, domainAllows, AllLayersValid, AllLayersValid_append, AllLayersValid_cat]
  · grind [ValidLandlock, stepLandlock, layerAllows, domainAllows, AllLayersValid, AllLayersValid_append, AllLayersValid_cat]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
