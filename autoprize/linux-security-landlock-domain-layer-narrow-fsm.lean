/-
  AutoPrize (autoprize.org), problem linux-security-landlock-domain-layer-narrow-fsm
  Accepted 2026-12-30, proof id 59623, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem ds (s : LandlockState) (op : LandlockOp) (r : Nat) (h : domainAllows (stepLandlock s op).layers r = true) : domainAllows s.layers r = true := by
  cases op <;> simp only [stepLandlock] at h <;> (repeat' split at h) <;> first | exact h | (simp [domainAllows] at h; exact h.2)
theorem dr (r : Nat) (ops : List LandlockOp) : ∀ s, domainAllows (runLandlock s ops).layers r = true → domainAllows s.layers r = true := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ds s a r (ih _ h)
theorem ns (s : LandlockState) (op : LandlockOp) (h : s.noNewPrivs = true) : (stepLandlock s op).noNewPrivs = true := by
  cases op <;> simp only [stepLandlock] <;> (repeat' split) <;> first | exact h | rfl
theorem nr (ops : List LandlockOp) : ∀ s, s.noNewPrivs = true → (runLandlock s ops).noNewPrivs = true := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (ns s a h)
--nohint ds
--nohint dr
--nohint ns
--nohint nr
--auto

theorem step_ok (s : LandlockState) (op : LandlockOp) (h : ValidLandlock s) : ValidLandlock (stepLandlock s op) := by
  simp only [ValidLandlock] at h
  cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidLandlock]); (repeat' apply And.intro) <;> first | omega | grind [ValidLandlock, bitSet, layerAllows, domainAllows, ValidLayer] | grind (splits := 20) [ValidLandlock, Option.isSome, bitSet, layerAllows, domainAllows, ValidLayer] | (simp_all; done) | ((cases hq0 : s.staging) <;> simp_all [Option.isSome] <;> grind [ValidLandlock, bitSet, layerAllows, domainAllows, ValidLayer]) | ((cases hq0 : s.staging) <;> grind [ValidLandlock, Option.isSome, bitSet, layerAllows, domainAllows, ValidLayer]) | (simp_all [Option.isSome]; grind [bitSet, layerAllows, domainAllows, ValidLayer]) | grind (splits := 25) (ematch := 10) [ValidLandlock, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, bitSet, layerAllows, domainAllows, ValidLayer]))
theorem run_ok (ops : List LandlockOp) : ∀ s, ValidLandlock s → ValidLandlock (runLandlock s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (maxL : Nat) : ValidLandlock (initLandlock maxL) := by
  first | (simp [ValidLandlock, initLandlock, bitSet, layerAllows, domainAllows, ValidLayer]; done) | grind [ValidLandlock, initLandlock, bitSet, layerAllows, domainAllows, ValidLayer] | (simp [ValidLandlock, initLandlock, bitSet, layerAllows, domainAllows, ValidLayer]; omega)
theorem reach_ok (maxL : Nat) (ops : List LandlockOp) : ValidLandlock (runLandlock (initLandlock maxL) ops) := run_ok ops _ (init_ok maxL)
grind_pattern reach_ok => runLandlock (initLandlock maxL) ops

theorem az2s (sz : LandlockState) (op : LandlockOp) (h : (sz.noNewPrivs = true)) : (((stepLandlock sz op).noNewPrivs = true)) ∧ ((stepLandlock sz op).noNewPrivs = true) := by
  cases op <;> simp only [stepLandlock] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [bitSet, layerAllows, domainAllows, initLandlock, stepLandlock, runLandlock, ValidLayer, ValidLandlock, landlockWitnessTrace] | (rename_i xx _; cases xx <;> simp_all [bitSet, layerAllows, domainAllows, initLandlock, stepLandlock, runLandlock, ValidLayer, ValidLandlock, landlockWitnessTrace]; done) | (rename_i xx _ _; cases xx <;> simp_all [bitSet, layerAllows, domainAllows, initLandlock, stepLandlock, runLandlock, ValidLayer, ValidLandlock, landlockWitnessTrace]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [bitSet, layerAllows, domainAllows, initLandlock, stepLandlock, runLandlock, ValidLayer, ValidLandlock, landlockWitnessTrace]; done)
theorem az2 (opsz : List LandlockOp) : ∀ sz : LandlockState, ((sz.noNewPrivs = true)) → (runLandlock sz opsz).noNewPrivs = true := by
  induction opsz with
  | nil => intro sz h; simp only [runLandlock] at * <;> first | (simp_all; done) | omega | grind | grind [bitSet, layerAllows, domainAllows, initLandlock, stepLandlock, runLandlock, ValidLayer, ValidLandlock, landlockWitnessTrace]
  | cons op opsz ih =>
    intro sz h
    have h1 := az2s  sz op h
    have h2 := ih (stepLandlock sz op) h1.1
    have h3 := h1.2
    simp only [runLandlock] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az2s
--nohint az2

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidLandlock, initLandlock, bitSet, layerAllows, domainAllows, ValidLayer]; done) | grind [ValidLandlock, initLandlock, bitSet, layerAllows, domainAllows, ValidLayer] | (simp [ValidLandlock, initLandlock, bitSet, layerAllows, domainAllows, ValidLayer]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [bitSet, layerAllows, domainAllows, ValidLayer])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | rfl | grind [bitSet, layerAllows, domainAllows, ValidLayer]))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runLandlock, bitSet, layerAllows, domainAllows, ValidLayer]
       | cons op t ih =>
         simp only [runLandlock] at *
         have h1 := ih (stepLandlock s op)
         cases op <;> simp only [stepLandlock] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLandlock, bitSet, layerAllows, domainAllows, ValidLayer])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [bitSet, layerAllows, domainAllows, ValidLayer])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | rfl | grind [bitSet, layerAllows, domainAllows, ValidLayer]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [bitSet, layerAllows, domainAllows, ValidLayer])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | rfl | grind [bitSet, layerAllows, domainAllows, ValidLayer]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [bitSet, layerAllows, domainAllows, ValidLayer])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | rfl | grind [bitSet, layerAllows, domainAllows, ValidLayer]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [bitSet, layerAllows, domainAllows, ValidLayer])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | rfl | grind [bitSet, layerAllows, domainAllows, ValidLayer]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [bitSet, layerAllows, domainAllows, ValidLayer])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | rfl | grind [bitSet, layerAllows, domainAllows, ValidLayer]))
  · (simp_all [bitSet, layerAllows, domainAllows, initLandlock, stepLandlock, runLandlock, ValidLayer, ValidLandlock, landlockWitnessTrace]; done)
  · (simp_all [bitSet, layerAllows, domainAllows, initLandlock, stepLandlock, runLandlock, ValidLayer, ValidLandlock, landlockWitnessTrace]; done)
  · grind [ValidLandlock, stepLandlock, bitSet, layerAllows, domainAllows, ValidLayer]
  · grind [ValidLandlock, stepLandlock, bitSet, layerAllows, domainAllows, ValidLayer]
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runLandlock, bitSet, layerAllows, domainAllows, ValidLayer]
       | cons op t ih =>
         simp only [runLandlock] at *
         have h1 := ih (stepLandlock s op)
         cases op <;> simp only [stepLandlock] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLandlock, bitSet, layerAllows, domainAllows, ValidLayer])
  · (simp_all [bitSet, layerAllows, domainAllows, initLandlock, stepLandlock, runLandlock, ValidLayer, ValidLandlock, landlockWitnessTrace]; done)
  · (simp_all [bitSet, layerAllows, domainAllows, initLandlock, stepLandlock, runLandlock, ValidLayer, ValidLandlock, landlockWitnessTrace]; done)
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
