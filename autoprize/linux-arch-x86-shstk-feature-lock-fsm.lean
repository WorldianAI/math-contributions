/-
  AutoPrize (autoprize.org), problem linux-arch-x86-shstk-feature-lock-fsm
  Accepted 2026-12-30, proof id 59610, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
--auto

theorem step_ok (s : ShstkState) (op : ShstkOp) (h : ValidShstk s) : ValidShstk (stepShstk s op) := by
  simp only [ValidShstk] at h
  cases op <;> (try simp only [stepShstk]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidShstk]); (repeat' apply And.intro) <;> first | omega | grind [ValidShstk] | grind (splits := 20) [ValidShstk, Option.isSome] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidShstk]) | ((skip) <;> grind [ValidShstk, Option.isSome]) | (simp_all [Option.isSome]; grind []) | grind (splits := 25) (ematch := 10) [ValidShstk, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome]))
theorem run_ok (ops : List ShstkOp) : ∀ s, ValidShstk s → ValidShstk (runShstk s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidShstk (initShstk ) := by
  first | (simp [ValidShstk, initShstk]; done) | grind [ValidShstk, initShstk] | (simp [ValidShstk, initShstk]; omega)
theorem reach_ok  (ops : List ShstkOp) : ValidShstk (runShstk (initShstk ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runShstk (initShstk ) ops

theorem az6s (sz : ShstkState) (op : ShstkOp) (h : (sz.shstkLocked = true)) : (((stepShstk sz op).shstkLocked = true)) ∧ ((stepShstk sz op).shstkLocked = true) := by
  cases op <;> simp only [stepShstk] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [initShstk, stepShstk, runShstk, ValidShstk, shstkWitnessTrace] | (rename_i xx _; cases xx <;> simp_all [initShstk, stepShstk, runShstk, ValidShstk, shstkWitnessTrace]; done) | (rename_i xx _ _; cases xx <;> simp_all [initShstk, stepShstk, runShstk, ValidShstk, shstkWitnessTrace]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [initShstk, stepShstk, runShstk, ValidShstk, shstkWitnessTrace]; done)
theorem az6 (opsz : List ShstkOp) : ∀ sz : ShstkState, ((sz.shstkLocked = true)) → (runShstk sz opsz).shstkLocked = true := by
  induction opsz with
  | nil => intro sz h; simp only [runShstk] at * <;> first | (simp_all; done) | omega | grind | grind [initShstk, stepShstk, runShstk, ValidShstk, shstkWitnessTrace]
  | cons op opsz ih =>
    intro sz h
    have h1 := az6s  sz op h
    have h2 := ih (stepShstk sz op) h1.1
    have h3 := h1.2
    simp only [runShstk] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az6s
--nohint az6
theorem az7s (sz : ShstkState) (op : ShstkOp) (h : (sz.shstkLocked = true)) : (((stepShstk sz op).shstkLocked = true)) ∧ ((stepShstk sz op).shstkEnabled = sz.shstkEnabled) := by
  cases op <;> simp only [stepShstk] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [initShstk, stepShstk, runShstk, ValidShstk, shstkWitnessTrace] | (rename_i xx _; cases xx <;> simp_all [initShstk, stepShstk, runShstk, ValidShstk, shstkWitnessTrace]; done) | (rename_i xx _ _; cases xx <;> simp_all [initShstk, stepShstk, runShstk, ValidShstk, shstkWitnessTrace]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [initShstk, stepShstk, runShstk, ValidShstk, shstkWitnessTrace]; done)
theorem az7 (opsz : List ShstkOp) : ∀ sz : ShstkState, ((sz.shstkLocked = true)) → (runShstk sz opsz).shstkEnabled = sz.shstkEnabled := by
  induction opsz with
  | nil => intro sz h; simp only [runShstk] at * <;> first | (simp_all; done) | omega | grind | grind [initShstk, stepShstk, runShstk, ValidShstk, shstkWitnessTrace]
  | cons op opsz ih =>
    intro sz h
    have h1 := az7s  sz op h
    have h2 := ih (stepShstk sz op) h1.1
    have h3 := h1.2
    simp only [runShstk] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az7s
--nohint az7
theorem az8s (sz : ShstkState) (op : ShstkOp) (h : (sz.wrssLocked = true)) : (((stepShstk sz op).wrssLocked = true)) ∧ ((stepShstk sz op).wrssLocked = true) := by
  cases op <;> simp only [stepShstk] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [initShstk, stepShstk, runShstk, ValidShstk, shstkWitnessTrace] | (rename_i xx _; cases xx <;> simp_all [initShstk, stepShstk, runShstk, ValidShstk, shstkWitnessTrace]; done) | (rename_i xx _ _; cases xx <;> simp_all [initShstk, stepShstk, runShstk, ValidShstk, shstkWitnessTrace]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [initShstk, stepShstk, runShstk, ValidShstk, shstkWitnessTrace]; done)
theorem az8 (opsz : List ShstkOp) : ∀ sz : ShstkState, ((sz.wrssLocked = true)) → (runShstk sz opsz).wrssLocked = true := by
  induction opsz with
  | nil => intro sz h; simp only [runShstk] at * <;> first | (simp_all; done) | omega | grind | grind [initShstk, stepShstk, runShstk, ValidShstk, shstkWitnessTrace]
  | cons op opsz ih =>
    intro sz h
    have h1 := az8s  sz op h
    have h2 := ih (stepShstk sz op) h1.1
    have h3 := h1.2
    simp only [runShstk] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az8s
--nohint az8
theorem az9s (sz : ShstkState) (op : ShstkOp) (h : (sz.wrssLocked = true)) : (((stepShstk sz op).wrssLocked = true)) ∧ ((stepShstk sz op).wrssEnabled = sz.wrssEnabled) := by
  cases op <;> simp only [stepShstk] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [initShstk, stepShstk, runShstk, ValidShstk, shstkWitnessTrace] | (rename_i xx _; cases xx <;> simp_all [initShstk, stepShstk, runShstk, ValidShstk, shstkWitnessTrace]; done) | (rename_i xx _ _; cases xx <;> simp_all [initShstk, stepShstk, runShstk, ValidShstk, shstkWitnessTrace]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [initShstk, stepShstk, runShstk, ValidShstk, shstkWitnessTrace]; done)
theorem az9 (opsz : List ShstkOp) : ∀ sz : ShstkState, ((sz.wrssLocked = true)) → (runShstk sz opsz).wrssEnabled = sz.wrssEnabled := by
  induction opsz with
  | nil => intro sz h; simp only [runShstk] at * <;> first | (simp_all; done) | omega | grind | grind [initShstk, stepShstk, runShstk, ValidShstk, shstkWitnessTrace]
  | cons op opsz ih =>
    intro sz h
    have h1 := az9s  sz op h
    have h2 := ih (stepShstk sz op) h1.1
    have h3 := h1.2
    simp only [runShstk] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az9s
--nohint az9

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidShstk, initShstk]; done) | grind [ValidShstk, initShstk] | (simp [ValidShstk, initShstk]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepShstk]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepShstk]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepShstk]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepShstk]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepShstk]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepShstk]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepShstk]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepShstk]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepShstk]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepShstk]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runShstk]
       | cons op t ih =>
         simp only [runShstk] at *
         have h1 := ih (stepShstk s op)
         cases op <;> simp only [stepShstk] at * <;> (repeat' split at *) <;> first | omega | grind [ValidShstk])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runShstk]
       | cons op t ih =>
         simp only [runShstk] at *
         have h1 := ih (stepShstk s op)
         cases op <;> simp only [stepShstk] at * <;> (repeat' split at *) <;> first | omega | grind [ValidShstk])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runShstk]
       | cons op t ih =>
         simp only [runShstk] at *
         have h1 := ih (stepShstk s op)
         cases op <;> simp only [stepShstk] at * <;> (repeat' split at *) <;> first | omega | grind [ValidShstk])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runShstk]
       | cons op t ih =>
         simp only [runShstk] at *
         have h1 := ih (stepShstk s op)
         cases op <;> simp only [stepShstk] at * <;> (repeat' split at *) <;> first | omega | grind [ValidShstk])
  · (simp_all [initShstk, stepShstk, runShstk, ValidShstk, shstkWitnessTrace]; done)
  · (simp_all [initShstk, stepShstk, runShstk, ValidShstk, shstkWitnessTrace]; done)
  · grind [ValidShstk, stepShstk]
  · grind [ValidShstk, stepShstk]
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
