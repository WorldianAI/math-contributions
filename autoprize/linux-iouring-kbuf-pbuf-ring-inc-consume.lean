/-
  AutoPrize (autoprize.org), problem linux-iouring-kbuf-pbuf-ring-inc-consume
  Accepted 2026-12-30, proof id 59629, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
--auto

theorem step_ok (s : KbufState) (op : KbufOp) (h : ValidKbuf s) : ValidKbuf (stepKbuf s op) := by
  simp only [ValidKbuf] at h
  cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidKbuf]); (repeat' apply And.intro) <;> first | omega | grind [ValidKbuf] | grind (splits := 20) [ValidKbuf, Option.isSome] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidKbuf]) | ((skip) <;> grind [ValidKbuf, Option.isSome]) | (simp_all [Option.isSome]; grind []) | grind (splits := 25) (ematch := 10) [ValidKbuf, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome]))
theorem run_ok (ops : List KbufOp) : ∀ s, ValidKbuf s → ValidKbuf (runKbuf s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (entries bsize : Nat) : ValidKbuf (initKbuf entries bsize) := by
  first | (simp [ValidKbuf, initKbuf]; done) | grind [ValidKbuf, initKbuf] | (simp [ValidKbuf, initKbuf]; omega)
theorem reach_ok (entries bsize : Nat) (ops : List KbufOp) : ValidKbuf (runKbuf (initKbuf entries bsize) ops) := run_ok ops _ (init_ok entries bsize)
grind_pattern reach_ok => runKbuf (initKbuf entries bsize) ops

theorem az8s (sz : KbufState) (op : KbufOp) (h : (sz.registered = false)) : (((stepKbuf sz op).registered = false)) ∧ ((stepKbuf sz op).registered = false) := by
  cases op <;> simp only [stepKbuf] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [initKbuf, stepKbuf, runKbuf, ValidKbuf, kbufWitnessTrace] | (rename_i xx _; cases xx <;> simp_all [initKbuf, stepKbuf, runKbuf, ValidKbuf, kbufWitnessTrace]; done) | (rename_i xx _ _; cases xx <;> simp_all [initKbuf, stepKbuf, runKbuf, ValidKbuf, kbufWitnessTrace]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [initKbuf, stepKbuf, runKbuf, ValidKbuf, kbufWitnessTrace]; done)
theorem az8 (opsz : List KbufOp) : ∀ sz : KbufState, ((sz.registered = false)) → (runKbuf sz opsz).registered = false := by
  induction opsz with
  | nil => intro sz h; simp only [runKbuf] at *; first | (simp_all; done) | omega | grind
  | cons op opsz ih =>
    intro sz h
    have h1 := az8s  sz op h
    have h2 := ih (stepKbuf sz op) h1.1
    have h3 := h1.2
    simp only [runKbuf] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az8s
--nohint az8

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidKbuf, initKbuf]; done) | grind [ValidKbuf, initKbuf] | (simp [ValidKbuf, initKbuf]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runKbuf]
       | cons op t ih =>
         simp only [runKbuf] at *
         have h1 := ih (stepKbuf s op)
         cases op <;> simp only [stepKbuf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidKbuf])
  · (simp_all [initKbuf, stepKbuf, runKbuf, ValidKbuf, kbufWitnessTrace]; done)
  · (simp_all [initKbuf, stepKbuf, runKbuf, ValidKbuf, kbufWitnessTrace]; done)
  · grind [ValidKbuf, stepKbuf]
  · grind [ValidKbuf, stepKbuf]
  · grind [ValidKbuf, stepKbuf]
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
