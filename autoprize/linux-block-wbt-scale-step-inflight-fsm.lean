/-
  AutoPrize (autoprize.org), problem linux-block-wbt-scale-step-inflight-fsm
  Accepted 2026-12-30, proof id 59611, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem wl (q k : Nat) (h : 0 < q) : wbNormal q k ≤ q ∧ 1 ≤ wbNormal q k := by
  have := Nat.shiftRight_le q k
  simp only [wbNormal]; omega
theorem wb2 (q k : Nat) : wbBg q k ≤ wbNormal q k := by
  simp only [wbBg, wbNormal]; omega
theorem wm (q a b : Nat) (h : a ≤ b) : wbNormal q b ≤ wbNormal q a := by
  have := Nat.div_le_div_left (a := q) (Nat.pow_le_pow_right (n := 2) (by decide) h) (Nat.two_pow_pos a)
  simp only [wbNormal, Nat.shiftRight_eq_div_pow]; omega
--nohint wm

theorem step_ok (s : WbtState) (op : WbtOp) (h : ValidWbt s) : ValidWbt (stepWbt s op) := by
  simp only [ValidWbt] at h
  cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidWbt]); (repeat' apply And.intro) <;> first | omega | grind [ValidWbt, wbNormal, wbBg, totalInflight, wl, wb2] | grind (splits := 20) [ValidWbt, Option.isSome, wbNormal, wbBg, totalInflight, wl, wb2, cases WbtClass] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidWbt, wbNormal, wbBg, totalInflight, wl, wb2, cases WbtClass]) | ((skip) <;> grind [ValidWbt, Option.isSome, wbNormal, wbBg, totalInflight, wl, wb2, cases WbtClass]) | (simp_all [Option.isSome]; grind [wbNormal, wbBg, totalInflight, wl, wb2]) | grind (splits := 25) (ematch := 10) [ValidWbt, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, wbNormal, wbBg, totalInflight, wl, wb2, cases WbtClass]))
theorem run_ok (ops : List WbtOp) : ∀ s, ValidWbt s → ValidWbt (runWbt s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (qd maxStep : Nat) : ValidWbt (initWbt qd maxStep) := by
  first | (simp [ValidWbt, initWbt, wbNormal, wbBg, totalInflight, wl, wb2]; done) | grind [ValidWbt, initWbt, wbNormal, wbBg, totalInflight, wl, wb2] | (simp [ValidWbt, initWbt, wbNormal, wbBg, totalInflight, wl, wb2]; omega)
theorem reach_ok (qd maxStep : Nat) (ops : List WbtOp) : ValidWbt (runWbt (initWbt qd maxStep) ops) := run_ok ops _ (init_ok qd maxStep)
grind_pattern reach_ok => runWbt (initWbt qd maxStep) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidWbt, initWbt, wbNormal, wbBg, totalInflight, wl, wb2]; done) | grind [ValidWbt, initWbt, wbNormal, wbBg, totalInflight, wl, wb2] | (simp [ValidWbt, initWbt, wbNormal, wbBg, totalInflight, wl, wb2]; omega))
  · exact wm _ _ _ ‹_›
  · rename_i q a b h
    have := wm q a b h
    simp only [wbBg]; omega
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [wbNormal, wbBg, totalInflight, wl, wb2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | rfl | grind [wbNormal, wbBg, totalInflight, wl, wb2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [wbNormal, wbBg, totalInflight, wl, wb2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | rfl | grind [wbNormal, wbBg, totalInflight, wl, wb2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [wbNormal, wbBg, totalInflight, wl, wb2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | rfl | grind [wbNormal, wbBg, totalInflight, wl, wb2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [wbNormal, wbBg, totalInflight, wl, wb2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | rfl | grind [wbNormal, wbBg, totalInflight, wl, wb2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [wbNormal, wbBg, totalInflight, wl, wb2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | rfl | grind [wbNormal, wbBg, totalInflight, wl, wb2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [wbNormal, wbBg, totalInflight, wl, wb2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | rfl | grind [wbNormal, wbBg, totalInflight, wl, wb2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [wbNormal, wbBg, totalInflight, wl, wb2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | rfl | grind [wbNormal, wbBg, totalInflight, wl, wb2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [wbNormal, wbBg, totalInflight, wl, wb2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | rfl | grind [wbNormal, wbBg, totalInflight, wl, wb2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [wbNormal, wbBg, totalInflight, wl, wb2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | rfl | grind [wbNormal, wbBg, totalInflight, wl, wb2]))
  · grind [ValidWbt, stepWbt, wbNormal, wbBg, totalInflight, wl, wb2]
  · grind [ValidWbt, stepWbt, wbNormal, wbBg, totalInflight, wl, wb2]
  · grind [ValidWbt, stepWbt, wbNormal, wbBg, totalInflight, wl, wb2]
  · (simp_all [wbNormal, wbBg, totalInflight, initWbt, stepWbt, runWbt, ValidWbt, wbtWitnessTrace, wl, wb2]; done)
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
