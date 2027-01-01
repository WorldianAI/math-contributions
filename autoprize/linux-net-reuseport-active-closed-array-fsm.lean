/-
  AutoPrize (autoprize.org), problem linux-net-reuseport-active-closed-array-fsm
  Accepted 2026-12-31, proof id 59672, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : ReuseportState) (op : ReuseportOp) (h : ValidReuseport s) : ValidReuseport (stepReuseport s op) := by
  cases op with
  | selectSock a =>
    simp only [stepReuseport]; split
    · exact h
    · rename_i hn; simp at hn
      have hm := Nat.mod_lt a (Nat.pos_of_ne_zero hn)
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
      exact ⟨h1, h2, h3, h4, h5, h6, h7, fun _ => by dsimp only; omega⟩
  | _ => simp only [ValidReuseport] at h; simp only [stepReuseport]; (repeat' split) <;> simp only [ValidReuseport] <;> grind


theorem run_ok (ops : List ReuseportOp) : ∀ s, ValidReuseport s → ValidReuseport (runReuseport s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap initMax : Nat) : ValidReuseport (initReuseport cap initMax) := by
  first | (simp [ValidReuseport, initReuseport]; done) | grind [ValidReuseport, initReuseport] | (simp [ValidReuseport, initReuseport]; omega)
theorem reach_ok (cap initMax : Nat) (ops : List ReuseportOp) : ValidReuseport (runReuseport (initReuseport cap initMax) ops) := run_ok ops _ (init_ok cap initMax)
grind_pattern reach_ok => runReuseport (initReuseport cap initMax) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidReuseport, initReuseport]; done) | grind [ValidReuseport, initReuseport] | (simp [ValidReuseport, initReuseport]; omega))
  · grind [ValidReuseport, stepReuseport]
  · rename_i s a hn
    have hz : (s.numSocks == 0) = false := by simp; omega
    simp only [stepReuseport, hz]; exact Nat.mod_lt _ hn
  · grind [ValidReuseport, stepReuseport]
  · (simp_all [initReuseport, stepReuseport, runReuseport, ValidReuseport, reuseportWitnessOps]; done)
  · (simp_all [initReuseport, stepReuseport, runReuseport, ValidReuseport, reuseportWitnessOps]; done)
  · grind [ValidReuseport, stepReuseport]
  · grind [ValidReuseport, stepReuseport]
  · grind [ValidReuseport, stepReuseport]
  · grind [ValidReuseport, stepReuseport]
  · (simp_all [initReuseport, stepReuseport, runReuseport, ValidReuseport, reuseportWitnessOps]; done)
  · (simp_all [initReuseport, stepReuseport, runReuseport, ValidReuseport, reuseportWitnessOps]; done)
  · (simp_all [initReuseport, stepReuseport, runReuseport, ValidReuseport, reuseportWitnessOps]; done)
  · (simp_all [initReuseport, stepReuseport, runReuseport, ValidReuseport, reuseportWitnessOps]; done)
  · (simp_all [initReuseport, stepReuseport, runReuseport, ValidReuseport, reuseportWitnessOps]; done)
  · (simp_all [initReuseport, stepReuseport, runReuseport, ValidReuseport, reuseportWitnessOps]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> first | rfl | grind []))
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
