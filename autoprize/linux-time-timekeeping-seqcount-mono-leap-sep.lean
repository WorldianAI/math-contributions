/-
  AutoPrize (autoprize.org), problem linux-time-timekeeping-seqcount-mono-leap-sep
  Accepted 2026-12-31, proof id 60024, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem njx_hh {α β : Type} (f : α → β) (l : List α) (h : (l.map f).Nodup) (x y : α) (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with g | g <;> rcases List.mem_cons.1 hy with k | k
    · rw [g, k]
    · exact absurd (by rw [← g, e]; exact List.mem_map_of_mem k) h.1
    · exact absurd (by rw [← k, ← e]; exact List.mem_map_of_mem g) h.1
    · exact ih h.2 g k
--auto
theorem cm (a b m s : Nat) (h : a ≤ b) : cyclesToNs a m s ≤ cyclesToNs b m s := Nat.div_le_div_right (Nat.mul_le_mul_right _ h)
theorem sm (s : TkState) (op : TkOp) : readMonoNow s ≤ readMonoNow (stepTk s op) := by
  cases op with
  | tickCycles d => simp only [stepTk, readMonoNow]; have := cm (s.cycleNow - s.cycleLast) (s.cycleNow + d - s.cycleLast) s.mult s.shift (by omega); omega
  | _ => simp only [stepTk]; (repeat' split) <;> simp only [readMonoNow] <;> omega
theorem rmm (ops : List TkOp) : ∀ s, readMonoNow s ≤ readMonoNow (runTk s ops) := by
  induction ops with
  | nil => intro s; exact Nat.le_refl _
  | cons a t ih => intro s; exact Nat.le_trans (sm s a) (ih _)
--nohint cm
--nohint sm
--nohint rmm

set_option maxHeartbeats 0 in
theorem step_ok (s : TkState) (op : TkOp) (h : ValidTk s) : ValidTk (stepTk s op) := by
  simp only [ValidTk] at h
  cases op <;> (try simp only [stepTk]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidTk]); (repeat' apply And.intro)))
  · omega
  · omega
  · omega
  · omega
  · exact Nat.le_trans h.2.2.2.2 (sm s (TkOp.tickCycles _))
  · omega
  · omega
  · omega
  · grind []
  · grind [cyclesToNs, readMonoNow]
  · omega
  · omega
  · omega
  · grind []
  · grind [cyclesToNs, readMonoNow]
  · omega
  · omega
  · omega
  · omega
  · grind [cyclesToNs, readMonoNow, readRealNow]
theorem run_ok (ops : List TkOp) : ∀ s, ValidTk s → ValidTk (runTk s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTk, initTk, leapSecondNs, cyclesToNs, readMonoNow, readRealNow]; done) | grind [ValidTk, initTk, leapSecondNs, cyclesToNs, readMonoNow, readRealNow] | (simp [ValidTk, initTk, leapSecondNs, cyclesToNs, readMonoNow, readRealNow]; omega))
  · exact rmm _ _
  · (rename_i s ops h; (try clear h2); (try clear h3); induction ops generalizing s with
       | nil => exact Nat.le_refl _
       | cons op t ih =>
         simp only [runTk]; refine Nat.le_trans ?_ (ih _ (step_ok _ _ h))
         simp only [ValidTk] at h; cases op <;> (try simp only [stepTk]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | rfl | omega | (dsimp only; omega) | grind [leapSecondNs, cyclesToNs, readMonoNow, readRealNow])
  · grind [ValidTk, stepTk, leapSecondNs, cyclesToNs, readMonoNow, readRealNow]
  · grind [ValidTk, stepTk, leapSecondNs, cyclesToNs, readMonoNow, readRealNow]
  · grind [ValidTk, stepTk, leapSecondNs, cyclesToNs, readMonoNow, readRealNow]
  · grind [ValidTk, stepTk, leapSecondNs, cyclesToNs, readMonoNow, readRealNow]
  · (simp_all [leapSecondNs, cyclesToNs, readMonoNow, readRealNow, initTk, stepTk, runTk, ValidTk, tkWitnessTrace]; done)
  · (simp_all [leapSecondNs, cyclesToNs, readMonoNow, readRealNow, initTk, stepTk, runTk, ValidTk, tkWitnessTrace]; done)
  · (simp_all [leapSecondNs, cyclesToNs, readMonoNow, readRealNow, initTk, stepTk, runTk, ValidTk, tkWitnessTrace]; done)
  · grind [ValidTk, stepTk, leapSecondNs, cyclesToNs, readMonoNow, readRealNow]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTk]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [leapSecondNs, cyclesToNs, readMonoNow, readRealNow])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTk]) <;> (repeat' split) <;> first | rfl | grind [leapSecondNs, cyclesToNs, readMonoNow, readRealNow]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTk]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [leapSecondNs, cyclesToNs, readMonoNow, readRealNow])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTk]) <;> (repeat' split) <;> first | rfl | grind [leapSecondNs, cyclesToNs, readMonoNow, readRealNow]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTk]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [leapSecondNs, cyclesToNs, readMonoNow, readRealNow])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTk]) <;> (repeat' split) <;> first | rfl | grind [leapSecondNs, cyclesToNs, readMonoNow, readRealNow]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTk]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [leapSecondNs, cyclesToNs, readMonoNow, readRealNow])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTk]) <;> (repeat' split) <;> first | rfl | grind [leapSecondNs, cyclesToNs, readMonoNow, readRealNow]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTk]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [leapSecondNs, cyclesToNs, readMonoNow, readRealNow])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTk]) <;> (repeat' split) <;> first | rfl | grind [leapSecondNs, cyclesToNs, readMonoNow, readRealNow]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTk]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [leapSecondNs, cyclesToNs, readMonoNow, readRealNow])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTk]) <;> (repeat' split) <;> first | rfl | grind [leapSecondNs, cyclesToNs, readMonoNow, readRealNow]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
