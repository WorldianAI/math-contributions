/-
  AutoPrize (autoprize.org), problem linux-fs-timerfd-settime-overrun-cancel-safety
  Accepted 2026-12-31, proof id 60031, first solver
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
theorem tt (n t i : Nat) (h : 0 < i) (h2 : n ≤ t) : t < n + (1 + (t - n) / i) * i := by
  have a := Nat.lt_mul_div_succ (t - n) h; rw [Nat.mul_comm, Nat.add_comm ((t - n) / i) 1] at a; omega
--nohint tt

set_option maxHeartbeats 0 in
theorem step_ok (s : TimerfdState) (op : TimerfdOp) (h : ValidTimerfd s) : ValidTimerfd (stepTimerfd s op) := by
  simp only [ValidTimerfd] at h
  cases op <;> (try simp only [stepTimerfd]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidTimerfd]); (repeat' apply And.intro)))
  · grind []
  · grind []
  · grind []
  · omega
  · grind []
  · grind []
  · grind []
  · omega
  · intro _; have v := h.2.1 (by assumption); have c := ‹(s.armed && decide _) = true›; simp only [Bool.and_eq_true, decide_eq_true_eq] at c; exact tt _ _ _ v.2 c.2
  · grind []
  · grind []
  · omega
  · grind []
  · grind []
  · grind []
  · omega
  · grind []
  · grind []
  · grind []
  · omega
  · grind []
  · grind []
  · grind []
  · omega
  · grind []
  · grind []
  · grind []
  · omega
  · grind []
  · grind []
  · grind []
  · omega
theorem run_ok (ops : List TimerfdOp) : ∀ s, ValidTimerfd s → ValidTimerfd (runTimerfd s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (t0 : Nat) : ValidTimerfd (initTimerfd t0) := by
  first | (simp [ValidTimerfd, initTimerfd]; done) | grind [ValidTimerfd, initTimerfd] | (simp [ValidTimerfd, initTimerfd]; omega)
theorem reach_ok (t0 : Nat) (ops : List TimerfdOp) : ValidTimerfd (runTimerfd (initTimerfd t0) ops) := run_ok ops _ (init_ok t0)
grind_pattern reach_ok => runTimerfd (initTimerfd t0) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTimerfd, initTimerfd]; done) | grind [ValidTimerfd, initTimerfd] | (simp [ValidTimerfd, initTimerfd]; omega))
  · (simp_all [initTimerfd, stepTimerfd, runTimerfd, ValidTimerfd, timerfdWitnessTrace]; done)
  · have v := (‹ValidTimerfd _›).2.1 (by assumption); simp [stepTimerfd, *]; exact tt _ _ _ v.2 (by assumption)
  · (simp_all [initTimerfd, stepTimerfd, runTimerfd, ValidTimerfd, timerfdWitnessTrace]; done)
  · (simp_all [initTimerfd, stepTimerfd, runTimerfd, ValidTimerfd, timerfdWitnessTrace]; done)
  · (simp_all [initTimerfd, stepTimerfd, runTimerfd, ValidTimerfd, timerfdWitnessTrace]; done)
  · (simp_all [initTimerfd, stepTimerfd, runTimerfd, ValidTimerfd, timerfdWitnessTrace]; done)
  · (simp_all [initTimerfd, stepTimerfd, runTimerfd, ValidTimerfd, timerfdWitnessTrace]; done)
  · (simp_all [initTimerfd, stepTimerfd, runTimerfd, ValidTimerfd, timerfdWitnessTrace]; done)
  · (simp_all [initTimerfd, stepTimerfd, runTimerfd, ValidTimerfd, timerfdWitnessTrace]; done)
  · (simp_all [initTimerfd, stepTimerfd, runTimerfd, ValidTimerfd, timerfdWitnessTrace]; done)
  · (simp_all [initTimerfd, stepTimerfd, runTimerfd, ValidTimerfd, timerfdWitnessTrace]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTimerfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTimerfd]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTimerfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTimerfd]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTimerfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTimerfd]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTimerfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTimerfd]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTimerfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTimerfd]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTimerfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTimerfd]) <;> (repeat' split) <;> first | rfl | grind []))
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
