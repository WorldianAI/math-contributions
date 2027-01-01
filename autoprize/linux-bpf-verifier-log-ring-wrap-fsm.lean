/-
  AutoPrize (autoprize.org), problem linux-bpf-verifier-log-ring-wrap-fsm
  Accepted 2026-12-30, proof id 59614, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem vf (n : Nat) (h c : List UInt8) : h.take n ++ c.take (n - (h.take n).length) = (h ++ c).take n := by
  rw [List.take_append]; congr 2; simp; omega
theorem vr (n : Nat) (h c : List UInt8) : (h.drop (h.length - n) ++ c).drop ((h.drop (h.length - n) ++ c).length - n) = (h ++ c).drop ((h ++ c).length - n) := by
  have e : h.drop (h.length - n) ++ c = (h ++ c).drop (h.length - n) := by
    rw [List.drop_append_of_le_length (by omega)]
  rw [e, List.drop_drop]; congr 1; simp; omega
theorem step_ok (s : VlogState) (op : VlogOp) (h : ValidVlog s) : ValidVlog (stepVlog s op) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases op with
  | write c =>
    simp only [stepVlog]; split
    · rename_i hm
      obtain ⟨a, b, d, e⟩ := h4 hm
      refine ⟨h1, ?_, ?_, ?_, ?_⟩
      · simp; omega
      · simp; omega
      · intro _; refine ⟨a, b, ?_, ?_⟩
        · dsimp only; rw [d]; exact vf _ _ _
        · simp; omega
      · intro hm2; dsimp only at hm2; rw [hm] at hm2; cases hm2
    · rename_i hm
      obtain ⟨a, b, d⟩ := h5 hm
      refine ⟨h1, ?_, ?_, ?_, ?_⟩
      · simp; omega
      · have : s.buf.length ≤ s.history.length := by rw [d]; simp
        simp; omega
      · intro hm2; dsimp only at hm2; rw [hm] at hm2; cases hm2
      · intro _; refine ⟨a, by simp; omega, ?_⟩
        dsimp only; rw [d]; exact vr _ _ _
  | _ => simp only [stepVlog, ValidVlog] at *; simp_all
--nohint vf
--nohint vr


theorem run_ok (ops : List VlogOp) : ∀ s, ValidVlog s → ValidVlog (runVlog s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (capIn : Nat) (m : LogMode) : ValidVlog (initVlog capIn m) := by
  first | (simp [ValidVlog, initVlog]; done) | grind [ValidVlog, initVlog] | (simp [ValidVlog, initVlog]; omega)
theorem reach_ok (capIn : Nat) (m : LogMode) (ops : List VlogOp) : ValidVlog (runVlog (initVlog capIn m) ops) := run_ok ops _ (init_ok capIn m)
grind_pattern reach_ok => runVlog (initVlog capIn m) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidVlog, initVlog]; done) | grind [ValidVlog, initVlog] | (simp [ValidVlog, initVlog]; omega))
  · (simp_all [initVlog, stepVlog, runVlog, ValidVlog, vlogFixedWitnessOps, vlogRotWitnessOps]; done)
  · (simp_all [initVlog, stepVlog, runVlog, ValidVlog, vlogFixedWitnessOps, vlogRotWitnessOps]; done)
  · (simp_all [initVlog, stepVlog, runVlog, ValidVlog, vlogFixedWitnessOps, vlogRotWitnessOps]; done)
  · (simp_all [initVlog, stepVlog, runVlog, ValidVlog, vlogFixedWitnessOps, vlogRotWitnessOps]; done)
  · (simp_all [initVlog, stepVlog, runVlog, ValidVlog, vlogFixedWitnessOps, vlogRotWitnessOps]; done)
  · (simp_all [initVlog, stepVlog, runVlog, ValidVlog, vlogFixedWitnessOps, vlogRotWitnessOps]; done)
  · rename_i s c hv hm hc
    simp only [stepVlog, hm]
    rw [List.drop_append]
    have h1 := hv.2.1
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    simp only [List.nil_append]; congr 1; simp; omega
  · rename_i s a b hv
    have h1 := step_ok _ (.write b) (step_ok _ (.write a) hv)
    have h2 := step_ok _ (.write (a ++ b)) hv
    cases hm : s.mode
    · have e1 := (h1.2.2.2.1 (by simp [stepVlog, hm])).2.2.1
      have e2 := (h2.2.2.2.1 (by simp [stepVlog, hm])).2.2.1
      rw [e1, e2]; simp [stepVlog, hm]
    · have e1 := (h1.2.2.2.2 (by simp [stepVlog, hm])).2.2
      have e2 := (h2.2.2.2.2 (by simp [stepVlog, hm])).2.2
      rw [e1, e2]; simp [stepVlog, hm]
  · ((try simp only [stepVlog]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidVlog, stepVlog])
  · ((try simp only [ValidVlog, stepVlog] at *); (repeat' split) <;> (repeat' apply And.intro) <;> first | omega | (simp_all; done) | (simp_all; omega) | grind [ValidVlog, stepVlog])
  · ((try simp only [stepVlog]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidVlog, stepVlog])
  · ((try simp only [stepVlog]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidVlog, stepVlog])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepVlog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepVlog]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepVlog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepVlog]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepVlog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepVlog]) <;> (repeat' split) <;> first | rfl | grind []))
  · (with_reducible apply run_ok; first | (simp [ValidVlog, initVlog]; done) | grind [ValidVlog, initVlog] | (simp [ValidVlog, initVlog]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidVlog, initVlog]; done) | grind [ValidVlog, initVlog] | (simp [ValidVlog, initVlog]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidVlog, initVlog]; done) | grind [ValidVlog, initVlog] | (simp [ValidVlog, initVlog]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
