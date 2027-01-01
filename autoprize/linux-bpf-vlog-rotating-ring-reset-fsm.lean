/-
  AutoPrize (autoprize.org), problem linux-bpf-vlog-rotating-ring-reset-fsm
  Accepted 2026-12-31, proof id 59646, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem tb (n : Nat) (l : List Nat) : takeBytes n l = l.take n := by
  induction l generalizing n with
  | nil => cases n <;> rfl
  | cons a t ih => cases n with
                   | zero => rfl
                   | succ n => simp only [takeBytes, List.take_succ_cons, ih]
theorem db (n : Nat) (l : List Nat) : dropBytes n l = l.drop n := by
  induction l generalizing n with
  | nil => cases n <;> rfl
  | cons a t ih => cases n with
                   | zero => rfl
                   | succ n => simp only [dropBytes, List.drop_succ_cons, ih]
theorem step_ok (s : VlogState) (op : VlogOp) (h : ValidVlog s) : ValidVlog (stepVlog s op) := by
  have h0 := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases op with
  | emit c =>
    simp only [stepVlog]; split
    · rename_i f; have := h6 f
      refine ⟨h1, ?_, ?_, ?_, ?_, h6, ?_⟩ <;> dsimp only
      · omega
      · omega
      · rw [tb, List.length_append, List.length_take]; omega
      · omega
      · intro z; omega
    · rename_i f
      refine ⟨h1, ?_, ?_, ?_, ?_, fun z => absurd z f, ?_⟩ <;> dsimp only <;> (try simp only [db, List.length_drop, List.length_append])
      · omega
      · omega
      · omega
      · omega
      · intro z
        by_cases c1 : 0 < s.startPos
        · simp [h7 c1]
        · have : 0 < s.buf.length + c.length - s.lenMax := by omega
          simp [this]
  | reset p =>
    simp only [stepVlog]; split
    · rename_i c; simp at c
      refine ⟨h1, ?_, ?_, ?_, ?_, h6, h7⟩ <;> dsimp only
      · omega
      · omega
      · rw [tb, List.length_take]; omega
      · omega
    · exact h0
--nohint tb
--nohint db


theorem run_ok (ops : List VlogOp) : ∀ s, ValidVlog s → ValidVlog (runVlog s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) (fixed : Bool) : ValidVlog (initVlog cap fixed) := by
  first | (simp [ValidVlog, initVlog, takeBytes, dropBytes]; done) | grind [ValidVlog, initVlog, takeBytes, dropBytes] | (simp [ValidVlog, initVlog, takeBytes, dropBytes]; omega)
theorem reach_ok (cap : Nat) (fixed : Bool) (ops : List VlogOp) : ValidVlog (runVlog (initVlog cap fixed) ops) := run_ok ops _ (init_ok cap fixed)
grind_pattern reach_ok => runVlog (initVlog cap fixed) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidVlog, initVlog, takeBytes, dropBytes]; done) | grind [ValidVlog, initVlog, takeBytes, dropBytes] | (simp [ValidVlog, initVlog, takeBytes, dropBytes]; omega))
  · (simp_all [takeBytes, dropBytes, initVlog, stepVlog, runVlog, ValidVlog, vlogRotWitnessOps, vlogFixWitnessOps]; done)
  · (simp_all [takeBytes, dropBytes, initVlog, stepVlog, runVlog, ValidVlog, vlogRotWitnessOps, vlogFixWitnessOps]; done)
  · (simp_all [takeBytes, dropBytes, initVlog, stepVlog, runVlog, ValidVlog, vlogRotWitnessOps, vlogFixWitnessOps]; done)
  · (rename_i s h; (skip) <;> simp_all [ValidVlog, stepVlog, Option.isSome, takeBytes, dropBytes] <;> grind [takeBytes, dropBytes])
  · (simp_all [takeBytes, dropBytes, initVlog, stepVlog, runVlog, ValidVlog, vlogRotWitnessOps, vlogFixWitnessOps]; done)
  · (simp_all [takeBytes, dropBytes, initVlog, stepVlog, runVlog, ValidVlog, vlogRotWitnessOps, vlogFixWitnessOps]; done)
  · rename_i s c h f
    simp [stepVlog, f, db, List.length_drop, List.length_append]; omega
  · (simp_all [takeBytes, dropBytes, initVlog, stepVlog, runVlog, ValidVlog, vlogRotWitnessOps, vlogFixWitnessOps]; done)
  · (simp_all [takeBytes, dropBytes, initVlog, stepVlog, runVlog, ValidVlog, vlogRotWitnessOps, vlogFixWitnessOps]; done)
  · (simp_all [takeBytes, dropBytes, initVlog, stepVlog, runVlog, ValidVlog, vlogRotWitnessOps, vlogFixWitnessOps]; done)
  · rename_i s p h h1 h2
    have := h.2.2.2.1
    simp [stepVlog, h1, h2, tb, List.length_take]; omega
  · (simp_all [takeBytes, dropBytes, initVlog, stepVlog, runVlog, ValidVlog, vlogRotWitnessOps, vlogFixWitnessOps]; done)
  · rename_i s c h h1
    have h2 := h.2.1; have h4 := h.2.2.2.1
    have h6 := h.2.2.2.2.2.1
    have e : s.endPos - s.startPos = s.buf.length := h4.symm
    cases f : s.fixed with
    | true => simp [stepVlog, f, tb, h2, e]
    | false =>
      have z : s.buf.length + c.length - s.lenMax = 0 := by omega
      simp [stepVlog, f, tb, db, h2, e, z]
  · grind [ValidVlog, stepVlog, takeBytes, dropBytes]
  · grind [ValidVlog, stepVlog, takeBytes, dropBytes]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepVlog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [takeBytes, dropBytes])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepVlog]) <;> (repeat' split) <;> first | rfl | grind [takeBytes, dropBytes]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepVlog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [takeBytes, dropBytes])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepVlog]) <;> (repeat' split) <;> first | rfl | grind [takeBytes, dropBytes]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepVlog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [takeBytes, dropBytes])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepVlog]) <;> (repeat' split) <;> first | rfl | grind [takeBytes, dropBytes]))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runVlog, takeBytes, dropBytes]
       | cons op t ih =>
         simp only [runVlog] at *
         have h1 := ih (stepVlog s op)
         cases op <;> simp only [stepVlog] at * <;> (repeat' split at *) <;> first | omega | grind [ValidVlog, takeBytes, dropBytes])
  · (with_reducible apply run_ok; first | (simp [ValidVlog, initVlog, takeBytes, dropBytes]; done) | grind [ValidVlog, initVlog, takeBytes, dropBytes] | (simp [ValidVlog, initVlog, takeBytes, dropBytes]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidVlog, initVlog, takeBytes, dropBytes]; done) | grind [ValidVlog, initVlog, takeBytes, dropBytes] | (simp [ValidVlog, initVlog, takeBytes, dropBytes]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
