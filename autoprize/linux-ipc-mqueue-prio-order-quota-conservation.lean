/-
  AutoPrize (autoprize.org), problem linux-ipc-mqueue-prio-order-quota-conservation
  Accepted 2026-12-31, proof id 59640, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumSizes_append (l m : List MqMsg) : sumSizes (l ++ m) = sumSizes l + sumSizes m := by
  induction l <;> first | grind [sumSizes] | grind (splits := 20) [sumSizes, Option.isSome]
theorem insertByPrio_ins_len (m : MqMsg) (l : List MqMsg) : (insertByPrio m l).length = l.length + 1 := by
  induction l <;> first | grind [insertByPrio] | grind (splits := 20) [insertByPrio, Option.isSome]
theorem insertByPrio_ins (m : MqMsg) (l : List MqMsg) (x : MqMsg) : x ∈ insertByPrio m l ↔ x = m ∨ x ∈ l := by
  induction l <;> first | grind [insertByPrio] | grind (splits := 20) [insertByPrio, Option.isSome]
theorem sumSizes_insertByPrio (m : MqMsg) (l : List MqMsg) : sumSizes (insertByPrio m l) = sumSizes l + (m.size) := by
  induction l <;> first | grind [insertByPrio, sumSizes] | grind (splits := 20) [insertByPrio, sumSizes, Option.isSome]
theorem SortedDescPrio_so (a : MqMsg) (l : List MqMsg) : SortedDescPrio (a :: l) ↔ (∀ x ∈ l, x.prio ≤ a.prio) ∧ SortedDescPrio l := by
  induction l generalizing a <;> first | grind [SortedDescPrio] | grind (splits := 20) [SortedDescPrio, Option.isSome]
theorem SortedDescPrio_st (a : MqMsg) (l : List MqMsg) (h : SortedDescPrio (a :: l)) : SortedDescPrio l := by
  induction l <;> first | grind [SortedDescPrio] | grind (splits := 20) [SortedDescPrio, Option.isSome]
theorem SortedDescPrio_sa (b : MqMsg) (l : List MqMsg) (h : SortedDescPrio l) (h2 : ∀ x ∈ l, b.prio ≤ x.prio) : SortedDescPrio (l ++ [b]) := by
  induction l <;> first | grind [SortedDescPrio, SortedDescPrio_so] | grind (splits := 20) [SortedDescPrio, SortedDescPrio_so, Option.isSome]
theorem insertByPrio_mem (r x : MqMsg) (l : List MqMsg) (h : x ∈ insertByPrio r l) : x = r ∨ x ∈ l := by
  induction l <;> first | grind [insertByPrio] | grind (splits := 20) [insertByPrio, Option.isSome]
theorem insertByPrio_SortedDescPrio_si (r : MqMsg) (l : List MqMsg) (h : SortedDescPrio l) : SortedDescPrio (insertByPrio r l) := by
  induction l <;> first | grind [insertByPrio, SortedDescPrio, SortedDescPrio_so, insertByPrio_mem] | grind (splits := 20) [insertByPrio, SortedDescPrio, SortedDescPrio_so, insertByPrio_mem, Option.isSome]
theorem sumSizes_app_add  (l m : List MqMsg) : sumSizes  (l ++ m) = sumSizes  l + sumSizes  m := by
  induction l <;> first | grind [sumSizes] | grind (splits := 20) [sumSizes, Option.isSome]
theorem so_ins (m : MqMsg) (l : List MqMsg) (h : SortedDescPrio l) : SortedDescPrio (insertByPrio m l) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => simp only [insertByPrio]; split <;> simp_all [SortedDescPrio] <;> omega
    | cons b r =>
      have i := ih h.2
      simp only [insertByPrio] at i ⊢
      split
      · rename_i hh; simp at hh; exact ⟨by omega, h⟩
      · rename_i hh; simp at hh
        split
        · exact ⟨hh, by simp_all⟩
        · exact ⟨h.1, by simp_all⟩
theorem so_tail (a : MqMsg) (l : List MqMsg) (h : SortedDescPrio (a :: l)) : SortedDescPrio l := by
  cases l with
  | nil => trivial
  | cons b r => exact h.2

theorem step_ok (s : MqState) (op : MqOp) (h : ValidMq s) : ValidMq (stepMq s op) := by
  simp only [ValidMq] at h
  cases op <;> (try simp only [stepMq]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMq]); (repeat' apply And.intro) <;> first | omega | grind [ValidMq, SortedDescPrio, insertByPrio, sumSizes, sumSizes_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, sumSizes_app_add, so_ins, so_tail] | grind (splits := 20) [ValidMq, Option.isSome, SortedDescPrio, insertByPrio, sumSizes, sumSizes_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, sumSizes_app_add, so_ins, so_tail] | (simp_all; done) | ((cases hq0 : s.lastRecv) <;> simp_all [Option.isSome] <;> grind [ValidMq, SortedDescPrio, insertByPrio, sumSizes, sumSizes_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, sumSizes_app_add, so_ins, so_tail]) | ((cases hq0 : s.lastRecv) <;> grind [ValidMq, Option.isSome, SortedDescPrio, insertByPrio, sumSizes, sumSizes_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, sumSizes_app_add, so_ins, so_tail]) | (simp_all [Option.isSome]; grind [SortedDescPrio, insertByPrio, sumSizes, sumSizes_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, sumSizes_app_add, so_ins, so_tail]) | grind (splits := 25) (ematch := 10) [ValidMq, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, SortedDescPrio, insertByPrio, sumSizes, sumSizes_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, sumSizes_app_add, so_ins, so_tail]))
theorem run_ok (ops : List MqOp) : ∀ s, ValidMq s → ValidMq (runMq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (maxMsg maxMsgSize maxPrio : Nat) : ValidMq (initMq maxMsg maxMsgSize maxPrio) := by
  first | (simp [ValidMq, initMq, SortedDescPrio, insertByPrio, sumSizes, sumSizes_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, sumSizes_app_add, so_ins, so_tail]; done) | grind [ValidMq, initMq, SortedDescPrio, insertByPrio, sumSizes, sumSizes_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, sumSizes_app_add, so_ins, so_tail] | (simp [ValidMq, initMq, SortedDescPrio, insertByPrio, sumSizes, sumSizes_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, sumSizes_app_add, so_ins, so_tail]; omega)
theorem reach_ok (maxMsg maxMsgSize maxPrio : Nat) (ops : List MqOp) : ValidMq (runMq (initMq maxMsg maxMsgSize maxPrio) ops) := run_ok ops _ (init_ok maxMsg maxMsgSize maxPrio)
grind_pattern reach_ok => runMq (initMq maxMsg maxMsgSize maxPrio) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMq, initMq, SortedDescPrio, insertByPrio, sumSizes, sumSizes_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, sumSizes_app_add, so_ins, so_tail]; done) | grind [ValidMq, initMq, SortedDescPrio, insertByPrio, sumSizes, sumSizes_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, sumSizes_app_add, so_ins, so_tail] | (simp [ValidMq, initMq, SortedDescPrio, insertByPrio, sumSizes, sumSizes_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, sumSizes_app_add, so_ins, so_tail]; omega))
  · grind [ValidMq, stepMq, SortedDescPrio, insertByPrio, sumSizes, sumSizes_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, sumSizes_app_add, so_ins, so_tail]
  · grind [ValidMq, stepMq, SortedDescPrio, insertByPrio, sumSizes, sumSizes_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, sumSizes_app_add, so_ins, so_tail]
  · grind [ValidMq, stepMq, SortedDescPrio, insertByPrio, sumSizes, sumSizes_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, sumSizes_app_add, so_ins, so_tail]
  · (simp_all [SortedDescPrio, insertByPrio, sumSizes, initMq, stepMq, runMq, ValidMq, mqWitnessTrace, sumSizes_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, sumSizes_app_add, so_ins, so_tail]; done)
  · (simp_all [SortedDescPrio, insertByPrio, sumSizes, initMq, stepMq, runMq, ValidMq, mqWitnessTrace, sumSizes_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, sumSizes_app_add, so_ins, so_tail]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [SortedDescPrio, insertByPrio, sumSizes, sumSizes_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, sumSizes_app_add, so_ins, so_tail])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMq]) <;> (repeat' split) <;> first | rfl | grind [SortedDescPrio, insertByPrio, sumSizes, sumSizes_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, sumSizes_app_add, so_ins, so_tail]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [SortedDescPrio, insertByPrio, sumSizes, sumSizes_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, sumSizes_app_add, so_ins, so_tail])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMq]) <;> (repeat' split) <;> first | rfl | grind [SortedDescPrio, insertByPrio, sumSizes, sumSizes_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, sumSizes_app_add, so_ins, so_tail]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [SortedDescPrio, insertByPrio, sumSizes, sumSizes_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, sumSizes_app_add, so_ins, so_tail])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMq]) <;> (repeat' split) <;> first | rfl | grind [SortedDescPrio, insertByPrio, sumSizes, sumSizes_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, sumSizes_app_add, so_ins, so_tail]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [SortedDescPrio, insertByPrio, sumSizes, sumSizes_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, sumSizes_app_add, so_ins, so_tail])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMq]) <;> (repeat' split) <;> first | rfl | grind [SortedDescPrio, insertByPrio, sumSizes, sumSizes_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, sumSizes_app_add, so_ins, so_tail]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [SortedDescPrio, insertByPrio, sumSizes, sumSizes_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, sumSizes_app_add, so_ins, so_tail])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMq]) <;> (repeat' split) <;> first | rfl | grind [SortedDescPrio, insertByPrio, sumSizes, sumSizes_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, sumSizes_app_add, so_ins, so_tail]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [SortedDescPrio, insertByPrio, sumSizes, sumSizes_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, sumSizes_app_add, so_ins, so_tail])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMq]) <;> (repeat' split) <;> first | rfl | grind [SortedDescPrio, insertByPrio, sumSizes, sumSizes_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, sumSizes_app_add, so_ins, so_tail]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
