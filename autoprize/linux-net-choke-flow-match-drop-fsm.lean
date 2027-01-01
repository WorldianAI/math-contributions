/-
  AutoPrize (autoprize.org), problem linux-net-choke-flow-match-drop-fsm
  Accepted 2026-12-31, proof id 59779, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem allPosPkts_mem (l : List ChokePkt) (e : ChokePkt) (h : allPosPkts l) (hm : e ∈ l) : 1 ≤ e.bytes := by
  induction l <;> first | grind [allPosPkts] | grind (splits := 20) [allPosPkts, Option.isSome]
theorem sumPktBytes_append (l m : List ChokePkt) : sumPktBytes (l ++ m) = sumPktBytes l + sumPktBytes m := by
  induction l <;> first | grind [sumPktBytes] | grind (splits := 20) [sumPktBytes, Option.isSome]
theorem allPosPkts_append (l m : List ChokePkt) : allPosPkts (l ++ m) ↔ allPosPkts l ∧ allPosPkts m := by
  induction l <;> first | grind [allPosPkts] | grind (splits := 20) [allPosPkts, Option.isSome]
theorem allPosPkts_cat (l m : List ChokePkt) : allPosPkts (l ++ m) ↔ allPosPkts l ∧ allPosPkts m := by
  induction l <;> first | grind [allPosPkts] | grind (splits := 20) [allPosPkts, Option.isSome]
theorem allPosPkts_gp  (l : List ChokePkt) (x : ChokePkt) (h : allPosPkts l) (hm : x ∈ l) : (1 ≤ x.bytes) := by
  induction l <;> first | grind [allPosPkts] | grind (splits := 20) [allPosPkts, Option.isSome]
theorem sumPktBytes_app_add  (l m : List ChokePkt) : sumPktBytes  (l ++ m) = sumPktBytes  l + sumPktBytes  m := by
  induction l <;> first | grind [sumPktBytes] | grind (splits := 20) [sumPktBytes, Option.isSome]
--w104
theorem gp (l : List ChokePkt) : ∀ i c, getPktAt l i = some c → sumPktBytes l = sumPktBytes (removePktAt l i) + c.bytes ∧ l.length = (removePktAt l i).length + 1 ∧ (allPosPkts l → allPosPkts (removePktAt l i)) := by
  induction l with
  | nil => intro i c h; simp [getPktAt] at h
  | cons a t ih => intro i c h; cases i with
    | zero => simp [getPktAt] at h; subst h; refine ⟨?_, rfl, fun q => q.2⟩; simp only [sumPktBytes, removePktAt]; omega
    | succ i => simp only [getPktAt] at h; have q := ih i c h; refine ⟨?_, ?_, fun r => ⟨r.1, q.2.2 r.2⟩⟩ <;> simp only [sumPktBytes, removePktAt, List.length_cons] <;> omega

--stepalt have q := gp s.q _ _ (by assumption); (first | omega | (refine q.2.2 ?_; first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2.1 | exact h.2.2.2.2.1 | exact h.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.1))

theorem step_ok (s : ChokeState) (op : ChokeOp) (h : ValidChoke s) : ValidChoke (stepChoke s op) := by
  simp only [ValidChoke] at h
  cases op <;> (try simp only [stepChoke]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidChoke]); (repeat' apply And.intro) <;> first | omega | (have q := gp s.q _ _ (by assumption); (first | omega | (refine q.2.2 ?_; first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2.1 | exact h.2.2.2.2.1 | exact h.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.1))) | grind [ValidChoke, sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp] | grind (splits := 20) [ValidChoke, Option.isSome, sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidChoke, sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp]) | ((skip) <;> grind [ValidChoke, Option.isSome, sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp]) | (simp_all [Option.isSome]; grind [sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp]) | grind (splits := 25) (ematch := 10) [ValidChoke, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp]))
theorem run_ok (ops : List ChokeOp) : ∀ s, ValidChoke s → ValidChoke (runChoke s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (minIn maxIn limIn : Nat) : ValidChoke (initChoke minIn maxIn limIn) := by
  first | (simp [ValidChoke, initChoke, sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp]; done) | grind [ValidChoke, initChoke, sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp] | (simp [ValidChoke, initChoke, sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp]; omega)
theorem reach_ok (minIn maxIn limIn : Nat) (ops : List ChokeOp) : ValidChoke (runChoke (initChoke minIn maxIn limIn) ops) := run_ok ops _ (init_ok minIn maxIn limIn)
grind_pattern reach_ok => runChoke (initChoke minIn maxIn limIn) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidChoke, initChoke, sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp]; done) | grind [ValidChoke, initChoke, sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp] | (simp [ValidChoke, initChoke, sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp]; omega))
  · grind [ValidChoke, stepChoke, sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp]
  · grind [ValidChoke, stepChoke, sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp]
  · grind [ValidChoke, stepChoke, sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp]
  · grind [ValidChoke, stepChoke, sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp]
  · grind [ValidChoke, stepChoke, sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp]
  · grind [ValidChoke, stepChoke, sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp]
  · grind [ValidChoke, stepChoke, sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp]
  · grind [ValidChoke, stepChoke, sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp]
  · grind [ValidChoke, stepChoke, sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp]
  · (simp_all [sumPktBytes, allPosPkts, getPktAt, removePktAt, initChoke, stepChoke, runChoke, ValidChoke, chokeWitnessOps, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp]; done)
  · grind [ValidChoke, stepChoke, sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp]
  · (simp_all [sumPktBytes, allPosPkts, getPktAt, removePktAt, initChoke, stepChoke, runChoke, ValidChoke, chokeWitnessOps, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp]; done)
  · (simp_all [sumPktBytes, allPosPkts, getPktAt, removePktAt, initChoke, stepChoke, runChoke, ValidChoke, chokeWitnessOps, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepChoke]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepChoke]) <;> (repeat' split) <;> first | rfl | grind [sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepChoke]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepChoke]) <;> (repeat' split) <;> first | rfl | grind [sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepChoke]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepChoke]) <;> (repeat' split) <;> first | rfl | grind [sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepChoke]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepChoke]) <;> (repeat' split) <;> first | rfl | grind [sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepChoke]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepChoke]) <;> (repeat' split) <;> first | rfl | grind [sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepChoke]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepChoke]) <;> (repeat' split) <;> first | rfl | grind [sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepChoke]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepChoke]) <;> (repeat' split) <;> first | rfl | grind [sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp]))
  · (with_reducible apply run_ok; first | (simp [ValidChoke, initChoke, sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp]; done) | grind [ValidChoke, initChoke, sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp] | (simp [ValidChoke, initChoke, sumPktBytes, allPosPkts, getPktAt, removePktAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, gp]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
