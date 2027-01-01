/-
  AutoPrize (autoprize.org), problem linux-net-dsmark-tc-index-mask-fsm
  Accepted 2026-12-31, proof id 59944, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem allPosPkts_mem (l : List DsmarkPkt) (e : DsmarkPkt) (h : allPosPkts l) (hm : e ∈ l) : 1 ≤ e.bytes := by
  induction l <;> first | grind [allPosPkts] | grind (splits := 20) [allPosPkts, Option.isSome]
theorem sumPktBytes_append (l m : List DsmarkPkt) : sumPktBytes (l ++ m) = sumPktBytes l + sumPktBytes m := by
  induction l <;> first | grind [sumPktBytes] | grind (splits := 20) [sumPktBytes, Option.isSome]
theorem allPosPkts_append (l m : List DsmarkPkt) : allPosPkts (l ++ m) ↔ allPosPkts l ∧ allPosPkts m := by
  induction l <;> first | grind [allPosPkts] | grind (splits := 20) [allPosPkts, Option.isSome]
theorem allPosPkts_cat (l m : List DsmarkPkt) : allPosPkts (l ++ m) ↔ allPosPkts l ∧ allPosPkts m := by
  induction l <;> first | grind [allPosPkts] | grind (splits := 20) [allPosPkts, Option.isSome]
theorem allPosPkts_gp  (l : List DsmarkPkt) (x : DsmarkPkt) (h : allPosPkts l) (hm : x ∈ l) : (1 ≤ x.bytes) := by
  induction l <;> first | grind [allPosPkts] | grind (splits := 20) [allPosPkts, Option.isSome]
theorem sumPktBytes_app_add  (l m : List DsmarkPkt) : sumPktBytes  (l ++ m) = sumPktBytes  l + sumPktBytes  m := by
  induction l <;> first | grind [sumPktBytes] | grind (splits := 20) [sumPktBytes, Option.isSome]
theorem srl (i : Nat) (r : DsmarkRule) (l : List DsmarkRule) : (setRuleAt i r l).length = l.length := by
  induction l generalizing i <;> cases i <;> simp_all [setRuleAt]
theorem pa (l m : List DsmarkPkt) : sumPktBytes (l ++ m) = sumPktBytes l + sumPktBytes m := by
  induction l <;> grind [sumPktBytes]
theorem ap (l : List DsmarkPkt) (p : DsmarkPkt) (h : allPosPkts l) (h2 : 1 ≤ p.bytes) : allPosPkts (l ++ [p]) := by
  induction l <;> grind [allPosPkts]
theorem ml (n : Nat) : (mkRules n).length = n := by induction n <;> simp_all [mkRules]
theorem iz (n d l : Nat) : ValidDsmark (initDsmark n d l) := by
  refine ⟨by simp only [initDsmark, ml]; omega, by simp only [initDsmark, ml]; exact Nat.mod_lt _ (by omega), by simp only [initDsmark]; omega, by simp [initDsmark], trivial, rfl, Nat.le_refl _, rfl, rfl⟩
--nohint ml
--nohint iz

theorem step_ok (s : DsmarkState) (op : DsmarkOp) (h : ValidDsmark s) : ValidDsmark (stepDsmark s op) := by
  simp only [ValidDsmark] at h
  cases op <;> (try simp only [stepDsmark]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidDsmark]); (repeat' apply And.intro) <;> first | omega | grind [ValidDsmark, defaultRule, mkRules, getRule, setRuleAt, applyDsmark, sumPktBytes, allPosPkts, effRuleIdx, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, srl, pa, ap] | grind (splits := 20) [ValidDsmark, Option.isSome, defaultRule, mkRules, getRule, setRuleAt, applyDsmark, sumPktBytes, allPosPkts, effRuleIdx, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, srl, pa, ap] | (simp_all; done) | ((cases hq0 : s.lastDscp) <;> simp_all [Option.isSome] <;> grind [ValidDsmark, defaultRule, mkRules, getRule, setRuleAt, applyDsmark, sumPktBytes, allPosPkts, effRuleIdx, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, srl, pa, ap]) | ((cases hq0 : s.lastDscp) <;> grind [ValidDsmark, Option.isSome, defaultRule, mkRules, getRule, setRuleAt, applyDsmark, sumPktBytes, allPosPkts, effRuleIdx, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, srl, pa, ap]) | (simp_all [Option.isSome]; grind [defaultRule, mkRules, getRule, setRuleAt, applyDsmark, sumPktBytes, allPosPkts, effRuleIdx, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, srl, pa, ap]) | grind (splits := 25) (ematch := 10) [ValidDsmark, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, defaultRule, mkRules, getRule, setRuleAt, applyDsmark, sumPktBytes, allPosPkts, effRuleIdx, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, srl, pa, ap]))
theorem run_ok (ops : List DsmarkOp) : ∀ s, ValidDsmark s → ValidDsmark (runDsmark s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

theorem rz (ops : List DsmarkOp) : ∀ s : DsmarkState, ValidDsmark s → ValidDsmark (runDsmark s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons o r ih => intro s h; exact ih _ (step_ok s o h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i a b c ops
    exact rz ops _ (iz a b c)
  · grind [ValidDsmark, stepDsmark, defaultRule, mkRules, getRule, setRuleAt, applyDsmark, sumPktBytes, allPosPkts, effRuleIdx, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, srl, pa, ap]
  · grind [ValidDsmark, stepDsmark, defaultRule, mkRules, getRule, setRuleAt, applyDsmark, sumPktBytes, allPosPkts, effRuleIdx, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, srl, pa, ap]
  · (simp_all [defaultRule, mkRules, getRule, setRuleAt, applyDsmark, sumPktBytes, allPosPkts, initDsmark, effRuleIdx, stepDsmark, runDsmark, ValidDsmark, dsmarkWitnessOps, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, srl, pa, ap]; done)
  · (simp_all [defaultRule, mkRules, getRule, setRuleAt, applyDsmark, sumPktBytes, allPosPkts, initDsmark, effRuleIdx, stepDsmark, runDsmark, ValidDsmark, dsmarkWitnessOps, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, srl, pa, ap]; done)
  · (simp_all [defaultRule, mkRules, getRule, setRuleAt, applyDsmark, sumPktBytes, allPosPkts, initDsmark, effRuleIdx, stepDsmark, runDsmark, ValidDsmark, dsmarkWitnessOps, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, srl, pa, ap]; done)
  · (simp_all [defaultRule, mkRules, getRule, setRuleAt, applyDsmark, sumPktBytes, allPosPkts, initDsmark, effRuleIdx, stepDsmark, runDsmark, ValidDsmark, dsmarkWitnessOps, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, srl, pa, ap]; done)
  · (simp_all [defaultRule, mkRules, getRule, setRuleAt, applyDsmark, sumPktBytes, allPosPkts, initDsmark, effRuleIdx, stepDsmark, runDsmark, ValidDsmark, dsmarkWitnessOps, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, srl, pa, ap]; done)
  · grind [ValidDsmark, stepDsmark, defaultRule, mkRules, getRule, setRuleAt, applyDsmark, sumPktBytes, allPosPkts, effRuleIdx, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, srl, pa, ap]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDsmark]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [defaultRule, mkRules, getRule, setRuleAt, applyDsmark, sumPktBytes, allPosPkts, effRuleIdx, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, srl, pa, ap])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDsmark]) <;> (repeat' split) <;> first | rfl | grind [defaultRule, mkRules, getRule, setRuleAt, applyDsmark, sumPktBytes, allPosPkts, effRuleIdx, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, srl, pa, ap]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDsmark]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [defaultRule, mkRules, getRule, setRuleAt, applyDsmark, sumPktBytes, allPosPkts, effRuleIdx, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, srl, pa, ap])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDsmark]) <;> (repeat' split) <;> first | rfl | grind [defaultRule, mkRules, getRule, setRuleAt, applyDsmark, sumPktBytes, allPosPkts, effRuleIdx, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, srl, pa, ap]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDsmark]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [defaultRule, mkRules, getRule, setRuleAt, applyDsmark, sumPktBytes, allPosPkts, effRuleIdx, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, srl, pa, ap])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDsmark]) <;> (repeat' split) <;> first | rfl | grind [defaultRule, mkRules, getRule, setRuleAt, applyDsmark, sumPktBytes, allPosPkts, effRuleIdx, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, srl, pa, ap]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDsmark]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [defaultRule, mkRules, getRule, setRuleAt, applyDsmark, sumPktBytes, allPosPkts, effRuleIdx, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, srl, pa, ap])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDsmark]) <;> (repeat' split) <;> first | rfl | grind [defaultRule, mkRules, getRule, setRuleAt, applyDsmark, sumPktBytes, allPosPkts, effRuleIdx, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, srl, pa, ap]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDsmark]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [defaultRule, mkRules, getRule, setRuleAt, applyDsmark, sumPktBytes, allPosPkts, effRuleIdx, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, srl, pa, ap])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDsmark]) <;> (repeat' split) <;> first | rfl | grind [defaultRule, mkRules, getRule, setRuleAt, applyDsmark, sumPktBytes, allPosPkts, effRuleIdx, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, srl, pa, ap]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDsmark]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [defaultRule, mkRules, getRule, setRuleAt, applyDsmark, sumPktBytes, allPosPkts, effRuleIdx, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, srl, pa, ap])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDsmark]) <;> (repeat' split) <;> first | rfl | grind [defaultRule, mkRules, getRule, setRuleAt, applyDsmark, sumPktBytes, allPosPkts, effRuleIdx, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, srl, pa, ap]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDsmark]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [defaultRule, mkRules, getRule, setRuleAt, applyDsmark, sumPktBytes, allPosPkts, effRuleIdx, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, srl, pa, ap])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDsmark]) <;> (repeat' split) <;> first | rfl | grind [defaultRule, mkRules, getRule, setRuleAt, applyDsmark, sumPktBytes, allPosPkts, effRuleIdx, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, srl, pa, ap]))
  · (with_reducible apply run_ok; first | (simp [ValidDsmark, initDsmark, defaultRule, mkRules, getRule, setRuleAt, applyDsmark, sumPktBytes, allPosPkts, effRuleIdx, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, srl, pa, ap]; done) | grind [ValidDsmark, initDsmark, defaultRule, mkRules, getRule, setRuleAt, applyDsmark, sumPktBytes, allPosPkts, effRuleIdx, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, srl, pa, ap] | (simp [ValidDsmark, initDsmark, defaultRule, mkRules, getRule, setRuleAt, applyDsmark, sumPktBytes, allPosPkts, effRuleIdx, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, srl, pa, ap]; omega))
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
