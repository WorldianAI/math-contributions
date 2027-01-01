/-
  AutoPrize (autoprize.org), problem linux-net-sch-choke-flow-match-fsm
  Accepted 2026-12-31, proof id 59781, first solver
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
theorem ra (l : List ChokePkt) : ∀ i c r, removeAt i l = some (c, r) → sumPktBytes l = sumPktBytes r + c.bytes ∧ l.length = r.length + 1 ∧ (allPosPkts l → allPosPkts r) := by
  induction l with
  | nil => intro i c r h; simp [removeAt] at h
  | cons a t ih => intro i c r h; simp only [removeAt] at h; split at h
                   · cases h; refine ⟨?_, rfl, fun q => q.2⟩; simp only [sumPktBytes]; omega
                   · split at h
                     · cases h
                     · rename_i x y e; cases h; have q := ih _ _ _ e; refine ⟨?_, ?_, fun r => ⟨r.1, q.2.2 r.2⟩⟩ <;> simp only [sumPktBytes, List.length_cons] <;> omega
theorem mt (l : List ChokePkt) (i f : Nat) (c : ChokePkt) (r : List ChokePkt) (h : (if l.length == 0 then none
          else
            match removeAt (i % l.length) l with
            | some (q, rest) => if q.flowId == f then some (q, rest) else none
            | none => none) = some (c, r)) : sumPktBytes l = sumPktBytes r + c.bytes ∧ l.length = r.length + 1 ∧ (allPosPkts l → allPosPkts r) := by
  split at h
  · cases h
  · split at h
    · split at h
      · cases h; exact ra _ _ _ _ (by assumption)
      · cases h
    · cases h
--nohint mt
--stepalt have q := mt _ _ _ _ _ (by assumption); first | omega | exact q.2.2 h.2.2.2.1
--stepalt have q := mt _ _ _ _ _ (by simpa using (by assumption)); first | omega | exact q.2.2 h.2.2.2.1


theorem step_ok (s : ChokeState) (op : ChokeOp) (h : ValidChoke s) : ValidChoke (stepChoke s op) := by
  simp only [ValidChoke] at h
  cases op <;> (try simp only [stepChoke]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidChoke]); (repeat' apply And.intro) <;> first | omega | (have q := mt _ _ _ _ _ (by assumption); first | omega | exact q.2.2 h.2.2.2.1) | (have q := mt _ _ _ _ _ (by simpa using (by assumption)); first | omega | exact q.2.2 h.2.2.2.1) | grind [ValidChoke, sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra] | grind (splits := 20) [ValidChoke, Option.isSome, sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidChoke, sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra]) | ((skip) <;> grind [ValidChoke, Option.isSome, sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra]) | (simp_all [Option.isSome]; grind [sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra]) | grind (splits := 25) (ematch := 10) [ValidChoke, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra]))
theorem run_ok (ops : List ChokeOp) : ∀ s, ValidChoke s → ValidChoke (runChoke s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (limIn minIn : Nat) : ValidChoke (initChoke limIn minIn) := by
  first | (simp [ValidChoke, initChoke, sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra]; done) | grind [ValidChoke, initChoke, sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra] | (simp [ValidChoke, initChoke, sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra]; omega)
theorem reach_ok (limIn minIn : Nat) (ops : List ChokeOp) : ValidChoke (runChoke (initChoke limIn minIn) ops) := run_ok ops _ (init_ok limIn minIn)
grind_pattern reach_ok => runChoke (initChoke limIn minIn) ops

theorem pdummy : True := trivial

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidChoke, initChoke, sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra]; done) | grind [ValidChoke, initChoke, sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra] | (simp [ValidChoke, initChoke, sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra]; omega))
  · grind [ValidChoke, stepChoke, sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra]
  · rename_i s f b i d q r hv h1 h2 h3 h4 h5
    have z := (ra _ _ _ _ h4).2.1
    have a1 : (b == 0) = false := by simp; omega
    have a2 : ¬ s.queue.length < s.minTh := by omega
    have a3 : (s.queue.length == 0) = false := by simp; intro e; rw [e] at h3; simp at h3
    have a4 : (q.flowId == f) = true := by simp [h5]
    simp only [stepChoke, a1, a2, a3, a4, h4, if_true, if_false, Bool.false_eq_true]; omega
  · grind [ValidChoke, stepChoke, sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra]
  · grind [ValidChoke, stepChoke, sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra]
  · grind [ValidChoke, stepChoke, sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra]
  · grind [ValidChoke, stepChoke, sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra]
  · grind [ValidChoke, stepChoke, sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra]
  · grind [ValidChoke, stepChoke, sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra]
  · grind [ValidChoke, stepChoke, sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra]
  · grind [ValidChoke, stepChoke, sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra]
  · grind [ValidChoke, stepChoke, sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra]
  · grind [ValidChoke, stepChoke, sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra]
  · grind [ValidChoke, stepChoke, sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepChoke]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepChoke]) <;> (repeat' split) <;> first | rfl | grind [sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepChoke]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepChoke]) <;> (repeat' split) <;> first | rfl | grind [sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepChoke]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepChoke]) <;> (repeat' split) <;> first | rfl | grind [sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepChoke]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepChoke]) <;> (repeat' split) <;> first | rfl | grind [sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepChoke]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepChoke]) <;> (repeat' split) <;> first | rfl | grind [sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepChoke]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepChoke]) <;> (repeat' split) <;> first | rfl | grind [sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepChoke]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepChoke]) <;> (repeat' split) <;> first | rfl | grind [sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepChoke]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepChoke]) <;> (repeat' split) <;> first | rfl | grind [sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra]))
  · (with_reducible apply run_ok; first | (simp [ValidChoke, initChoke, sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra]; done) | grind [ValidChoke, initChoke, sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra] | (simp [ValidChoke, initChoke, sumPktBytes, allPosPkts, removeAt, allPosPkts_mem, sumPktBytes_append, allPosPkts_append, allPosPkts_cat, allPosPkts_gp, sumPktBytes_app_add, ra]; omega))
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
