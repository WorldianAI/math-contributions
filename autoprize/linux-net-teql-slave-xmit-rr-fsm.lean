/-
  AutoPrize (autoprize.org), problem linux-net-teql-slave-xmit-rr-fsm
  Accepted 2026-12-31, proof id 59772, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem allPos_mem (l : List Nat) (e : Nat) (h : allPos l) (hm : e ∈ l) : 1 ≤ e := by
  induction l <;> first | grind [allPos] | grind (splits := 20) [allPos, Option.isSome]
theorem sumNat_append (l m : List Nat) : sumNat (l ++ m) = sumNat l + sumNat m := by
  induction l <;> first | grind [sumNat] | grind (splits := 20) [sumNat, Option.isSome]
theorem sumSlavePkts_append (l m : List TeqlSlave) : sumSlavePkts (l ++ m) = sumSlavePkts l + sumSlavePkts m := by
  induction l <;> first | grind [sumSlavePkts] | grind (splits := 20) [sumSlavePkts, Option.isSome]
theorem sumSlaveBytes_append (l m : List TeqlSlave) : sumSlaveBytes (l ++ m) = sumSlaveBytes l + sumSlaveBytes m := by
  induction l <;> first | grind [sumSlaveBytes] | grind (splits := 20) [sumSlaveBytes, Option.isSome]
theorem allPos_append (l m : List Nat) : allPos (l ++ m) ↔ allPos l ∧ allPos m := by
  induction l <;> first | grind [allPos] | grind (splits := 20) [allPos, Option.isSome]
theorem setSlaveFlags_len_le (sid : Nat) (up busy : Bool) (l : List TeqlSlave) : (setSlaveFlags sid up busy l).length ≤ l.length := by
  induction l <;> first | grind [setSlaveFlags] | grind (splits := 20) [setSlaveFlags, Option.isSome]
theorem setSlaveFlags_len_eq (sid : Nat) (up busy : Bool) (l : List TeqlSlave) : (setSlaveFlags sid up busy l).length = l.length := by
  induction l <;> first | grind [setSlaveFlags] | grind (splits := 20) [setSlaveFlags, Option.isSome]
theorem sumSlavePkts_setSlaveFlags_eq (sid : Nat) (up busy : Bool) (l : List TeqlSlave) : sumSlavePkts (setSlaveFlags sid up busy l) = sumSlavePkts l := by
  induction l <;> first | grind [setSlaveFlags, sumSlavePkts] | grind (splits := 20) [setSlaveFlags, sumSlavePkts, Option.isSome]
theorem sumSlavePkts_setSlaveFlags_le (sid : Nat) (up busy : Bool) (l : List TeqlSlave) : sumSlavePkts (setSlaveFlags sid up busy l) ≤ sumSlavePkts l := by
  induction l <;> first | grind [setSlaveFlags, sumSlavePkts] | grind (splits := 20) [setSlaveFlags, sumSlavePkts, Option.isSome]
theorem sumSlaveBytes_setSlaveFlags_eq (sid : Nat) (up busy : Bool) (l : List TeqlSlave) : sumSlaveBytes (setSlaveFlags sid up busy l) = sumSlaveBytes l := by
  induction l <;> first | grind [setSlaveFlags, sumSlaveBytes] | grind (splits := 20) [setSlaveFlags, sumSlaveBytes, Option.isSome]
theorem sumSlaveBytes_setSlaveFlags_le (sid : Nat) (up busy : Bool) (l : List TeqlSlave) : sumSlaveBytes (setSlaveFlags sid up busy l) ≤ sumSlaveBytes l := by
  induction l <;> first | grind [setSlaveFlags, sumSlaveBytes] | grind (splits := 20) [setSlaveFlags, sumSlaveBytes, Option.isSome]
theorem allPos_cat (l m : List Nat) : allPos (l ++ m) ↔ allPos l ∧ allPos m := by
  induction l <;> first | grind [allPos] | grind (splits := 20) [allPos, Option.isSome]
theorem allPos_gp  (l : List Nat) (x : Nat) (h : allPos l) (hm : x ∈ l) : (1 ≤ x) := by
  induction l <;> first | grind [allPos] | grind (splits := 20) [allPos, Option.isSome]
theorem sumNat_app_add  (l m : List Nat) : sumNat  (l ++ m) = sumNat  l + sumNat  m := by
  induction l <;> first | grind [sumNat] | grind (splits := 20) [sumNat, Option.isSome]
theorem sumSlavePkts_app_add  (l m : List TeqlSlave) : sumSlavePkts  (l ++ m) = sumSlavePkts  l + sumSlavePkts  m := by
  induction l <;> first | grind [sumSlavePkts] | grind (splits := 20) [sumSlavePkts, Option.isSome]
theorem sumSlaveBytes_app_add  (l m : List TeqlSlave) : sumSlaveBytes  (l ++ m) = sumSlaveBytes  l + sumSlaveBytes  m := by
  induction l <;> first | grind [sumSlaveBytes] | grind (splits := 20) [sumSlaveBytes, Option.isSome]
--w103
theorem cl (b : Nat) (l : List TeqlSlave) : ∀ i, (chargeSlaveAt i b l).length = l.length ∧ (i < l.length → sumSlavePkts (chargeSlaveAt i b l) = sumSlavePkts l + 1 ∧ sumSlaveBytes (chargeSlaveAt i b l) = sumSlaveBytes l + b) := by
  induction l with
  | nil => intro i; simp [chargeSlaveAt]
  | cons a t ih =>
    intro i; simp only [chargeSlaveAt]; split
    · refine ⟨rfl, fun _ => ?_⟩; simp only [sumSlavePkts, sumSlaveBytes]; omega
    · rename_i c; simp at c; have q := ih (i - 1); refine ⟨by simp [q.1], fun h => ?_⟩
      simp only [List.length_cons] at h; have r := q.2 (by omega); simp only [sumSlavePkts, sumSlaveBytes]; omega
theorem fa (l : List TeqlSlave) (a n : Nat) : ∀ o i, findReadyAux l a o n = some i → 0 < l.length → i < l.length := by
  induction n with
  | zero => intro o i h; simp [findReadyAux] at h
  | succ n ih => intro o i h hl; simp only [findReadyAux] at h; split at h
                 · split at h
                   · cases h; exact Nat.mod_lt _ hl
                   · exact ih _ _ h hl
                 · cases h
theorem fr (l : List TeqlSlave) (a i : Nat) (h : findReadySlave l a = some i) : i < l.length := by
  unfold findReadySlave at h; split at h
  · cases h
  · rename_i c; refine fa _ _ _ _ _ h ?_; cases l <;> simp_all
theorem ch (l : List TeqlSlave) (a i b : Nat) (h : findReadySlave l a = some i) : (chargeSlaveAt i b l).length = l.length ∧ sumSlavePkts (chargeSlaveAt i b l) = sumSlavePkts l + 1 ∧ sumSlaveBytes (chargeSlaveAt i b l) = sumSlaveBytes l + b ∧ (i + 1) % l.length < l.length := by
  have q := fr _ _ _ h; exact ⟨(cl b l i).1, ((cl b l i).2 q).1, ((cl b l i).2 q).2, Nat.mod_lt _ (by omega)⟩
theorem sf (k : Nat) (u v : Bool) (l : List TeqlSlave) : (setSlaveFlags k u v l).length = l.length ∧ sumSlavePkts (setSlaveFlags k u v l) = sumSlavePkts l ∧ sumSlaveBytes (setSlaveFlags k u v l) = sumSlaveBytes l := by
  induction l with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons a t ih => simp only [setSlaveFlags, List.length_cons, sumSlavePkts, sumSlaveBytes, ih.1, ih.2.1, ih.2.2]; split <;> simp
theorem qa (l : List Nat) (b : Nat) : sumNat (l ++ [b]) = sumNat l + b ∧ (allPos l → 1 ≤ b → allPos (l ++ [b])) := by
  induction l with
  | nil => simp [sumNat, allPos]
  | cons a t ih => refine ⟨by simp only [List.cons_append, sumNat, ih.1]; omega, fun h hb => ⟨h.1, ih.2 h.2 hb⟩⟩
--nohint cl
--nohint fa
--nohint fr


theorem step_ok (s : TeqlState) (op : TeqlOp) (h : ValidTeql s) : ValidTeql (stepTeql s op) := by
  simp only [ValidTeql] at h
  cases op <;> (try simp only [stepTeql]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidTeql]); (repeat' apply And.intro) <;> first | omega | grind [ValidTeql, sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa] | grind (splits := 20) [ValidTeql, Option.isSome, sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidTeql, sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa]) | ((skip) <;> grind [ValidTeql, Option.isSome, sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa]) | (simp_all [Option.isSome]; grind [sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa]) | grind (splits := 25) (ematch := 10) [ValidTeql, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa]))
theorem run_ok (ops : List TeqlOp) : ∀ s, ValidTeql s → ValidTeql (runTeql s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

theorem mk0 (n : Nat) : ∀ i, (mkSlavesAux i n).length = n ∧ sumSlavePkts (mkSlavesAux i n) = 0 ∧ sumSlaveBytes (mkSlavesAux i n) = 0 := by
  induction n with
  | zero => intro i; exact ⟨rfl, rfl, rfl⟩
  | succ n ih => intro i; have q := ih (i + 1); refine ⟨by simp [mkSlavesAux, q.1], ?_, ?_⟩ <;> simp [mkSlavesAux, sumSlavePkts, sumSlaveBytes, q]
theorem inv (n m : Nat) : ValidTeql (initTeql n m) := by
  have q := mk0 (max 1 n) 0
  simp only [ValidTeql, initTeql, q.1, q.2.1, q.2.2]; (repeat' apply And.intro) <;> first | trivial | omega | rfl | (simp [allPos, sumNat]; done)
--nohint mk0
--nohint inv

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i n m ops
    exact run_ok ops _ (inv n m)
  · rename_i s b i hv h1 h
    exact fr _ _ _ h
  · grind [ValidTeql, stepTeql, sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa]
  · grind [ValidTeql, stepTeql, sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa]
  · grind [ValidTeql, stepTeql, sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa]
  · grind [ValidTeql, stepTeql, sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa]
  · grind [ValidTeql, stepTeql, sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa]
  · grind [ValidTeql, stepTeql, sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa]
  · grind [ValidTeql, stepTeql, sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa]
  · grind [ValidTeql, stepTeql, sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa]
  · grind [ValidTeql, stepTeql, sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa]
  · grind [ValidTeql, stepTeql, sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa]
  · grind [ValidTeql, stepTeql, sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa]
  · grind [ValidTeql, stepTeql, sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTeql]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTeql]) <;> (repeat' split) <;> first | rfl | grind [sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTeql]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTeql]) <;> (repeat' split) <;> first | rfl | grind [sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTeql]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTeql]) <;> (repeat' split) <;> first | rfl | grind [sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTeql]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTeql]) <;> (repeat' split) <;> first | rfl | grind [sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTeql]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTeql]) <;> (repeat' split) <;> first | rfl | grind [sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTeql]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTeql]) <;> (repeat' split) <;> first | rfl | grind [sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa]))
  · (with_reducible apply run_ok; first | (simp [ValidTeql, initTeql, sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa]; done) | grind [ValidTeql, initTeql, sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa] | (simp [ValidTeql, initTeql, sumNat, allPos, sumSlavePkts, sumSlaveBytes, mkSlavesAux, findReadyAux, findReadySlave, chargeSlaveAt, setSlaveFlags, allPos_mem, sumNat_append, sumSlavePkts_append, sumSlaveBytes_append, allPos_append, setSlaveFlags_len_le, setSlaveFlags_len_eq, sumSlavePkts_setSlaveFlags_eq, sumSlavePkts_setSlaveFlags_le, sumSlaveBytes_setSlaveFlags_eq, sumSlaveBytes_setSlaveFlags_le, allPos_cat, allPos_gp, sumNat_app_add, sumSlavePkts_app_add, sumSlaveBytes_app_add, ch, sf, qa]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
