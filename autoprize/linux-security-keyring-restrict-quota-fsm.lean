/-
  AutoPrize (autoprize.org), problem linux-security-keyring-restrict-quota-fsm
  Accepted 2026-12-31, proof id 59847, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findKey_mem (k : Nat) (l : List KeyEntry) (e : KeyEntry) (h : findKey k l = some e) : e ∈ l ∧ e.keyId = k := by
  induction l <;> first | grind [findKey] | grind (splits := 20) [findKey, Option.isSome]
theorem findKey_none (k : Nat) (l : List KeyEntry) (h : findKey k l = none) : ∀ e ∈ l, e.keyId ≠ k := by
  induction l <;> first | grind [findKey] | grind (splits := 20) [findKey, Option.isSome]
theorem findKey_isNone (k : Nat) (l : List KeyEntry) (h : (findKey k l).isSome = false) : findKey k l = none := by
  induction l <;> first | grind [findKey, Option.isSome] | grind (splits := 20) [findKey, Option.isSome, Option.isSome]
theorem AllKeysPos_findKey (k : Nat) (l : List KeyEntry) (e : KeyEntry) (hl : AllKeysPos l) (h : findKey k l = some e) : 0 < e.keyId := by
  induction l <;> first | grind [findKey, AllKeysPos] | grind (splits := 20) [findKey, AllKeysPos, Option.isSome]
theorem AllTrusted_findKey (k : Nat) (l : List KeyEntry) (e : KeyEntry) (hl : AllTrusted l) (h : findKey k l = some e) : e.trusted = true := by
  induction l <;> first | grind [findKey, AllTrusted] | grind (splits := 20) [findKey, AllTrusted, Option.isSome]
theorem removeKey_mem (k : Nat) (l : List KeyEntry) (x : KeyEntry) (h : x ∈ removeKey k l) : x ∈ l := by
  induction l <;> first | grind [removeKey] | grind (splits := 20) [removeKey, Option.isSome]
theorem AllKeysPos_removeKey (k : Nat) (l : List KeyEntry) (h : AllKeysPos l) : AllKeysPos (removeKey k l) := by
  induction l <;> first | grind [removeKey, AllKeysPos] | grind (splits := 20) [removeKey, AllKeysPos, Option.isSome]
theorem AllTrusted_removeKey (k : Nat) (l : List KeyEntry) (h : AllTrusted l) : AllTrusted (removeKey k l) := by
  induction l <;> first | grind [removeKey, AllTrusted] | grind (splits := 20) [removeKey, AllTrusted, Option.isSome]
theorem AllKeysPos_mem (l : List KeyEntry) (e : KeyEntry) (h : AllKeysPos l) (hm : e ∈ l) : 0 < e.keyId := by
  induction l <;> first | grind [AllKeysPos] | grind (splits := 20) [AllKeysPos, Option.isSome]
theorem AllTrusted_mem (l : List KeyEntry) (e : KeyEntry) (h : AllTrusted l) (hm : e ∈ l) : e.trusted = true := by
  induction l <;> first | grind [AllTrusted] | grind (splits := 20) [AllTrusted, Option.isSome]
theorem AllKeysPos_append (l m : List KeyEntry) : AllKeysPos (l ++ m) ↔ AllKeysPos l ∧ AllKeysPos m := by
  induction l <;> first | grind [AllKeysPos] | grind (splits := 20) [AllKeysPos, Option.isSome]
theorem AllTrusted_append (l m : List KeyEntry) : AllTrusted (l ++ m) ↔ AllTrusted l ∧ AllTrusted m := by
  induction l <;> first | grind [AllTrusted] | grind (splits := 20) [AllTrusted, Option.isSome]
theorem AllKeysPos_cat (l m : List KeyEntry) : AllKeysPos (l ++ m) ↔ AllKeysPos l ∧ AllKeysPos m := by
  induction l <;> first | grind [AllKeysPos] | grind (splits := 20) [AllKeysPos, Option.isSome]
theorem AllTrusted_cat (l m : List KeyEntry) : AllTrusted (l ++ m) ↔ AllTrusted l ∧ AllTrusted m := by
  induction l <;> first | grind [AllTrusted] | grind (splits := 20) [AllTrusted, Option.isSome]
theorem findKey_gs (kid : Nat) (l : List KeyEntry) (x : KeyEntry) (h : findKey kid l = some x) : x ∈ l ∧ (x.keyId == kid) := by
  induction l <;> first | grind [findKey] | grind (splits := 20) [findKey, Option.isSome]
theorem findKey_gn (kid : Nat) (l : List KeyEntry) (h : findKey kid l = none) : ∀ x ∈ l, ¬(x.keyId == kid) := by
  induction l <;> first | grind [findKey] | grind (splits := 20) [findKey, Option.isSome]
theorem removeKey_gm (kid : Nat) (l : List KeyEntry) (x : KeyEntry) (h : x ∈ removeKey kid l) : x ∈ l := by
  induction l <;> first | grind [removeKey] | grind (splits := 20) [removeKey, Option.isSome]
theorem removeKey_gi (kid : Nat) (l : List KeyEntry) (x : KeyEntry) : x ∈ removeKey kid l ↔ x ∈ l ∧ ¬(x.keyId == kid) := by
  induction l <;> first | grind [removeKey] | grind (splits := 20) [removeKey, Option.isSome]
theorem allTrustedBool_ga  (l : List KeyEntry) : allTrustedBool  l = true ↔ ∀ x ∈ l, (x.trusted) := by
  induction l <;> first | grind [allTrustedBool] | grind (splits := 20) [allTrustedBool, Option.isSome]
theorem AllKeysPos_gp  (l : List KeyEntry) (x : KeyEntry) (h : AllKeysPos l) (hm : x ∈ l) : (0 < x.keyId) := by
  induction l <;> first | grind [AllKeysPos] | grind (splits := 20) [AllKeysPos, Option.isSome]
theorem AllTrusted_gp  (l : List KeyEntry) (x : KeyEntry) (h : AllTrusted l) (hm : x ∈ l) : (x.trusted = true) := by
  induction l <;> first | grind [AllTrusted] | grind (splits := 20) [AllTrusted, Option.isSome]
theorem allTrustedBool_app_and  (l m : List KeyEntry) : allTrustedBool  (l ++ m) = (allTrustedBool  l && allTrustedBool  m) := by
  induction l <;> first | grind [allTrustedBool] | grind (splits := 20) [allTrustedBool, Option.isSome]
theorem UniqueKeyIds_n_hh (l : List KeyEntry) : (UniqueKeyIds l) ↔ (l.map (·.keyId)).Nodup := by
  induction l with
  | nil => simp [UniqueKeyIds]
  | cons a0 t ih => simp only [UniqueKeyIds, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem removeKey_trusted_s_hh (kid : Nat) (l : List KeyEntry) : ((removeKey kid l).map (·.trusted)).Sublist (l.map (·.trusted)) := by
  induction l with
  | nil => simp [removeKey]
  | cons a0 t ih =>
    simp only [removeKey, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem removeKey_keyId_s_hh (kid : Nat) (l : List KeyEntry) : ((removeKey kid l).map (·.keyId)).Sublist (l.map (·.keyId)) := by
  induction l with
  | nil => simp [removeKey]
  | cons a0 t ih =>
    simp only [removeKey, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem UniqueKeyIds_ap_id (a : KeyEntry) (l : List KeyEntry) (h : UniqueKeyIds l) (h2 : ∀ x ∈ l, x.keyId ≠ a.keyId) : UniqueKeyIds (l ++ [a]) := by
  rw [UniqueKeyIds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem UniqueKeyIds_removeKey_id (kid : Nat) (l : List KeyEntry) (h : UniqueKeyIds l) : UniqueKeyIds (removeKey kid l) := by
  rw [UniqueKeyIds_n_hh] at h ⊢; exact h.sublist (removeKey_keyId_s_hh kid l)
theorem fz (x : Nat) (l : List KeyEntry) (h : ∀ k ∈ l, k.keyId ≠ x) : removeKey x l = l := by
  induction l <;> grind [removeKey]
theorem mr (x : Nat) (k : KeyEntry) (l : List KeyEntry) (h : k ∈ removeKey x l) : k ∈ l := by
  induction l <;> grind [removeKey]
theorem ur (x : Nat) (l : List KeyEntry) (h : UniqueKeyIds l) : UniqueKeyIds (removeKey x l) := by
  induction l <;> grind [UniqueKeyIds, removeKey, mr]
theorem lr (x : Nat) (l : List KeyEntry) (h : UniqueKeyIds l) (h2 : (findKey x l).isSome = true) : (removeKey x l).length + 1 = l.length := by
  induction l with
  | nil => simp [findKey] at h2
  | cons a t ih =>
    simp only [findKey] at h2; simp only [removeKey]
    by_cases q : a.keyId = x
    · subst q; simp only [beq_self_eq_true, if_true, List.length_cons]
      rw [fz _ _ (fun k hk e => h.1 k hk e.symm)]
    · have q2 : (a.keyId == x) = false := by simpa using q
      simp only [q2, Bool.false_eq_true, if_false, List.length_cons] at h2 ⊢
      rw [ih h.2 h2]
theorem ab (l : List KeyEntry) (h : allTrustedBool l = true) : AllTrusted l := by
  induction l with
  | nil => trivial
  | cons a t ih => simp only [allTrustedBool, Bool.and_eq_true] at h; exact ⟨h.1, ih h.2⟩
--nohint fz
--nohint mr

theorem step_ok (s : KeyringState) (op : KeyringOp) (h : ValidKeyring s) : ValidKeyring (stepKeyring s op) := by
  simp only [ValidKeyring] at h
  cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidKeyring]); (repeat' apply And.intro) <;> first | omega | grind [ValidKeyring, findKey, removeKey, allTrustedBool, AllKeysPos, UniqueKeyIds, AllTrusted, findKey_mem, findKey_none, findKey_isNone, AllKeysPos_findKey, AllTrusted_findKey, removeKey_mem, AllKeysPos_removeKey, AllTrusted_removeKey, AllKeysPos_mem, AllTrusted_mem, AllKeysPos_append, AllTrusted_append, AllKeysPos_cat, AllTrusted_cat, findKey_gs, findKey_gn, removeKey_gm, removeKey_gi, allTrustedBool_ga, AllKeysPos_gp, AllTrusted_gp, allTrustedBool_app_and, UniqueKeyIds_ap_id, UniqueKeyIds_removeKey_id, ur, lr, ab] | grind (splits := 20) [ValidKeyring, Option.isSome, findKey, removeKey, allTrustedBool, AllKeysPos, UniqueKeyIds, AllTrusted, findKey_mem, findKey_none, findKey_isNone, AllKeysPos_findKey, AllTrusted_findKey, removeKey_mem, AllKeysPos_removeKey, AllTrusted_removeKey, AllKeysPos_mem, AllTrusted_mem, AllKeysPos_append, AllTrusted_append, AllKeysPos_cat, AllTrusted_cat, findKey_gs, findKey_gn, removeKey_gm, removeKey_gi, allTrustedBool_ga, AllKeysPos_gp, AllTrusted_gp, allTrustedBool_app_and, UniqueKeyIds_ap_id, UniqueKeyIds_removeKey_id, ur, lr, ab] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidKeyring, findKey, removeKey, allTrustedBool, AllKeysPos, UniqueKeyIds, AllTrusted, findKey_mem, findKey_none, findKey_isNone, AllKeysPos_findKey, AllTrusted_findKey, removeKey_mem, AllKeysPos_removeKey, AllTrusted_removeKey, AllKeysPos_mem, AllTrusted_mem, AllKeysPos_append, AllTrusted_append, AllKeysPos_cat, AllTrusted_cat, findKey_gs, findKey_gn, removeKey_gm, removeKey_gi, allTrustedBool_ga, AllKeysPos_gp, AllTrusted_gp, allTrustedBool_app_and, UniqueKeyIds_ap_id, UniqueKeyIds_removeKey_id, ur, lr, ab]) | ((skip) <;> grind [ValidKeyring, Option.isSome, findKey, removeKey, allTrustedBool, AllKeysPos, UniqueKeyIds, AllTrusted, findKey_mem, findKey_none, findKey_isNone, AllKeysPos_findKey, AllTrusted_findKey, removeKey_mem, AllKeysPos_removeKey, AllTrusted_removeKey, AllKeysPos_mem, AllTrusted_mem, AllKeysPos_append, AllTrusted_append, AllKeysPos_cat, AllTrusted_cat, findKey_gs, findKey_gn, removeKey_gm, removeKey_gi, allTrustedBool_ga, AllKeysPos_gp, AllTrusted_gp, allTrustedBool_app_and, UniqueKeyIds_ap_id, UniqueKeyIds_removeKey_id, ur, lr, ab]) | (simp_all [Option.isSome]; grind [findKey, removeKey, allTrustedBool, AllKeysPos, UniqueKeyIds, AllTrusted, findKey_mem, findKey_none, findKey_isNone, AllKeysPos_findKey, AllTrusted_findKey, removeKey_mem, AllKeysPos_removeKey, AllTrusted_removeKey, AllKeysPos_mem, AllTrusted_mem, AllKeysPos_append, AllTrusted_append, AllKeysPos_cat, AllTrusted_cat, findKey_gs, findKey_gn, removeKey_gm, removeKey_gi, allTrustedBool_ga, AllKeysPos_gp, AllTrusted_gp, allTrustedBool_app_and, UniqueKeyIds_ap_id, UniqueKeyIds_removeKey_id, ur, lr, ab]) | grind (splits := 25) (ematch := 10) [ValidKeyring, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findKey, removeKey, allTrustedBool, AllKeysPos, UniqueKeyIds, AllTrusted, findKey_mem, findKey_none, findKey_isNone, AllKeysPos_findKey, AllTrusted_findKey, removeKey_mem, AllKeysPos_removeKey, AllTrusted_removeKey, AllKeysPos_mem, AllTrusted_mem, AllKeysPos_append, AllTrusted_append, AllKeysPos_cat, AllTrusted_cat, findKey_gs, findKey_gn, removeKey_gm, removeKey_gi, allTrustedBool_ga, AllKeysPos_gp, AllTrusted_gp, allTrustedBool_app_and, UniqueKeyIds_ap_id, UniqueKeyIds_removeKey_id, ur, lr, ab]))
theorem run_ok (ops : List KeyringOp) : ∀ s, ValidKeyring s → ValidKeyring (runKeyring s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (mk : Nat) : ValidKeyring (initKeyring mk) := by
  first | (simp [ValidKeyring, initKeyring, findKey, removeKey, allTrustedBool, AllKeysPos, UniqueKeyIds, AllTrusted, findKey_mem, findKey_none, findKey_isNone, AllKeysPos_findKey, AllTrusted_findKey, removeKey_mem, AllKeysPos_removeKey, AllTrusted_removeKey, AllKeysPos_mem, AllTrusted_mem, AllKeysPos_append, AllTrusted_append, AllKeysPos_cat, AllTrusted_cat, findKey_gs, findKey_gn, removeKey_gm, removeKey_gi, allTrustedBool_ga, AllKeysPos_gp, AllTrusted_gp, allTrustedBool_app_and, UniqueKeyIds_ap_id, UniqueKeyIds_removeKey_id, ur, lr, ab]; done) | grind [ValidKeyring, initKeyring, findKey, removeKey, allTrustedBool, AllKeysPos, UniqueKeyIds, AllTrusted, findKey_mem, findKey_none, findKey_isNone, AllKeysPos_findKey, AllTrusted_findKey, removeKey_mem, AllKeysPos_removeKey, AllTrusted_removeKey, AllKeysPos_mem, AllTrusted_mem, AllKeysPos_append, AllTrusted_append, AllKeysPos_cat, AllTrusted_cat, findKey_gs, findKey_gn, removeKey_gm, removeKey_gi, allTrustedBool_ga, AllKeysPos_gp, AllTrusted_gp, allTrustedBool_app_and, UniqueKeyIds_ap_id, UniqueKeyIds_removeKey_id, ur, lr, ab] | (simp [ValidKeyring, initKeyring, findKey, removeKey, allTrustedBool, AllKeysPos, UniqueKeyIds, AllTrusted, findKey_mem, findKey_none, findKey_isNone, AllKeysPos_findKey, AllTrusted_findKey, removeKey_mem, AllKeysPos_removeKey, AllTrusted_removeKey, AllKeysPos_mem, AllTrusted_mem, AllKeysPos_append, AllTrusted_append, AllKeysPos_cat, AllTrusted_cat, findKey_gs, findKey_gn, removeKey_gm, removeKey_gi, allTrustedBool_ga, AllKeysPos_gp, AllTrusted_gp, allTrustedBool_app_and, UniqueKeyIds_ap_id, UniqueKeyIds_removeKey_id, ur, lr, ab]; omega)
theorem reach_ok (mk : Nat) (ops : List KeyringOp) : ValidKeyring (runKeyring (initKeyring mk) ops) := run_ok ops _ (init_ok mk)
grind_pattern reach_ok => runKeyring (initKeyring mk) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidKeyring, initKeyring, findKey, removeKey, allTrustedBool, AllKeysPos, UniqueKeyIds, AllTrusted, findKey_mem, findKey_none, findKey_isNone, AllKeysPos_findKey, AllTrusted_findKey, removeKey_mem, AllKeysPos_removeKey, AllTrusted_removeKey, AllKeysPos_mem, AllTrusted_mem, AllKeysPos_append, AllTrusted_append, AllKeysPos_cat, AllTrusted_cat, findKey_gs, findKey_gn, removeKey_gm, removeKey_gi, allTrustedBool_ga, AllKeysPos_gp, AllTrusted_gp, allTrustedBool_app_and, UniqueKeyIds_ap_id, UniqueKeyIds_removeKey_id, ur, lr, ab]; done) | grind [ValidKeyring, initKeyring, findKey, removeKey, allTrustedBool, AllKeysPos, UniqueKeyIds, AllTrusted, findKey_mem, findKey_none, findKey_isNone, AllKeysPos_findKey, AllTrusted_findKey, removeKey_mem, AllKeysPos_removeKey, AllTrusted_removeKey, AllKeysPos_mem, AllTrusted_mem, AllKeysPos_append, AllTrusted_append, AllKeysPos_cat, AllTrusted_cat, findKey_gs, findKey_gn, removeKey_gm, removeKey_gi, allTrustedBool_ga, AllKeysPos_gp, AllTrusted_gp, allTrustedBool_app_and, UniqueKeyIds_ap_id, UniqueKeyIds_removeKey_id, ur, lr, ab] | (simp [ValidKeyring, initKeyring, findKey, removeKey, allTrustedBool, AllKeysPos, UniqueKeyIds, AllTrusted, findKey_mem, findKey_none, findKey_isNone, AllKeysPos_findKey, AllTrusted_findKey, removeKey_mem, AllKeysPos_removeKey, AllTrusted_removeKey, AllKeysPos_mem, AllTrusted_mem, AllKeysPos_append, AllTrusted_append, AllKeysPos_cat, AllTrusted_cat, findKey_gs, findKey_gn, removeKey_gm, removeKey_gi, allTrustedBool_ga, AllKeysPos_gp, AllTrusted_gp, allTrustedBool_app_and, UniqueKeyIds_ap_id, UniqueKeyIds_removeKey_id, ur, lr, ab]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKey, removeKey, allTrustedBool, AllKeysPos, UniqueKeyIds, AllTrusted, findKey_mem, findKey_none, findKey_isNone, AllKeysPos_findKey, AllTrusted_findKey, removeKey_mem, AllKeysPos_removeKey, AllTrusted_removeKey, AllKeysPos_mem, AllTrusted_mem, AllKeysPos_append, AllTrusted_append, AllKeysPos_cat, AllTrusted_cat, findKey_gs, findKey_gn, removeKey_gm, removeKey_gi, allTrustedBool_ga, AllKeysPos_gp, AllTrusted_gp, allTrustedBool_app_and, UniqueKeyIds_ap_id, UniqueKeyIds_removeKey_id, ur, lr, ab])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [findKey, removeKey, allTrustedBool, AllKeysPos, UniqueKeyIds, AllTrusted, findKey_mem, findKey_none, findKey_isNone, AllKeysPos_findKey, AllTrusted_findKey, removeKey_mem, AllKeysPos_removeKey, AllTrusted_removeKey, AllKeysPos_mem, AllTrusted_mem, AllKeysPos_append, AllTrusted_append, AllKeysPos_cat, AllTrusted_cat, findKey_gs, findKey_gn, removeKey_gm, removeKey_gi, allTrustedBool_ga, AllKeysPos_gp, AllTrusted_gp, allTrustedBool_app_and, UniqueKeyIds_ap_id, UniqueKeyIds_removeKey_id, ur, lr, ab]))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | (simp_all [runKeyring]; done)
       | cons op t ih =>
         simp only [runKeyring] at *
         apply ih <;> (cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | assumption | omega | (simp_all; done) | grind [ValidKeyring, Option.isSome, findKey, removeKey, allTrustedBool, AllKeysPos, UniqueKeyIds, AllTrusted, findKey_mem, findKey_none, findKey_isNone, AllKeysPos_findKey, AllTrusted_findKey, removeKey_mem, AllKeysPos_removeKey, AllTrusted_removeKey, AllKeysPos_mem, AllTrusted_mem, AllKeysPos_append, AllTrusted_append, AllKeysPos_cat, AllTrusted_cat, findKey_gs, findKey_gn, removeKey_gm, removeKey_gi, allTrustedBool_ga, AllKeysPos_gp, AllTrusted_gp, allTrustedBool_app_and, UniqueKeyIds_ap_id, UniqueKeyIds_removeKey_id, ur, lr, ab]))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | (simp_all [runKeyring]; done)
       | cons op t ih =>
         simp only [runKeyring] at *
         apply ih <;> (cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | assumption | omega | (simp_all; done) | grind [ValidKeyring, Option.isSome, findKey, removeKey, allTrustedBool, AllKeysPos, UniqueKeyIds, AllTrusted, findKey_mem, findKey_none, findKey_isNone, AllKeysPos_findKey, AllTrusted_findKey, removeKey_mem, AllKeysPos_removeKey, AllTrusted_removeKey, AllKeysPos_mem, AllTrusted_mem, AllKeysPos_append, AllTrusted_append, AllKeysPos_cat, AllTrusted_cat, findKey_gs, findKey_gn, removeKey_gm, removeKey_gi, allTrustedBool_ga, AllKeysPos_gp, AllTrusted_gp, allTrustedBool_app_and, UniqueKeyIds_ap_id, UniqueKeyIds_removeKey_id, ur, lr, ab]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKey, removeKey, allTrustedBool, AllKeysPos, UniqueKeyIds, AllTrusted, findKey_mem, findKey_none, findKey_isNone, AllKeysPos_findKey, AllTrusted_findKey, removeKey_mem, AllKeysPos_removeKey, AllTrusted_removeKey, AllKeysPos_mem, AllTrusted_mem, AllKeysPos_append, AllTrusted_append, AllKeysPos_cat, AllTrusted_cat, findKey_gs, findKey_gn, removeKey_gm, removeKey_gi, allTrustedBool_ga, AllKeysPos_gp, AllTrusted_gp, allTrustedBool_app_and, UniqueKeyIds_ap_id, UniqueKeyIds_removeKey_id, ur, lr, ab])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [findKey, removeKey, allTrustedBool, AllKeysPos, UniqueKeyIds, AllTrusted, findKey_mem, findKey_none, findKey_isNone, AllKeysPos_findKey, AllTrusted_findKey, removeKey_mem, AllKeysPos_removeKey, AllTrusted_removeKey, AllKeysPos_mem, AllTrusted_mem, AllKeysPos_append, AllTrusted_append, AllKeysPos_cat, AllTrusted_cat, findKey_gs, findKey_gn, removeKey_gm, removeKey_gi, allTrustedBool_ga, AllKeysPos_gp, AllTrusted_gp, allTrustedBool_app_and, UniqueKeyIds_ap_id, UniqueKeyIds_removeKey_id, ur, lr, ab]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKey, removeKey, allTrustedBool, AllKeysPos, UniqueKeyIds, AllTrusted, findKey_mem, findKey_none, findKey_isNone, AllKeysPos_findKey, AllTrusted_findKey, removeKey_mem, AllKeysPos_removeKey, AllTrusted_removeKey, AllKeysPos_mem, AllTrusted_mem, AllKeysPos_append, AllTrusted_append, AllKeysPos_cat, AllTrusted_cat, findKey_gs, findKey_gn, removeKey_gm, removeKey_gi, allTrustedBool_ga, AllKeysPos_gp, AllTrusted_gp, allTrustedBool_app_and, UniqueKeyIds_ap_id, UniqueKeyIds_removeKey_id, ur, lr, ab])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [findKey, removeKey, allTrustedBool, AllKeysPos, UniqueKeyIds, AllTrusted, findKey_mem, findKey_none, findKey_isNone, AllKeysPos_findKey, AllTrusted_findKey, removeKey_mem, AllKeysPos_removeKey, AllTrusted_removeKey, AllKeysPos_mem, AllTrusted_mem, AllKeysPos_append, AllTrusted_append, AllKeysPos_cat, AllTrusted_cat, findKey_gs, findKey_gn, removeKey_gm, removeKey_gi, allTrustedBool_ga, AllKeysPos_gp, AllTrusted_gp, allTrustedBool_app_and, UniqueKeyIds_ap_id, UniqueKeyIds_removeKey_id, ur, lr, ab]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKey, removeKey, allTrustedBool, AllKeysPos, UniqueKeyIds, AllTrusted, findKey_mem, findKey_none, findKey_isNone, AllKeysPos_findKey, AllTrusted_findKey, removeKey_mem, AllKeysPos_removeKey, AllTrusted_removeKey, AllKeysPos_mem, AllTrusted_mem, AllKeysPos_append, AllTrusted_append, AllKeysPos_cat, AllTrusted_cat, findKey_gs, findKey_gn, removeKey_gm, removeKey_gi, allTrustedBool_ga, AllKeysPos_gp, AllTrusted_gp, allTrustedBool_app_and, UniqueKeyIds_ap_id, UniqueKeyIds_removeKey_id, ur, lr, ab])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [findKey, removeKey, allTrustedBool, AllKeysPos, UniqueKeyIds, AllTrusted, findKey_mem, findKey_none, findKey_isNone, AllKeysPos_findKey, AllTrusted_findKey, removeKey_mem, AllKeysPos_removeKey, AllTrusted_removeKey, AllKeysPos_mem, AllTrusted_mem, AllKeysPos_append, AllTrusted_append, AllKeysPos_cat, AllTrusted_cat, findKey_gs, findKey_gn, removeKey_gm, removeKey_gi, allTrustedBool_ga, AllKeysPos_gp, AllTrusted_gp, allTrustedBool_app_and, UniqueKeyIds_ap_id, UniqueKeyIds_removeKey_id, ur, lr, ab]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKey, removeKey, allTrustedBool, AllKeysPos, UniqueKeyIds, AllTrusted, findKey_mem, findKey_none, findKey_isNone, AllKeysPos_findKey, AllTrusted_findKey, removeKey_mem, AllKeysPos_removeKey, AllTrusted_removeKey, AllKeysPos_mem, AllTrusted_mem, AllKeysPos_append, AllTrusted_append, AllKeysPos_cat, AllTrusted_cat, findKey_gs, findKey_gn, removeKey_gm, removeKey_gi, allTrustedBool_ga, AllKeysPos_gp, AllTrusted_gp, allTrustedBool_app_and, UniqueKeyIds_ap_id, UniqueKeyIds_removeKey_id, ur, lr, ab])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [findKey, removeKey, allTrustedBool, AllKeysPos, UniqueKeyIds, AllTrusted, findKey_mem, findKey_none, findKey_isNone, AllKeysPos_findKey, AllTrusted_findKey, removeKey_mem, AllKeysPos_removeKey, AllTrusted_removeKey, AllKeysPos_mem, AllTrusted_mem, AllKeysPos_append, AllTrusted_append, AllKeysPos_cat, AllTrusted_cat, findKey_gs, findKey_gn, removeKey_gm, removeKey_gi, allTrustedBool_ga, AllKeysPos_gp, AllTrusted_gp, allTrustedBool_app_and, UniqueKeyIds_ap_id, UniqueKeyIds_removeKey_id, ur, lr, ab]))
  · (simp_all [findKey, removeKey, allTrustedBool, AllKeysPos, UniqueKeyIds, AllTrusted, initKeyring, stepKeyring, runKeyring, ValidKeyring, keyringWitnessTrace, findKey_mem, findKey_none, findKey_isNone, AllKeysPos_findKey, AllTrusted_findKey, removeKey_mem, AllKeysPos_removeKey, AllTrusted_removeKey, AllKeysPos_mem, AllTrusted_mem, AllKeysPos_append, AllTrusted_append, AllKeysPos_cat, AllTrusted_cat, findKey_gs, findKey_gn, removeKey_gm, removeKey_gi, allTrustedBool_ga, AllKeysPos_gp, AllTrusted_gp, allTrustedBool_app_and, UniqueKeyIds_ap_id, UniqueKeyIds_removeKey_id, ur, lr, ab]; done)
  · (simp_all [findKey, removeKey, allTrustedBool, AllKeysPos, UniqueKeyIds, AllTrusted, initKeyring, stepKeyring, runKeyring, ValidKeyring, keyringWitnessTrace, findKey_mem, findKey_none, findKey_isNone, AllKeysPos_findKey, AllTrusted_findKey, removeKey_mem, AllKeysPos_removeKey, AllTrusted_removeKey, AllKeysPos_mem, AllTrusted_mem, AllKeysPos_append, AllTrusted_append, AllKeysPos_cat, AllTrusted_cat, findKey_gs, findKey_gn, removeKey_gm, removeKey_gi, allTrustedBool_ga, AllKeysPos_gp, AllTrusted_gp, allTrustedBool_app_and, UniqueKeyIds_ap_id, UniqueKeyIds_removeKey_id, ur, lr, ab]; done)
  · (simp_all [findKey, removeKey, allTrustedBool, AllKeysPos, UniqueKeyIds, AllTrusted, initKeyring, stepKeyring, runKeyring, ValidKeyring, keyringWitnessTrace, findKey_mem, findKey_none, findKey_isNone, AllKeysPos_findKey, AllTrusted_findKey, removeKey_mem, AllKeysPos_removeKey, AllTrusted_removeKey, AllKeysPos_mem, AllTrusted_mem, AllKeysPos_append, AllTrusted_append, AllKeysPos_cat, AllTrusted_cat, findKey_gs, findKey_gn, removeKey_gm, removeKey_gi, allTrustedBool_ga, AllKeysPos_gp, AllTrusted_gp, allTrustedBool_app_and, UniqueKeyIds_ap_id, UniqueKeyIds_removeKey_id, ur, lr, ab]; done)
  · (simp_all [findKey, removeKey, allTrustedBool, AllKeysPos, UniqueKeyIds, AllTrusted, initKeyring, stepKeyring, runKeyring, ValidKeyring, keyringWitnessTrace, findKey_mem, findKey_none, findKey_isNone, AllKeysPos_findKey, AllTrusted_findKey, removeKey_mem, AllKeysPos_removeKey, AllTrusted_removeKey, AllKeysPos_mem, AllTrusted_mem, AllKeysPos_append, AllTrusted_append, AllKeysPos_cat, AllTrusted_cat, findKey_gs, findKey_gn, removeKey_gm, removeKey_gi, allTrustedBool_ga, AllKeysPos_gp, AllTrusted_gp, allTrustedBool_app_and, UniqueKeyIds_ap_id, UniqueKeyIds_removeKey_id, ur, lr, ab]; done)
  · grind [ValidKeyring, stepKeyring, findKey, removeKey, allTrustedBool, AllKeysPos, UniqueKeyIds, AllTrusted, findKey_mem, findKey_none, findKey_isNone, AllKeysPos_findKey, AllTrusted_findKey, removeKey_mem, AllKeysPos_removeKey, AllTrusted_removeKey, AllKeysPos_mem, AllTrusted_mem, AllKeysPos_append, AllTrusted_append, AllKeysPos_cat, AllTrusted_cat, findKey_gs, findKey_gn, removeKey_gm, removeKey_gi, allTrustedBool_ga, AllKeysPos_gp, AllTrusted_gp, allTrustedBool_app_and, UniqueKeyIds_ap_id, UniqueKeyIds_removeKey_id, ur, lr, ab]
  · grind [ValidKeyring, stepKeyring, findKey, removeKey, allTrustedBool, AllKeysPos, UniqueKeyIds, AllTrusted, findKey_mem, findKey_none, findKey_isNone, AllKeysPos_findKey, AllTrusted_findKey, removeKey_mem, AllKeysPos_removeKey, AllTrusted_removeKey, AllKeysPos_mem, AllTrusted_mem, AllKeysPos_append, AllTrusted_append, AllKeysPos_cat, AllTrusted_cat, findKey_gs, findKey_gn, removeKey_gm, removeKey_gi, allTrustedBool_ga, AllKeysPos_gp, AllTrusted_gp, allTrustedBool_app_and, UniqueKeyIds_ap_id, UniqueKeyIds_removeKey_id, ur, lr, ab]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
