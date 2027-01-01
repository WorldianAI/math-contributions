/-
  AutoPrize (autoprize.org), problem linux-security-digsig-restrict-revoke-fsm
  Accepted 2026-12-31, proof id 59786, first solver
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
theorem countBuiltin_findKey_le (k : Nat) (l : List KeyEntry) (e : KeyEntry) (h : findKey k l = some e) : ((if e.isBuiltin then 1 else 0)) ≤ countBuiltin l := by
  induction l <;> first | grind [findKey, countBuiltin] | grind (splits := 20) [findKey, countBuiltin, Option.isSome]
theorem countRevoked_findKey_le (k : Nat) (l : List KeyEntry) (e : KeyEntry) (h : findKey k l = some e) : ((if e.revoked then 1 else 0)) ≤ countRevoked l := by
  induction l <;> first | grind [findKey, countRevoked] | grind (splits := 20) [findKey, countRevoked, Option.isSome]
theorem AllKeysValid_findKey (k : Nat) (l : List KeyEntry) (e : KeyEntry) (hl : AllKeysValid l) (h : findKey k l = some e) : KeyValid e := by
  induction l <;> first | grind [findKey, AllKeysValid] | grind (splits := 20) [findKey, AllKeysValid, Option.isSome]
theorem AllKeysValid_mem (l : List KeyEntry) (e : KeyEntry) (h : AllKeysValid l) (hm : e ∈ l) : KeyValid e := by
  induction l <;> first | grind [AllKeysValid] | grind (splits := 20) [AllKeysValid, Option.isSome]
theorem countBuiltin_append (l m : List KeyEntry) : countBuiltin (l ++ m) = countBuiltin l + countBuiltin m := by
  induction l <;> first | grind [countBuiltin] | grind (splits := 20) [countBuiltin, Option.isSome]
theorem countRevoked_append (l m : List KeyEntry) : countRevoked (l ++ m) = countRevoked l + countRevoked m := by
  induction l <;> first | grind [countRevoked] | grind (splits := 20) [countRevoked, Option.isSome]
theorem AllKeysValid_append (l m : List KeyEntry) : AllKeysValid (l ++ m) ↔ AllKeysValid l ∧ AllKeysValid m := by
  induction l <;> first | grind [AllKeysValid] | grind (splits := 20) [AllKeysValid, Option.isSome]
theorem markRevoked_len_le (kid : Nat) (l : List KeyEntry) : (markRevoked kid l).length ≤ l.length := by
  induction l <;> first | grind [markRevoked] | grind (splits := 20) [markRevoked, Option.isSome]
theorem markRevoked_len_eq (kid : Nat) (l : List KeyEntry) : (markRevoked kid l).length = l.length := by
  induction l <;> first | grind [markRevoked] | grind (splits := 20) [markRevoked, Option.isSome]
theorem countBuiltin_markRevoked_eq (kid : Nat) (l : List KeyEntry) : countBuiltin (markRevoked kid l) = countBuiltin l := by
  induction l <;> first | grind [markRevoked, countBuiltin] | grind (splits := 20) [markRevoked, countBuiltin, Option.isSome]
theorem countBuiltin_markRevoked_le (kid : Nat) (l : List KeyEntry) : countBuiltin (markRevoked kid l) ≤ countBuiltin l := by
  induction l <;> first | grind [markRevoked, countBuiltin] | grind (splits := 20) [markRevoked, countBuiltin, Option.isSome]
theorem AllKeysValid_cat (l m : List KeyEntry) : AllKeysValid (l ++ m) ↔ AllKeysValid l ∧ AllKeysValid m := by
  induction l <;> first | grind [AllKeysValid] | grind (splits := 20) [AllKeysValid, Option.isSome]
theorem findKey_gs (kid : Nat) (l : List KeyEntry) (x : KeyEntry) (h : findKey kid l = some x) : x ∈ l ∧ (x.keyId == kid) := by
  induction l <;> first | grind [findKey] | grind (splits := 20) [findKey, Option.isSome]
theorem findKey_gn (kid : Nat) (l : List KeyEntry) (h : findKey kid l = none) : ∀ x ∈ l, ¬(x.keyId == kid) := by
  induction l <;> first | grind [findKey] | grind (splits := 20) [findKey, Option.isSome]
theorem AllKeysValid_gp  (l : List KeyEntry) (x : KeyEntry) (h : AllKeysValid l) (hm : x ∈ l) : (KeyValid x) := by
  induction l <;> first | grind [AllKeysValid] | grind (splits := 20) [AllKeysValid, Option.isSome]
theorem countBuiltin_app_add  (l m : List KeyEntry) : countBuiltin  (l ++ m) = countBuiltin  l + countBuiltin  m := by
  induction l <;> first | grind [countBuiltin] | grind (splits := 20) [countBuiltin, Option.isSome]
theorem countRevoked_app_add  (l m : List KeyEntry) : countRevoked  (l ++ m) = countRevoked  l + countRevoked  m := by
  induction l <;> first | grind [countRevoked] | grind (splits := 20) [countRevoked, Option.isSome]
theorem findKey_m_hh (k : Nat) (l : List KeyEntry) : findKey k l = none ↔ ∀ e ∈ l, e.keyId ≠ k := by
  induction l with
  | nil => simp [findKey]
  | cons a0 t ih => simp only [findKey]; first | grind | (split <;> grind)
theorem UniqueKeyIds_n_hh (l : List KeyEntry) : (UniqueKeyIds l) ↔ (l.map (·.keyId)).Nodup := by
  induction l with
  | nil => simp [UniqueKeyIds]
  | cons a0 t ih => simp only [UniqueKeyIds, List.map_cons, List.nodup_cons, List.mem_map, ih, findKey_m_hh]; first | done | grind
theorem UniqueKeyIds_ap_id (a : KeyEntry) (l : List KeyEntry) (h : UniqueKeyIds l) (h2 : ∀ x ∈ l, x.keyId ≠ a.keyId) : UniqueKeyIds (l ++ [a]) := by
  rw [UniqueKeyIds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem markRevoked_keyId_s_hh (kid : Nat) (l : List KeyEntry) : ((markRevoked kid l).map (·.keyId)).Sublist (l.map (·.keyId)) := by
  induction l with
  | nil => simp [markRevoked]
  | cons a0 t ih =>
    simp only [markRevoked, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem UniqueKeyIds_markRevoked_id (kid : Nat) (l : List KeyEntry) (h : UniqueKeyIds l) : UniqueKeyIds (markRevoked kid l) := by
  rw [UniqueKeyIds_n_hh] at h ⊢; exact h.sublist (markRevoked_keyId_s_hh kid l)
theorem countBuiltin_findKey_fle  (k0 : Nat) (l0 : List KeyEntry) (e0 : KeyEntry) (h : findKey k0 l0 = some e0) : (if e0.isBuiltin then 1 else 0) ≤ countBuiltin l0 := by
  induction l0 with
  | nil => simp [findKey] at h
  | cons a0 t0 ih =>
    simp only [findKey] at h; split at h
    · cases h; simp only [countBuiltin]; omega
    · have := ih h; simp only [countBuiltin]; omega
theorem countRevoked_findKey_fle  (k0 : Nat) (l0 : List KeyEntry) (e0 : KeyEntry) (h : findKey k0 l0 = some e0) : (if e0.revoked then 1 else 0) ≤ countRevoked l0 := by
  induction l0 with
  | nil => simp [findKey] at h
  | cons a0 t0 ih =>
    simp only [findKey] at h; split at h
    · cases h; simp only [countRevoked]; omega
    · have := ih h; simp only [countRevoked]; omega
--w95
theorem fr (j k : Nat) (l : List KeyEntry) (h : findKey j l = none) : findKey j (markRevoked k l) = none := by
  induction l with
  | nil => exact h
  | cons a t ih => simp only [findKey] at h; split at h
                   · cases h
                   · rename_i c; simp only [markRevoked]; split
                     · simp only [findKey, c, Bool.false_eq_true, if_false]; exact h
                     · simp only [findKey, c, Bool.false_eq_true, if_false]; exact ih h
theorem ur (k : Nat) (l : List KeyEntry) (h : UniqueKeyIds l) : UniqueKeyIds (markRevoked k l) := by
  induction l with
  | nil => exact h
  | cons a t ih => simp only [markRevoked]; split
                   · exact ⟨h.1, h.2⟩
                   · exact ⟨fr _ _ _ h.1, ih h.2⟩
theorem vr (k : Nat) (l : List KeyEntry) (e : KeyEntry) (hk : findKey k l = some e) (hb : e.isBuiltin = false) (h : AllKeysValid l) : AllKeysValid (markRevoked k l) := by
  induction l with
  | nil => exact h
  | cons a t ih => simp only [findKey] at hk; simp only [markRevoked]; split at hk
                   · rename_i c; cases hk; simp only [c, if_true]; exact ⟨⟨h.1.1, by simp [hb]⟩, h.2⟩
                   · rename_i c; simp only [c, Bool.false_eq_true, if_false]; exact ⟨h.1, ih hk h.2⟩
theorem cr (k : Nat) (l : List KeyEntry) (e : KeyEntry) (hk : findKey k l = some e) (hb : e.revoked = false) : countRevoked (markRevoked k l) = countRevoked l + 1 := by
  induction l with
  | nil => simp [findKey] at hk
  | cons a t ih => simp only [findKey] at hk; simp only [markRevoked]; split at hk
                   · rename_i c; cases hk; simp [c, countRevoked, hb]; omega
                   · rename_i c; have := ih hk; simp only [c, Bool.false_eq_true, if_false, countRevoked]; omega
theorem cb (k : Nat) (l : List KeyEntry) : countBuiltin (markRevoked k l) = countBuiltin l ∧ (markRevoked k l).length = l.length := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a t ih => simp only [markRevoked]; split <;> simp [countBuiltin, ih]
theorem rb (l : List KeyEntry) (h : AllKeysValid l) : countRevoked l + countBuiltin l ≤ l.length := by
  induction l with
  | nil => simp [countRevoked, countBuiltin]
  | cons a t ih => have := ih h.2; have q := h.1.2; simp only [countRevoked, countBuiltin, List.length_cons]; cases hb : a.isBuiltin <;> cases hr : a.revoked <;> simp_all <;> omega
theorem rc (k : Nat) (l : List KeyEntry) (e : KeyEntry) (hk : findKey k l = some e) (hb : e.isBuiltin = false) (h : AllKeysValid l) : countRevoked (markRevoked k l) + countBuiltin (markRevoked k l) ≤ (markRevoked k l).length := rb _ (vr _ _ _ hk hb h)
--nohint fr

theorem step_ok (s : DigsigState) (op : DigsigOp) (h : ValidDigsig s) : ValidDigsig (stepDigsig s op) := by
  simp only [ValidDigsig] at h
  cases op <;> (try simp only [stepDigsig]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidDigsig]); (repeat' apply And.intro) <;> first | omega | grind [ValidDigsig, findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc] | ((try have q0 := countBuiltin_findKey_fle (h := by assumption) ..); (try have q1 := countRevoked_findKey_fle (h := by assumption) ..); first | omega | grind [ValidDigsig, findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc]) | grind (splits := 20) [ValidDigsig, Option.isSome, findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidDigsig, findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc]) | ((skip) <;> grind [ValidDigsig, Option.isSome, findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc]) | (simp_all [Option.isSome]; grind [findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc]) | grind (splits := 25) (ematch := 10) [ValidDigsig, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc]))
theorem run_ok (ops : List DigsigOp) : ∀ s, ValidDigsig s → ValidDigsig (runDigsig s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (mk : Nat) : ValidDigsig (initDigsig mk) := by
  first | (simp [ValidDigsig, initDigsig, findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc]; done) | grind [ValidDigsig, initDigsig, findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc] | (simp [ValidDigsig, initDigsig, findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc]; omega)
theorem reach_ok (mk : Nat) (ops : List DigsigOp) : ValidDigsig (runDigsig (initDigsig mk) ops) := run_ok ops _ (init_ok mk)
grind_pattern reach_ok => runDigsig (initDigsig mk) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDigsig, initDigsig, findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc]; done) | grind [ValidDigsig, initDigsig, findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc] | (simp [ValidDigsig, initDigsig, findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDigsig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDigsig]) <;> (repeat' split) <;> first | rfl | grind [findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc]))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | (simp_all [runDigsig]; done)
       | cons op t ih =>
         simp only [runDigsig] at *
         apply ih <;> (cases op <;> (try simp only [stepDigsig]) <;> (repeat' split) <;> first | assumption | omega | (simp_all; done) | grind [ValidDigsig, Option.isSome, findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDigsig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDigsig]) <;> (repeat' split) <;> first | rfl | grind [findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDigsig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDigsig]) <;> (repeat' split) <;> first | rfl | grind [findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDigsig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDigsig]) <;> (repeat' split) <;> first | rfl | grind [findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDigsig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDigsig]) <;> (repeat' split) <;> first | rfl | grind [findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDigsig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDigsig]) <;> (repeat' split) <;> first | rfl | grind [findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc]))
  · (simp_all [findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, initDigsig, stepDigsig, runDigsig, ValidDigsig, digsigWitnessTrace, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc]; done)
  · (simp_all [findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, initDigsig, stepDigsig, runDigsig, ValidDigsig, digsigWitnessTrace, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc]; done)
  · (simp_all [findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, initDigsig, stepDigsig, runDigsig, ValidDigsig, digsigWitnessTrace, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc]; done)
  · (simp_all [findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, initDigsig, stepDigsig, runDigsig, ValidDigsig, digsigWitnessTrace, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc]; done)
  · (simp_all [findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, initDigsig, stepDigsig, runDigsig, ValidDigsig, digsigWitnessTrace, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc]; done)
  · (simp_all [findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, initDigsig, stepDigsig, runDigsig, ValidDigsig, digsigWitnessTrace, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc]; done)
  · (simp_all [findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, initDigsig, stepDigsig, runDigsig, ValidDigsig, digsigWitnessTrace, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc]; done)
  · (simp_all [findKey, markRevoked, countBuiltin, countRevoked, KeyValid, AllKeysValid, UniqueKeyIds, initDigsig, stepDigsig, runDigsig, ValidDigsig, digsigWitnessTrace, findKey_mem, findKey_none, findKey_isNone, countBuiltin_findKey_le, countRevoked_findKey_le, AllKeysValid_findKey, AllKeysValid_mem, countBuiltin_append, countRevoked_append, AllKeysValid_append, markRevoked_len_le, markRevoked_len_eq, countBuiltin_markRevoked_eq, countBuiltin_markRevoked_le, AllKeysValid_cat, findKey_gs, findKey_gn, AllKeysValid_gp, countBuiltin_app_add, countRevoked_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_markRevoked_id, countBuiltin_findKey_fle, countRevoked_findKey_fle, ur, vr, cr, cb, rb, rc]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
