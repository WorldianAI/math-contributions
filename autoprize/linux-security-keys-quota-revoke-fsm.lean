/-
  AutoPrize (autoprize.org), problem linux-security-keys-quota-revoke-fsm
  Accepted 2026-12-31, proof id 59701, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findKey_mem (k : Nat) (l : List KeyObj) (e : KeyObj) (h : findKey k l = some e) : e ∈ l ∧ e.keyId = k := by
  induction l <;> first | grind [findKey] | grind (splits := 20) [findKey, Option.isSome]
theorem findKey_none (k : Nat) (l : List KeyObj) (h : findKey k l = none) : ∀ e ∈ l, e.keyId ≠ k := by
  induction l <;> first | grind [findKey] | grind (splits := 20) [findKey, Option.isSome]
theorem findKey_isNone (k : Nat) (l : List KeyObj) (h : (findKey k l).isSome = false) : findKey k l = none := by
  induction l <;> first | grind [findKey, Option.isSome] | grind (splits := 20) [findKey, Option.isSome, Option.isSome]
theorem findKey_uniq (l : List KeyObj) (e : KeyObj) (hn : NoDupKeyId l) (h : e ∈ l) : findKey e.keyId l = some e := by
  induction l <;> first | grind [findKey, NoDupKeyId] | grind (splits := 20) [findKey, NoDupKeyId, Option.isSome]
theorem updateKey_mem (k : Nat) (fn : KeyObj → KeyObj) (l : List KeyObj) (x : KeyObj) (h : x ∈ updateKey k fn l) : x ∈ l ∨ ∃ e, findKey k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findKey, updateKey] | grind (splits := 20) [findKey, updateKey, Option.isSome]
theorem updateKey_same (k : Nat) (fn : KeyObj → KeyObj) (l : List KeyObj) (hf : ∀ e, (fn e).keyId = e.keyId) : findKey k (updateKey k fn l) = (findKey k l).map fn := by
  induction l <;> first | grind [findKey, updateKey] | grind (splits := 20) [findKey, updateKey, Option.isSome]
theorem updateKey_other (k j : Nat) (fn : KeyObj → KeyObj) (l : List KeyObj) (hf : ∀ e, (fn e).keyId = e.keyId) (h : j ≠ k) : findKey j (updateKey k fn l) = findKey j l := by
  induction l <;> first | grind [findKey, updateKey] | grind (splits := 20) [findKey, updateKey, Option.isSome]
theorem updateKey_memk (k : Nat) (fn : KeyObj → KeyObj) (l : List KeyObj) (x : KeyObj) (hf : ∀ e, (fn e).keyId = e.keyId) (hn : NoDupKeyId l) (h : x ∈ updateKey k fn l) : (x ∈ l ∧ x.keyId ≠ k) ∨ ∃ e, findKey k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findKey, updateKey, NoDupKeyId, updateKey_mem, findKey_mem] | grind (splits := 20) [findKey, updateKey, NoDupKeyId, updateKey_mem, findKey_mem, Option.isSome]
theorem sumKeyBytes_updateKey (k : Nat) (fn : KeyObj → KeyObj) (l : List KeyObj) (e : KeyObj) (h : findKey k l = some e) : sumKeyBytes (updateKey k fn l) + (e.payloadBytes) = sumKeyBytes l + ((fn e).payloadBytes) := by
  induction l <;> first | grind [findKey, updateKey, sumKeyBytes] | grind (splits := 20) [findKey, updateKey, sumKeyBytes, Option.isSome]
theorem sumKeyBytes_findKey_le (k : Nat) (l : List KeyObj) (e : KeyObj) (h : findKey k l = some e) : (e.payloadBytes) ≤ sumKeyBytes l := by
  induction l <;> first | grind [findKey, sumKeyBytes] | grind (splits := 20) [findKey, sumKeyBytes, Option.isSome]
theorem sumKeyBytes_removeKey (k : Nat) (l : List KeyObj) (e : KeyObj) (h : findKey k l = some e) : sumKeyBytes (removeKey k l) + (e.payloadBytes) = sumKeyBytes l := by
  induction l <;> first | grind [findKey, removeKey, sumKeyBytes] | grind (splits := 20) [findKey, removeKey, sumKeyBytes, Option.isSome]
theorem removeKey_len (k : Nat) (l : List KeyObj) (e : KeyObj) (h : findKey k l = some e) : (removeKey k l).length + 1 = l.length := by
  induction l <;> first | grind [findKey, removeKey] | grind (splits := 20) [findKey, removeKey, Option.isSome]
theorem updateKey_length (k : Nat) (fn : KeyObj → KeyObj) (l : List KeyObj) : (updateKey k fn l).length = l.length := by
  induction l <;> first | grind [updateKey] | grind (splits := 20) [updateKey, Option.isSome]
theorem NoDupKeyId_updateKey (k : Nat) (fn : KeyObj → KeyObj) (l : List KeyObj) (hf : ∀ e, (fn e).keyId = e.keyId) (h : NoDupKeyId l) : NoDupKeyId (updateKey k fn l) := by
  induction l <;> first | grind [updateKey, NoDupKeyId, findKey_mem, updateKey_mem] | grind (splits := 20) [updateKey, NoDupKeyId, findKey_mem, updateKey_mem, Option.isSome]
theorem removeKey_mem (k : Nat) (l : List KeyObj) (x : KeyObj) (h : x ∈ removeKey k l) : x ∈ l := by
  induction l <;> first | grind [removeKey] | grind (splits := 20) [removeKey, Option.isSome]
theorem NoDupKeyId_removeKey (k : Nat) (l : List KeyObj) (h : NoDupKeyId l) : NoDupKeyId (removeKey k l) := by
  induction l <;> first | grind [removeKey, NoDupKeyId, removeKey_mem] | grind (splits := 20) [removeKey, NoDupKeyId, removeKey_mem, Option.isSome]
theorem removeKey_ne (k : Nat) (l : List KeyObj) (x : KeyObj) (hn : NoDupKeyId l) (h : x ∈ removeKey k l) : x.keyId ≠ k := by
  induction l <;> first | grind [removeKey, NoDupKeyId, removeKey_mem] | grind (splits := 20) [removeKey, NoDupKeyId, removeKey_mem, Option.isSome]
theorem sumKeyBytes_append (l m : List KeyObj) : sumKeyBytes (l ++ m) = sumKeyBytes l + sumKeyBytes m := by
  induction l <;> first | grind [sumKeyBytes] | grind (splits := 20) [sumKeyBytes, Option.isSome]
theorem NoDupKeyId_append (l : List KeyObj) (a : KeyObj) (h : NoDupKeyId l) (h2 : ∀ x ∈ l, x.keyId ≠ a.keyId) : NoDupKeyId (l ++ [a]) := by
  induction l <;> first | grind [NoDupKeyId] | grind (splits := 20) [NoDupKeyId, Option.isSome]
theorem NoDupKeyId_cat_keyId (l m : List KeyObj) : NoDupKeyId (l ++ m) ↔ NoDupKeyId l ∧ NoDupKeyId m ∧ ∀ x ∈ l, ∀ y ∈ m, x.keyId ≠ y.keyId := by
  induction l <;> first | grind [NoDupKeyId] | grind (splits := 20) [NoDupKeyId, Option.isSome]
theorem findKey_gs (kid : Nat) (l : List KeyObj) (x : KeyObj) (h : findKey kid l = some x) : x ∈ l ∧ (x.keyId == kid) := by
  induction l <;> first | grind [findKey] | grind (splits := 20) [findKey, Option.isSome]
theorem findKey_gn (kid : Nat) (l : List KeyObj) (h : findKey kid l = none) : ∀ x ∈ l, ¬(x.keyId == kid) := by
  induction l <;> first | grind [findKey] | grind (splits := 20) [findKey, Option.isSome]
theorem removeKey_gm (kid : Nat) (l : List KeyObj) (x : KeyObj) (h : x ∈ removeKey kid l) : x ∈ l := by
  induction l <;> first | grind [removeKey] | grind (splits := 20) [removeKey, Option.isSome]
theorem removeKey_gk (kid : Nat) (l : List KeyObj) (x : KeyObj) (h : x ∈ l) (hc : ¬(x.keyId == kid)) : x ∈ removeKey kid l := by
  induction l <;> first | grind [removeKey] | grind (splits := 20) [removeKey, Option.isSome]
theorem removeKey_findKey_gl (kid : Nat) (l : List KeyObj) (h : (findKey kid l).isSome = true) : (removeKey kid l).length + 1 = l.length := by
  induction l <;> first | grind [removeKey, findKey, Option.isSome] | grind (splits := 20) [removeKey, findKey, Option.isSome, Option.isSome]
theorem sumKeyBytes_app_add  (l m : List KeyObj) : sumKeyBytes  (l ++ m) = sumKeyBytes  l + sumKeyBytes  m := by
  induction l <;> first | grind [sumKeyBytes] | grind (splits := 20) [sumKeyBytes, Option.isSome]
theorem removeKey_idn (k : Nat) (l : List KeyObj) (h : ∀ e ∈ l, e.keyId ≠ k) : removeKey k l = l := by
  induction l <;> first | grind [removeKey] | grind (splits := 20) [removeKey, Option.isSome]
theorem removeKey_findKey_l (k : Nat) (l : List KeyObj) (e : KeyObj) (h : NoDupKeyId l) (h2 : findKey k l = some e) : (removeKey k l).length + 1 = l.length := by
  induction l <;> first | grind [NoDupKeyId, removeKey, findKey, removeKey_idn] | grind (splits := 20) [NoDupKeyId, removeKey, findKey, removeKey_idn, Option.isSome]
theorem NoDupKeyId_n_hh (l : List KeyObj) : (NoDupKeyId l) ↔ (l.map (·.keyId)).Nodup := by
  induction l with
  | nil => simp [NoDupKeyId]
  | cons a0 t ih => simp only [NoDupKeyId, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupKeyId_ap_id (a : KeyObj) (l : List KeyObj) (h : NoDupKeyId l) (h2 : ∀ x ∈ l, x.keyId ≠ a.keyId) : NoDupKeyId (l ++ [a]) := by
  rw [NoDupKeyId_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateKey_keyId_s_hh (kid : Nat) (f : KeyObj → KeyObj) (l : List KeyObj) (hf_f : ∀ x, (f x).keyId = x.keyId) : ((updateKey kid f l).map (·.keyId)).Sublist (l.map (·.keyId)) := by
  induction l with
  | nil => simp [updateKey]
  | cons a0 t ih =>
    simp only [updateKey, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupKeyId_updateKey_id (kid : Nat) (f : KeyObj → KeyObj) (l : List KeyObj) (hf_f : ∀ x, (f x).keyId = x.keyId) (h : NoDupKeyId l) : NoDupKeyId (updateKey kid f l) := by
  rw [NoDupKeyId_n_hh] at h ⊢; exact h.sublist (updateKey_keyId_s_hh kid f l hf_f)
theorem removeKey_keyId_s_hh (kid : Nat) (l : List KeyObj) : ((removeKey kid l).map (·.keyId)).Sublist (l.map (·.keyId)) := by
  induction l with
  | nil => simp [removeKey]
  | cons a0 t ih =>
    simp only [removeKey, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupKeyId_removeKey_id (kid : Nat) (l : List KeyObj) (h : NoDupKeyId l) : NoDupKeyId (removeKey kid l) := by
  rw [NoDupKeyId_n_hh] at h ⊢; exact h.sublist (removeKey_keyId_s_hh kid l)
theorem ff (k j : Nat) (f : KeyObj → KeyObj) (hf : ∀ x, (f x).keyId = x.keyId) (l : List KeyObj) : findKey k (updateKey j f l) = if k = j then (findKey k l).map f else findKey k l := by
  induction l with
  | nil => simp [findKey, updateKey]
  | cons a t ih =>
    simp only [findKey, updateKey]
    by_cases e : a.keyId = j <;> by_cases q : a.keyId = k <;> by_cases r : k = j <;> simp_all [findKey]
theorem fm (k : Nat) (l : List KeyObj) (x : KeyObj) (h : findKey k l = some x) : x ∈ l ∧ x.keyId = k := by
  induction l with
  | nil => simp [findKey] at h
  | cons a t ih => simp only [findKey] at h; split at h <;> grind
theorem fn (k : Nat) (l : List KeyObj) (h : ∀ x ∈ l, x.keyId ≠ k) : findKey k l = none := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [findKey]; split <;> grind
theorem fr (k j : Nat) (l : List KeyObj) (hu : NoDupKeyId l) (e : KeyObj) (h : findKey k (removeKey j l) = some e) : findKey k l = some e := by
  induction l with
  | nil => simp [removeKey, findKey] at h
  | cons a t ih =>
    simp only [removeKey] at h; simp only [findKey]; split at h
    · split
      · rename_i c1 c2; have := fn k t (fun x hx => by have := hu.1 x hx; simp at c2; omega); rw [this] at h; simp at h
      · exact h
    · simp only [findKey] at h; split at h
      · rename_i c; simp only [c, if_true]; exact h
      · rename_i c; simp only [c, Bool.false_eq_true, if_false]; exact ih hu.2 h
--nohint ff
--nohint fm
--nohint fn
--nohint fr
--nohint jj
--nohint jr

theorem step_ok (s : KeyringState) (op : KeyOp) (h : ValidKeyring s) : ValidKeyring (stepKeyring s op) := by
  simp only [ValidKeyring] at h
  cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidKeyring]); (repeat' apply And.intro) <;> first | omega | grind [ValidKeyring, isDeadStatus, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, sumKeyBytes_updateKey, sumKeyBytes_findKey_le, sumKeyBytes_removeKey, removeKey_len, updateKey_length, NoDupKeyId_updateKey, removeKey_mem, NoDupKeyId_removeKey, removeKey_ne, sumKeyBytes_append, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, removeKey_gm, removeKey_gk, removeKey_findKey_gl, sumKeyBytes_app_add, removeKey_idn, removeKey_findKey_l, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, NoDupKeyId_removeKey_id] | grind (splits := 20) [ValidKeyring, Option.isSome, isDeadStatus, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, sumKeyBytes_updateKey, sumKeyBytes_findKey_le, sumKeyBytes_removeKey, removeKey_len, updateKey_length, NoDupKeyId_updateKey, removeKey_mem, NoDupKeyId_removeKey, removeKey_ne, sumKeyBytes_append, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, removeKey_gm, removeKey_gk, removeKey_findKey_gl, sumKeyBytes_app_add, removeKey_idn, removeKey_findKey_l, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, NoDupKeyId_removeKey_id, cases KeyStatus] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidKeyring, isDeadStatus, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, sumKeyBytes_updateKey, sumKeyBytes_findKey_le, sumKeyBytes_removeKey, removeKey_len, updateKey_length, NoDupKeyId_updateKey, removeKey_mem, NoDupKeyId_removeKey, removeKey_ne, sumKeyBytes_append, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, removeKey_gm, removeKey_gk, removeKey_findKey_gl, sumKeyBytes_app_add, removeKey_idn, removeKey_findKey_l, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, NoDupKeyId_removeKey_id, cases KeyStatus]) | ((skip) <;> grind [ValidKeyring, Option.isSome, isDeadStatus, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, sumKeyBytes_updateKey, sumKeyBytes_findKey_le, sumKeyBytes_removeKey, removeKey_len, updateKey_length, NoDupKeyId_updateKey, removeKey_mem, NoDupKeyId_removeKey, removeKey_ne, sumKeyBytes_append, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, removeKey_gm, removeKey_gk, removeKey_findKey_gl, sumKeyBytes_app_add, removeKey_idn, removeKey_findKey_l, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, NoDupKeyId_removeKey_id, cases KeyStatus]) | (simp_all [Option.isSome]; grind [isDeadStatus, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, sumKeyBytes_updateKey, sumKeyBytes_findKey_le, sumKeyBytes_removeKey, removeKey_len, updateKey_length, NoDupKeyId_updateKey, removeKey_mem, NoDupKeyId_removeKey, removeKey_ne, sumKeyBytes_append, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, removeKey_gm, removeKey_gk, removeKey_findKey_gl, sumKeyBytes_app_add, removeKey_idn, removeKey_findKey_l, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, NoDupKeyId_removeKey_id]) | grind (splits := 25) (ematch := 10) [ValidKeyring, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, isDeadStatus, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, sumKeyBytes_updateKey, sumKeyBytes_findKey_le, sumKeyBytes_removeKey, removeKey_len, updateKey_length, NoDupKeyId_updateKey, removeKey_mem, NoDupKeyId_removeKey, removeKey_ne, sumKeyBytes_append, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, removeKey_gm, removeKey_gk, removeKey_findKey_gl, sumKeyBytes_app_add, removeKey_idn, removeKey_findKey_l, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, NoDupKeyId_removeKey_id, cases KeyStatus]))
theorem run_ok (ops : List KeyOp) : ∀ s, ValidKeyring s → ValidKeyring (runKeyring s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (mKeys mBytes : Nat) : ValidKeyring (initKeyring mKeys mBytes) := by
  first | (simp [ValidKeyring, initKeyring, isDeadStatus, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, sumKeyBytes_updateKey, sumKeyBytes_findKey_le, sumKeyBytes_removeKey, removeKey_len, updateKey_length, NoDupKeyId_updateKey, removeKey_mem, NoDupKeyId_removeKey, removeKey_ne, sumKeyBytes_append, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, removeKey_gm, removeKey_gk, removeKey_findKey_gl, sumKeyBytes_app_add, removeKey_idn, removeKey_findKey_l, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, NoDupKeyId_removeKey_id]; done) | grind [ValidKeyring, initKeyring, isDeadStatus, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, sumKeyBytes_updateKey, sumKeyBytes_findKey_le, sumKeyBytes_removeKey, removeKey_len, updateKey_length, NoDupKeyId_updateKey, removeKey_mem, NoDupKeyId_removeKey, removeKey_ne, sumKeyBytes_append, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, removeKey_gm, removeKey_gk, removeKey_findKey_gl, sumKeyBytes_app_add, removeKey_idn, removeKey_findKey_l, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, NoDupKeyId_removeKey_id] | (simp [ValidKeyring, initKeyring, isDeadStatus, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, sumKeyBytes_updateKey, sumKeyBytes_findKey_le, sumKeyBytes_removeKey, removeKey_len, updateKey_length, NoDupKeyId_updateKey, removeKey_mem, NoDupKeyId_removeKey, removeKey_ne, sumKeyBytes_append, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, removeKey_gm, removeKey_gk, removeKey_findKey_gl, sumKeyBytes_app_add, removeKey_idn, removeKey_findKey_l, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, NoDupKeyId_removeKey_id]; omega)
theorem reach_ok (mKeys mBytes : Nat) (ops : List KeyOp) : ValidKeyring (runKeyring (initKeyring mKeys mBytes) ops) := run_ok ops _ (init_ok mKeys mBytes)
grind_pattern reach_ok => runKeyring (initKeyring mKeys mBytes) ops

theorem jj (k : Nat) (s : KeyringState) (op : KeyOp) (hv : ValidKeyring s) (h : k < s.nextKeyId ∧ ∀ e, findKey k s.keys = some e → isDeadStatus e.status = true) : k < (stepKeyring s op).nextKeyId ∧ ∀ e, findKey k (stepKeyring s op).keys = some e → isDeadStatus e.status = true := by
  cases op with
  | allocKey b =>
    simp only [stepKeyring]; split
    · refine ⟨Nat.lt_succ_of_lt h.1, fun e he => ?_⟩
      simp only [findKey] at he; split at he
      · rename_i c; simp at c; omega
      · exact h.2 e he
    · exact h
  | _ n =>
    simp only [stepKeyring]; (repeat' split) <;> first
      | exact h
      | (refine ⟨h.1, fun e he => h.2 e (fr _ _ _ hv.2.2.1 e he)⟩; done)
      | (refine ⟨h.1, fun e he => ?_⟩
         dsimp only at he; rw [ff _ _ _ (by intro x; rfl)] at he; split at he
         · rename_i c; subst c
           cases q : findKey k s.keys with
           | none => rw [q] at he; simp at he
           | some z =>
             have d := h.2 _ q; rw [q] at he; simp at he; subst he
             simp_all [isDeadStatus]
         · exact h.2 e he)
theorem jr (k : Nat) (ops : List KeyOp) : ∀ s : KeyringState, ValidKeyring s → (k < s.nextKeyId ∧ ∀ e, findKey k s.keys = some e → isDeadStatus e.status = true) → ∀ e, findKey k (runKeyring s ops).keys = some e → isDeadStatus e.status = true := by
  induction ops with
  | nil => intro s _ h; exact h.2
  | cons o t ih => intro s hv h; exact ih _ (step_ok s o hv) (jj _ _ _ hv h)
theorem jd (k : Nat) (s : KeyringState) (h : ∀ e, findKey k s.keys = some e → isDeadStatus e.status = true) : (stepKeyring s (.useKey k)).accessAllows = s.accessAllows ∧ (stepKeyring s (.useKey k)).accessDenies = s.accessDenies + 1 := by
  simp only [stepKeyring]; split
  · rename_i e he; have := h e he; split
    · simp_all [isDeadStatus]
    · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
theorem ji (k : Nat) (s : KeyringState) (o : KeyObj) (hv : ValidKeyring s) (h : findKey k s.keys = some o) (hd : isDeadStatus o.status = true) : k < s.nextKeyId ∧ ∀ e, findKey k s.keys = some e → isDeadStatus e.status = true := by
  have m := fm _ _ _ h; refine ⟨by have := (hv.2.2.2.1 o m.1).1; omega, fun e he => ?_⟩
  rw [h] at he; cases he; exact hd

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidKeyring, initKeyring, isDeadStatus, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, sumKeyBytes_updateKey, sumKeyBytes_findKey_le, sumKeyBytes_removeKey, removeKey_len, updateKey_length, NoDupKeyId_updateKey, removeKey_mem, NoDupKeyId_removeKey, removeKey_ne, sumKeyBytes_append, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, removeKey_gm, removeKey_gk, removeKey_findKey_gl, sumKeyBytes_app_add, removeKey_idn, removeKey_findKey_l, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, NoDupKeyId_removeKey_id]; done) | grind [ValidKeyring, initKeyring, isDeadStatus, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, sumKeyBytes_updateKey, sumKeyBytes_findKey_le, sumKeyBytes_removeKey, removeKey_len, updateKey_length, NoDupKeyId_updateKey, removeKey_mem, NoDupKeyId_removeKey, removeKey_ne, sumKeyBytes_append, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, removeKey_gm, removeKey_gk, removeKey_findKey_gl, sumKeyBytes_app_add, removeKey_idn, removeKey_findKey_l, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, NoDupKeyId_removeKey_id] | (simp [ValidKeyring, initKeyring, isDeadStatus, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, sumKeyBytes_updateKey, sumKeyBytes_findKey_le, sumKeyBytes_removeKey, removeKey_len, updateKey_length, NoDupKeyId_updateKey, removeKey_mem, NoDupKeyId_removeKey, removeKey_ne, sumKeyBytes_append, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, removeKey_gm, removeKey_gk, removeKey_findKey_gl, sumKeyBytes_app_add, removeKey_idn, removeKey_findKey_l, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, NoDupKeyId_removeKey_id]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isDeadStatus, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, sumKeyBytes_updateKey, sumKeyBytes_findKey_le, sumKeyBytes_removeKey, removeKey_len, updateKey_length, NoDupKeyId_updateKey, removeKey_mem, NoDupKeyId_removeKey, removeKey_ne, sumKeyBytes_append, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, removeKey_gm, removeKey_gk, removeKey_findKey_gl, sumKeyBytes_app_add, removeKey_idn, removeKey_findKey_l, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, NoDupKeyId_removeKey_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [isDeadStatus, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, sumKeyBytes_updateKey, sumKeyBytes_findKey_le, sumKeyBytes_removeKey, removeKey_len, updateKey_length, NoDupKeyId_updateKey, removeKey_mem, NoDupKeyId_removeKey, removeKey_ne, sumKeyBytes_append, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, removeKey_gm, removeKey_gk, removeKey_findKey_gl, sumKeyBytes_app_add, removeKey_idn, removeKey_findKey_l, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, NoDupKeyId_removeKey_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isDeadStatus, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, sumKeyBytes_updateKey, sumKeyBytes_findKey_le, sumKeyBytes_removeKey, removeKey_len, updateKey_length, NoDupKeyId_updateKey, removeKey_mem, NoDupKeyId_removeKey, removeKey_ne, sumKeyBytes_append, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, removeKey_gm, removeKey_gk, removeKey_findKey_gl, sumKeyBytes_app_add, removeKey_idn, removeKey_findKey_l, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, NoDupKeyId_removeKey_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [isDeadStatus, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, sumKeyBytes_updateKey, sumKeyBytes_findKey_le, sumKeyBytes_removeKey, removeKey_len, updateKey_length, NoDupKeyId_updateKey, removeKey_mem, NoDupKeyId_removeKey, removeKey_ne, sumKeyBytes_append, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, removeKey_gm, removeKey_gk, removeKey_findKey_gl, sumKeyBytes_app_add, removeKey_idn, removeKey_findKey_l, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, NoDupKeyId_removeKey_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isDeadStatus, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, sumKeyBytes_updateKey, sumKeyBytes_findKey_le, sumKeyBytes_removeKey, removeKey_len, updateKey_length, NoDupKeyId_updateKey, removeKey_mem, NoDupKeyId_removeKey, removeKey_ne, sumKeyBytes_append, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, removeKey_gm, removeKey_gk, removeKey_findKey_gl, sumKeyBytes_app_add, removeKey_idn, removeKey_findKey_l, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, NoDupKeyId_removeKey_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [isDeadStatus, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, sumKeyBytes_updateKey, sumKeyBytes_findKey_le, sumKeyBytes_removeKey, removeKey_len, updateKey_length, NoDupKeyId_updateKey, removeKey_mem, NoDupKeyId_removeKey, removeKey_ne, sumKeyBytes_append, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, removeKey_gm, removeKey_gk, removeKey_findKey_gl, sumKeyBytes_app_add, removeKey_idn, removeKey_findKey_l, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, NoDupKeyId_removeKey_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isDeadStatus, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, sumKeyBytes_updateKey, sumKeyBytes_findKey_le, sumKeyBytes_removeKey, removeKey_len, updateKey_length, NoDupKeyId_updateKey, removeKey_mem, NoDupKeyId_removeKey, removeKey_ne, sumKeyBytes_append, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, removeKey_gm, removeKey_gk, removeKey_findKey_gl, sumKeyBytes_app_add, removeKey_idn, removeKey_findKey_l, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, NoDupKeyId_removeKey_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [isDeadStatus, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, sumKeyBytes_updateKey, sumKeyBytes_findKey_le, sumKeyBytes_removeKey, removeKey_len, updateKey_length, NoDupKeyId_updateKey, removeKey_mem, NoDupKeyId_removeKey, removeKey_ne, sumKeyBytes_append, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, removeKey_gm, removeKey_gk, removeKey_findKey_gl, sumKeyBytes_app_add, removeKey_idn, removeKey_findKey_l, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, NoDupKeyId_removeKey_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isDeadStatus, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, sumKeyBytes_updateKey, sumKeyBytes_findKey_le, sumKeyBytes_removeKey, removeKey_len, updateKey_length, NoDupKeyId_updateKey, removeKey_mem, NoDupKeyId_removeKey, removeKey_ne, sumKeyBytes_append, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, removeKey_gm, removeKey_gk, removeKey_findKey_gl, sumKeyBytes_app_add, removeKey_idn, removeKey_findKey_l, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, NoDupKeyId_removeKey_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [isDeadStatus, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, sumKeyBytes_updateKey, sumKeyBytes_findKey_le, sumKeyBytes_removeKey, removeKey_len, updateKey_length, NoDupKeyId_updateKey, removeKey_mem, NoDupKeyId_removeKey, removeKey_ne, sumKeyBytes_append, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, removeKey_gm, removeKey_gk, removeKey_findKey_gl, sumKeyBytes_app_add, removeKey_idn, removeKey_findKey_l, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, NoDupKeyId_removeKey_id]))
  · grind [ValidKeyring, stepKeyring, isDeadStatus, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, sumKeyBytes_updateKey, sumKeyBytes_findKey_le, sumKeyBytes_removeKey, removeKey_len, updateKey_length, NoDupKeyId_updateKey, removeKey_mem, NoDupKeyId_removeKey, removeKey_ne, sumKeyBytes_append, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, removeKey_gm, removeKey_gk, removeKey_findKey_gl, sumKeyBytes_app_add, removeKey_idn, removeKey_findKey_l, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, NoDupKeyId_removeKey_id]
  · grind [ValidKeyring, stepKeyring, isDeadStatus, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, sumKeyBytes_updateKey, sumKeyBytes_findKey_le, sumKeyBytes_removeKey, removeKey_len, updateKey_length, NoDupKeyId_updateKey, removeKey_mem, NoDupKeyId_removeKey, removeKey_ne, sumKeyBytes_append, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, removeKey_gm, removeKey_gk, removeKey_findKey_gl, sumKeyBytes_app_add, removeKey_idn, removeKey_findKey_l, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, NoDupKeyId_removeKey_id]
  · grind [ValidKeyring, stepKeyring, isDeadStatus, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, sumKeyBytes_updateKey, sumKeyBytes_findKey_le, sumKeyBytes_removeKey, removeKey_len, updateKey_length, NoDupKeyId_updateKey, removeKey_mem, NoDupKeyId_removeKey, removeKey_ne, sumKeyBytes_append, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, removeKey_gm, removeKey_gk, removeKey_findKey_gl, sumKeyBytes_app_add, removeKey_idn, removeKey_findKey_l, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, NoDupKeyId_removeKey_id]
  · rename_i s ops k o hv h hd o2 h2
    exact jr k ops s hv (ji _ _ _ hv h hd) o2 h2
  · rename_i s ops k o hv h hd
    exact (jd k _ (jr k ops s hv (ji _ _ _ hv h hd))).1
  · rename_i s ops k o hv h hd
    exact (jd k _ (jr k ops s hv (ji _ _ _ hv h hd))).2
  · grind [ValidKeyring, stepKeyring, isDeadStatus, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, sumKeyBytes_updateKey, sumKeyBytes_findKey_le, sumKeyBytes_removeKey, removeKey_len, updateKey_length, NoDupKeyId_updateKey, removeKey_mem, NoDupKeyId_removeKey, removeKey_ne, sumKeyBytes_append, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, removeKey_gm, removeKey_gk, removeKey_findKey_gl, sumKeyBytes_app_add, removeKey_idn, removeKey_findKey_l, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, NoDupKeyId_removeKey_id]
  · grind [ValidKeyring, stepKeyring, isDeadStatus, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, sumKeyBytes_updateKey, sumKeyBytes_findKey_le, sumKeyBytes_removeKey, removeKey_len, updateKey_length, NoDupKeyId_updateKey, removeKey_mem, NoDupKeyId_removeKey, removeKey_ne, sumKeyBytes_append, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, removeKey_gm, removeKey_gk, removeKey_findKey_gl, sumKeyBytes_app_add, removeKey_idn, removeKey_findKey_l, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, NoDupKeyId_removeKey_id]
  · grind [ValidKeyring, stepKeyring, isDeadStatus, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, sumKeyBytes_updateKey, sumKeyBytes_findKey_le, sumKeyBytes_removeKey, removeKey_len, updateKey_length, NoDupKeyId_updateKey, removeKey_mem, NoDupKeyId_removeKey, removeKey_ne, sumKeyBytes_append, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, removeKey_gm, removeKey_gk, removeKey_findKey_gl, sumKeyBytes_app_add, removeKey_idn, removeKey_findKey_l, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, NoDupKeyId_removeKey_id]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
