/-
  AutoPrize (autoprize.org), problem linux-security-keyring-quota-revoke-fsm
  Accepted 2026-12-31, proof id 59704, first solver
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
theorem sumKeyBytes_findKey_le (k : Nat) (l : List KeyEntry) (e : KeyEntry) (h : findKey k l = some e) : (e.bytes) ≤ sumKeyBytes l := by
  induction l <;> first | grind [findKey, sumKeyBytes] | grind (splits := 20) [findKey, sumKeyBytes, Option.isSome]
theorem hasNat_iff (k : Nat) (l : List Nat) : hasNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_f (k : Nat) (l : List Nat) (h : hasNat k l = false) : k ∉ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_app (k : Nat) (l m : List Nat) : hasNat k (l ++ m) = (hasNat k l || hasNat k m) := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem sumKeyBytes_append (l m : List KeyEntry) : sumKeyBytes (l ++ m) = sumKeyBytes l + sumKeyBytes m := by
  induction l <;> first | grind [sumKeyBytes] | grind (splits := 20) [sumKeyBytes, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat, hasNat_iff] | grind (splits := 20) [NoDupNat, hasNat_iff, Option.isSome]
theorem removeNat_len_le (x : Nat) (l : List Nat) : (removeNat x l).length ≤ l.length := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem updateKeyStatus_len_le (id : Nat) (st : KeyStatus) (l : List KeyEntry) : (updateKeyStatus id st l).length ≤ l.length := by
  induction l <;> first | grind [updateKeyStatus] | grind (splits := 20) [updateKeyStatus, Option.isSome]
theorem updateKeyStatus_len_eq (id : Nat) (st : KeyStatus) (l : List KeyEntry) : (updateKeyStatus id st l).length = l.length := by
  induction l <;> first | grind [updateKeyStatus] | grind (splits := 20) [updateKeyStatus, Option.isSome]
theorem sumKeyBytes_updateKeyStatus_eq (id : Nat) (st : KeyStatus) (l : List KeyEntry) : sumKeyBytes (updateKeyStatus id st l) = sumKeyBytes l := by
  induction l <;> first | grind [updateKeyStatus, sumKeyBytes] | grind (splits := 20) [updateKeyStatus, sumKeyBytes, Option.isSome]
theorem sumKeyBytes_updateKeyStatus_le (id : Nat) (st : KeyStatus) (l : List KeyEntry) : sumKeyBytes (updateKeyStatus id st l) ≤ sumKeyBytes l := by
  induction l <;> first | grind [updateKeyStatus, sumKeyBytes] | grind (splits := 20) [updateKeyStatus, sumKeyBytes, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat, hasNat_iff] | grind (splits := 20) [NoDupNat, hasNat_iff, Option.isSome]
theorem findKey_gs (id : Nat) (l : List KeyEntry) (x : KeyEntry) (h : findKey id l = some x) : x ∈ l ∧ (x.keyId == id) := by
  induction l <;> first | grind [findKey] | grind (splits := 20) [findKey, Option.isSome]
theorem findKey_gn (id : Nat) (l : List KeyEntry) (h : findKey id l = none) : ∀ x ∈ l, ¬(x.keyId == id) := by
  induction l <;> first | grind [findKey] | grind (splits := 20) [findKey, Option.isSome]
theorem hasNat_app_or (x : Nat) (l m : List Nat) : hasNat x (l ++ m) = (hasNat x l || hasNat x m) := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem sumKeyBytes_app_add  (l m : List KeyEntry) : sumKeyBytes  (l ++ m) = sumKeyBytes  l + sumKeyBytes  m := by
  induction l <;> first | grind [sumKeyBytes] | grind (splits := 20) [sumKeyBytes, Option.isSome]
theorem UniqueKeyIds_n_hh (l : List KeyEntry) : (UniqueKeyIds l) ↔ (l.map (·.keyId)).Nodup := by
  induction l with
  | nil => simp [UniqueKeyIds]
  | cons a0 t ih => simp only [UniqueKeyIds, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem UniqueKeyIds_ap_id (a : KeyEntry) (l : List KeyEntry) (h : UniqueKeyIds l) (h2 : ∀ x ∈ l, x.keyId ≠ a.keyId) : UniqueKeyIds (l ++ [a]) := by
  rw [UniqueKeyIds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateKeyStatus_keyId_s_hh (id : Nat) (st : KeyStatus) (l : List KeyEntry) : ((updateKeyStatus id st l).map (·.keyId)).Sublist (l.map (·.keyId)) := by
  induction l with
  | nil => simp [updateKeyStatus]
  | cons a0 t ih =>
    simp only [updateKeyStatus, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem UniqueKeyIds_updateKeyStatus_id (id : Nat) (st : KeyStatus) (l : List KeyEntry) (h : UniqueKeyIds l) : UniqueKeyIds (updateKeyStatus id st l) := by
  rw [UniqueKeyIds_n_hh] at h ⊢; exact h.sublist (updateKeyStatus_keyId_s_hh id st l)
theorem sumKeyBytes_findKey_fle  (k0 : Nat) (l0 : List KeyEntry) (e0 : KeyEntry) (h : findKey k0 l0 = some e0) : e0.bytes ≤ sumKeyBytes l0 := by
  induction l0 with
  | nil => simp [findKey] at h
  | cons a0 t0 ih =>
    simp only [findKey] at h; split at h
    · cases h; simp only [sumKeyBytes]; omega
    · have := ih h; simp only [sumKeyBytes]; omega
theorem um (i : Nat) (st : KeyStatus) (l : List KeyEntry) (x : KeyEntry) (h : x ∈ updateKeyStatus i st l) : ∃ y ∈ l, y.keyId = x.keyId := by
  induction l with
  | nil => simp [updateKeyStatus] at h
  | cons a t ih =>
    simp only [updateKeyStatus] at h; split at h
    · rcases List.mem_cons.1 h with h | h
      · exact ⟨a, by simp, by rw [h]⟩
      · exact ⟨x, by simp [h], rfl⟩
    · rcases List.mem_cons.1 h with h | h
      · exact ⟨a, by simp, by rw [h]⟩
      · obtain ⟨y, h1, h2⟩ := ih h; exact ⟨y, by simp [h1], h2⟩
theorem un (i : Nat) (st : KeyStatus) (l : List KeyEntry) (h : UniqueKeyIds l) : UniqueKeyIds (updateKeyStatus i st l) := by
  induction l with
  | nil => exact h
  | cons a t ih =>
    simp only [updateKeyStatus]; split
    · exact h
    · refine ⟨fun x hx => ?_, ih h.2⟩
      obtain ⟨y, h1, h2⟩ := um _ _ _ _ hx; rw [← h2]; exact h.1 y h1
theorem rm (i x : Nat) (l : List Nat) (h : x ∈ removeNat i l) : x ∈ l ∧ x ≠ i := by
  induction l with
  | nil => simp [removeNat] at h
  | cons a t ih => simp only [removeNat] at h; split at h <;> grind
theorem nr (i : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (removeNat i l) := by
  induction l with
  | nil => exact h
  | cons a t ih =>
    simp only [removeNat]; split
    · exact ih h.2
    · exact ⟨fun x hx => h.1 x (rm _ _ _ hx).1, ih h.2⟩
theorem al (ks : List KeyEntry) (l : List Nat) : AllLinkedValid ks l ↔ ∀ i ∈ l, ∃ k, findKey i ks = some k ∧ k.status ≠ .invalidated := by
  induction l with
  | nil => simp [AllLinkedValid]
  | cons a t ih => simp only [AllLinkedValid, ih, List.forall_mem_cons]
theorem fu (i j : Nat) (st : KeyStatus) (l : List KeyEntry) (k : KeyEntry) (h : findKey i l = some k) : ∃ m, findKey i (updateKeyStatus j st l) = some m ∧ ((i = j ∧ m.status = st) ∨ (i ≠ j ∧ m = k)) := by
  induction l with
  | nil => simp [findKey] at h
  | cons a t ih =>
    simp only [findKey] at h; simp only [updateKeyStatus]
    by_cases d : a.keyId = i
    · subst d; simp at h; subst h
      by_cases c : a.keyId = j <;> simp [c, findKey]
    · simp [d] at h
      by_cases c : a.keyId = j
      · have : i ≠ j := by rw [← c]; exact fun q => d q.symm
        simp [c, findKey, h, this, this.symm]
      · simp only [beq_iff_eq, c, d, if_false, findKey]; exact ih h
theorem lu (j : Nat) (st : KeyStatus) (ks : List KeyEntry) (l : List Nat) (hs : st ≠ .invalidated) (h : AllLinkedValid ks l) : AllLinkedValid (updateKeyStatus j st ks) l := by
  rw [al] at *; intro i hi; obtain ⟨k, h1, h2⟩ := h i hi
  obtain ⟨m, h3, h4⟩ := fu i j st ks k h1
  refine ⟨m, h3, ?_⟩; rcases h4 with h4 | h4
  · rw [h4.2]; exact hs
  · rw [h4.2]; exact h2
theorem lp (j : Nat) (ks : List KeyEntry) (l : List Nat) (h : AllLinkedValid ks l) : AllLinkedValid (updateKeyStatus j .positive ks) l := lu _ _ _ _ (by decide) h
theorem lv (j : Nat) (ks : List KeyEntry) (l : List Nat) (h : AllLinkedValid ks l) : AllLinkedValid (updateKeyStatus j .revoked ks) l := lu _ _ _ _ (by decide) h
theorem lr (j : Nat) (ks : List KeyEntry) (l : List Nat) (h : AllLinkedValid ks l) : AllLinkedValid ks (removeNat j l) := by
  rw [al] at *; exact fun i hi => h i (rm _ _ _ hi).1
theorem li (j : Nat) (ks : List KeyEntry) (l : List Nat) (h : AllLinkedValid ks l) : AllLinkedValid (updateKeyStatus j .invalidated ks) (removeNat j l) := by
  rw [al] at *; intro i hi; have r := rm _ _ _ hi; obtain ⟨k, h1, h2⟩ := h i r.1
  obtain ⟨m, h3, h4⟩ := fu i j .invalidated ks k h1
  refine ⟨m, h3, ?_⟩; rcases h4 with h4 | h4
  · exact absurd h4.1 r.2
  · rw [h4.2]; exact h2
theorem lc (a : KeyEntry) (ks : List KeyEntry) (l : List Nat) (h : AllLinkedValid ks l) (hn : (findKey a.keyId ks).isNone = true) : AllLinkedValid (a :: ks) l := by
  rw [al] at *; intro i hi; obtain ⟨k, h1, h2⟩ := h i hi
  refine ⟨k, ?_, h2⟩; simp only [findKey]; rw [if_neg]; exact h1
  intro c; simp at c; subst c; rw [h1] at hn; cases hn
--nohint um
--nohint rm
--nohint al
--nohint fu
--nohint lu

theorem step_ok (s : KeyringState) (op : KeyringOp) (h : ValidKeyring s) : ValidKeyring (stepKeyring s op) := by
  simp only [ValidKeyring] at h
  cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidKeyring]); (repeat' apply And.intro) <;> first | omega | grind [ValidKeyring, findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc] | grind (splits := 20) [ValidKeyring, Option.isSome, findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc, cases KeyStatus] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidKeyring, findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc, cases KeyStatus]) | ((skip) <;> grind [ValidKeyring, Option.isSome, findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc, cases KeyStatus]) | (simp_all [Option.isSome]; grind [findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc]) | grind (splits := 25) (ematch := 10) [ValidKeyring, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc, cases KeyStatus]))
theorem run_ok (ops : List KeyringOp) : ∀ s, ValidKeyring s → ValidKeyring (runKeyring s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (mk mb : Nat) : ValidKeyring (initKeyring mk mb) := by
  first | (simp [ValidKeyring, initKeyring, findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc]; done) | grind [ValidKeyring, initKeyring, findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc] | (simp [ValidKeyring, initKeyring, findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc]; omega)
theorem reach_ok (mk mb : Nat) (ops : List KeyringOp) : ValidKeyring (runKeyring (initKeyring mk mb) ops) := run_ok ops _ (init_ok mk mb)
grind_pattern reach_ok => runKeyring (initKeyring mk mb) ops

theorem kst (s : KeyringState) (op : KeyringOp) (i : Nat) (h : ∃ k, findKey i s.keys = some k ∧ k.status = .invalidated) : ∃ k, findKey i (stepKeyring s op).keys = some k ∧ k.status = .invalidated := by
  have h0 := h; obtain ⟨e, h, hk⟩ := h
  have g : ∀ j st, (∀ y, findKey j s.keys = some y → st ≠ .invalidated → y.status ≠ .invalidated) → ∃ k, findKey i (updateKeyStatus j st s.keys) = some k ∧ k.status = .invalidated := by
    intro j st c; obtain ⟨m, h3, h4⟩ := fu i j st _ _ h
    refine ⟨m, h3, ?_⟩; rcases h4 with h4 | h4
    · rw [h4.2]; by_cases q : st = .invalidated
      · exact q
      · exact absurd hk (c e (by rw [← h4.1]; exact h) q)
    · rw [h4.2]; exact hk
  cases op with
  | allocKey j b =>
    simp only [stepKeyring]; split
    · rename_i c; simp only [Bool.and_eq_true] at c
      refine ⟨e, ?_, hk⟩; simp only [findKey]; rw [if_neg]; exact h
      intro q; simp at q; subst q; have := c.2; rw [h] at this; cases this
    · exact h0
  | linkKey j => simp only [stepKeyring]; (repeat' split) <;> exact h0
  | unlinkKey j => simp only [stepKeyring]; (repeat' split) <;> exact h0
  | readKey j => simp only [stepKeyring]; (repeat' split) <;> exact h0
  | instantiateKey j =>
    simp only [stepKeyring]; split
    · rename_i y hy; split
      · rename_i c; exact g _ _ (fun z hz _ q => by rw [hy] at hz; cases hz; rw [q] at c; cases c)
      · exact h0
    · exact h0
  | revokeKey j =>
    simp only [stepKeyring]; split
    · rename_i y hy; split
      · rename_i c; exact g _ _ (fun z hz _ q => by rw [hy] at hz; cases hz; rw [q] at c; cases c)
      · exact h0
    · exact h0
  | invalidateKey j =>
    simp only [stepKeyring]; split
    · split
      · exact g _ _ (fun _ _ q => absurd rfl q)
      · exact h0
    · exact h0
theorem krn (ops : List KeyringOp) (i : Nat) : ∀ s : KeyringState, (∃ k, findKey i s.keys = some k ∧ k.status = .invalidated) → ∃ k, findKey i (runKeyring s ops).keys = some k ∧ k.status = .invalidated := by
  induction ops with
  | nil => intro s h; exact h
  | cons o t ih => intro s h; exact ih _ (kst _ _ _ h)
--nohint kst
--nohint krn

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidKeyring, initKeyring, findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc]; done) | grind [ValidKeyring, initKeyring, findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc] | (simp [ValidKeyring, initKeyring, findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc]))
  · grind [ValidKeyring, stepKeyring, findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc]
  · grind [ValidKeyring, stepKeyring, findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc]
  · grind [ValidKeyring, stepKeyring, findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc]
  · rename_i s i k ops h hk
    exact krn ops i s ⟨k, h, hk⟩
  · grind [ValidKeyring, stepKeyring, findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc]
  · grind [ValidKeyring, stepKeyring, findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc]
  · grind [ValidKeyring, stepKeyring, findKey, hasNat, removeNat, updateKeyStatus, sumKeyBytes, UniqueKeyIds, NoDupNat, AllLinkedValid, findKey_mem, findKey_none, findKey_isNone, sumKeyBytes_findKey_le, hasNat_iff, hasNat_f, hasNat_app, sumKeyBytes_append, NoDupNat_append, removeNat_len_le, updateKeyStatus_len_le, updateKeyStatus_len_eq, sumKeyBytes_updateKeyStatus_eq, sumKeyBytes_updateKeyStatus_le, NoDupNat_app, NoDupNat_cat, findKey_gs, findKey_gn, hasNat_app_or, sumKeyBytes_app_add, UniqueKeyIds_ap_id, UniqueKeyIds_updateKeyStatus_id, sumKeyBytes_findKey_fle, un, nr, lp, lv, lr, li, lc]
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
