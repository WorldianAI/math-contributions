/-
  AutoPrize (autoprize.org), problem linux-security-keys-keyring-revoke-expiry-fsm
  Accepted 2026-12-31, proof id 60230, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findKey_mem (k : Nat) (l : List KernelKey) (e : KernelKey) (h : findKey k l = some e) : e ∈ l ∧ e.keyId = k := by
  induction l <;> first | grind [findKey] | grind (splits := 20) [findKey, Option.isSome]
theorem findKey_none (k : Nat) (l : List KernelKey) (h : findKey k l = none) : ∀ e ∈ l, e.keyId ≠ k := by
  induction l <;> first | grind [findKey] | grind (splits := 20) [findKey, Option.isSome]
theorem findKey_isNone (k : Nat) (l : List KernelKey) (h : (findKey k l).isSome = false) : findKey k l = none := by
  induction l <;> first | grind [findKey, Option.isSome] | grind (splits := 20) [findKey, Option.isSome, Option.isSome]
theorem findKey_uniq (l : List KernelKey) (e : KernelKey) (hn : NoDupKeyId l) (h : e ∈ l) : findKey e.keyId l = some e := by
  induction l <;> first | grind [findKey, NoDupKeyId] | grind (splits := 20) [findKey, NoDupKeyId, Option.isSome]
theorem NoDupKeyId_append (l : List KernelKey) (a : KernelKey) (h : NoDupKeyId l) (h2 : ∀ x ∈ l, x.keyId ≠ a.keyId) : NoDupKeyId (l ++ [a]) := by
  induction l <;> first | grind [NoDupKeyId] | grind (splits := 20) [NoDupKeyId, Option.isSome]
theorem updateKey_len_le (kid : Nat) (st : KeyState) (l : List KernelKey) : (updateKey kid st l).length ≤ l.length := by
  induction l <;> first | grind [updateKey] | grind (splits := 20) [updateKey, Option.isSome]
theorem updateKey_len_eq (kid : Nat) (st : KeyState) (l : List KernelKey) : (updateKey kid st l).length = l.length := by
  induction l <;> first | grind [updateKey] | grind (splits := 20) [updateKey, Option.isSome]
theorem updateKey_key (kid : Nat) (st : KeyState) (l : List KernelKey) (x : KernelKey) (h : x ∈ updateKey kid st l) : ∃ y ∈ l, y.keyId = x.keyId := by
  induction l <;> first | grind [updateKey] | grind (splits := 20) [updateKey, Option.isSome]
theorem NoDupKeyId_updateKey_p (kid : Nat) (st : KeyState) (l : List KernelKey) (h : NoDupKeyId l) : NoDupKeyId (updateKey kid st l) := by
  induction l <;> first | grind [updateKey, NoDupKeyId, updateKey_key] | grind (splits := 20) [updateKey, NoDupKeyId, updateKey_key, Option.isSome]
theorem NoDupKeyId_cat_keyId (l m : List KernelKey) : NoDupKeyId (l ++ m) ↔ NoDupKeyId l ∧ NoDupKeyId m ∧ ∀ x ∈ l, ∀ y ∈ m, x.keyId ≠ y.keyId := by
  induction l <;> first | grind [NoDupKeyId] | grind (splits := 20) [NoDupKeyId, Option.isSome]
theorem findKey_gs (kid : Nat) (l : List KernelKey) (x : KernelKey) (h : findKey kid l = some x) : x ∈ l ∧ (x.keyId == kid) := by
  induction l <;> first | grind [findKey] | grind (splits := 20) [findKey, Option.isSome]
theorem findKey_gn (kid : Nat) (l : List KernelKey) (h : findKey kid l = none) : ∀ x ∈ l, ¬(x.keyId == kid) := by
  induction l <;> first | grind [findKey] | grind (splits := 20) [findKey, Option.isSome]
theorem countKeyState_app_add (st : KeyState) (l m : List KernelKey) : countKeyState st (l ++ m) = countKeyState st l + countKeyState st m := by
  induction l <;> first | grind [countKeyState] | grind (splits := 20) [countKeyState, Option.isSome]
theorem countKeyState_findKey_ge (st : KeyState) (k : Nat) (l : List KernelKey) (e : KernelKey) (h : findKey k l = some e) : ((if e.state == st then 1 else 0)) ≤ countKeyState st l := by
  induction l <;> first | grind [findKey, countKeyState] | grind (splits := 20) [findKey, countKeyState, Option.isSome]
theorem NoDupKeyId_n_hh (l : List KernelKey) : (NoDupKeyId l) ↔ (l.map (·.keyId)).Nodup := by
  induction l with
  | nil => simp [NoDupKeyId]
  | cons a0 t ih => simp only [NoDupKeyId, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupKeyId_ap_id (a : KernelKey) (l : List KernelKey) (h : NoDupKeyId l) (h2 : ∀ x ∈ l, x.keyId ≠ a.keyId) : NoDupKeyId (l ++ [a]) := by
  rw [NoDupKeyId_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateKey_keyId_s_hh (kid : Nat) (st : KeyState) (l : List KernelKey) : ((updateKey kid st l).map (·.keyId)).Sublist (l.map (·.keyId)) := by
  induction l with
  | nil => simp [updateKey]
  | cons a0 t ih =>
    simp only [updateKey, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupKeyId_updateKey_id (kid : Nat) (st : KeyState) (l : List KernelKey) (h : NoDupKeyId l) : NoDupKeyId (updateKey kid st l) := by
  rw [NoDupKeyId_n_hh] at h ⊢; exact h.sublist (updateKey_keyId_s_hh kid st l)
theorem countKeyState_findKey_fle (st : KeyState) (k0 : Nat) (l0 : List KernelKey) (e0 : KernelKey) (h : findKey k0 l0 = some e0) : (if e0.state == st then 1 else 0) ≤ countKeyState st l0 := by
  induction l0 with
  | nil => simp [findKey] at h
  | cons a0 t0 ih =>
    simp only [findKey] at h; split at h
    · cases h; simp only [countKeyState]; omega
    · have := ih h; simp only [countKeyState]; omega
theorem njx_hh {α β : Type} (f : α → β) (l : List α) (h : (l.map f).Nodup) (x y : α) (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with g | g <;> rcases List.mem_cons.1 hy with k | k
    · rw [g, k]
    · exact absurd (by rw [← g, e]; exact List.mem_map_of_mem k) h.1
    · exact absurd (by rw [← k, ← e]; exact List.mem_map_of_mem g) h.1
    · exact ih h.2 g k
theorem NoDupKeyId_KernelKey_keyId_uq_hh (l : List KernelKey) (hn : NoDupKeyId l) (x y : KernelKey) (hx : x ∈ l) (hy : y ∈ l) (e : x.keyId = y.keyId) : x = y := by
  rw [NoDupKeyId_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updateKey_yw (kid0 : Nat) (st0 : KeyState) (l : List KernelKey) (x : KernelKey) (h : x ∈ updateKey kid0 st0 l) : x ∈ l ∨ ∃ y ∈ l, y.keyId = kid0 ∧ x = (fun w1 : KernelKey => { w1 with state := st0 }) y := by
  induction l with
  | nil => simp [updateKey] at h
  | cons a0 t ih => simp only [updateKey] at h; grind
theorem updateKey_yz_hh (kid0 : Nat) (st0 : KeyState) (l : List KernelKey) (h : ∀ y ∈ l, y.keyId ≠ kid0) : updateKey kid0 st0 l = l := by
  induction l with
  | nil => simp [updateKey]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateKey, *]
theorem updateKey_keyId_yk_hh (kid0 : Nat) (st0 : KeyState) (l : List KernelKey) (hf : ∀ y, ((fun w1 : KernelKey => { w1 with state := st0 }) y).keyId = y.keyId) (hn : (l.map (·.keyId)).Nodup) (x : KernelKey) (h : x ∈ updateKey kid0 st0 l) : (x ∈ l ∧ x.keyId ≠ kid0) ∨ ∃ y ∈ l, y.keyId = kid0 ∧ x = (fun w1 : KernelKey => { w1 with state := st0 }) y := by
  induction l with
  | nil => simp [updateKey] at h
  | cons a0 t ih => have hz := updateKey_yz_hh kid0 st0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateKey] at h; grind
theorem countKeyState_updateKey_ym_hh (st0 : KeyState) (kid0 : Nat) (st0 : KeyState) (l : List KernelKey) (e : KernelKey) (hn : (l.map (·.keyId)).Nodup) (hm : e ∈ l) (hk : e.keyId = kid0) : countKeyState st0 (updateKey kid0 st0 l) + countKeyState st0 [e] = countKeyState st0 l + countKeyState st0 [(fun w1 : KernelKey => { w1 with state := st0 }) e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateKey_yz_hh kid0 st0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateKey, countKeyState, w, hk]; try omega
    · have := i g; have c : ¬ (a0.keyId = kid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateKey, countKeyState, c] at *; omega
theorem updateKey_findKey_fs (kid0 : Nat) (st0 : KeyState) (l : List KernelKey) (hf : ∀ y, ((fun w1 : KernelKey => { w1 with state := st0 }) y).keyId = y.keyId) : findKey kid0 (updateKey kid0 st0 l) = (findKey kid0 l).map (fun w1 : KernelKey => { w1 with state := st0 }) := by
  induction l with
  | nil => simp [updateKey, findKey]
  | cons a0 t ih => by_cases c : a0.keyId = kid0 <;> simp [updateKey, findKey, c, hf, ih]
theorem updateKey_findKey_fo (kid0 : Nat) (st0 : KeyState) (l : List KernelKey) (j : Nat) (hf : ∀ y, ((fun w1 : KernelKey => { w1 with state := st0 }) y).keyId = y.keyId) (hj : j ≠ kid0) : findKey j (updateKey kid0 st0 l) = findKey j l := by
  induction l with
  | nil => simp [updateKey, findKey]
  | cons a0 t ih => by_cases c : a0.keyId = kid0 <;> by_cases c2 : a0.keyId = j <;> first | (simp [updateKey, findKey, c, c2, hf, ih]; done) | (simp [updateKey, findKey, c, c2, hf, ih] <;> simp_all; done) | grind [updateKey, findKey]
theorem updateKey_NoDupKeyId_yi_hh (kid0 : Nat) (st0 : KeyState) (l : List KernelKey) (y : KernelKey) (hn : NoDupKeyId l) (h : y ∈ l) : (y ∈ updateKey kid0 st0 l ∧ y.keyId ≠ kid0) ∨ ((fun w1 : KernelKey => { w1 with state := st0 }) y ∈ updateKey kid0 st0 l ∧ y.keyId = kid0) := by
  rw [NoDupKeyId_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateKey_yz_hh kid0 st0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.keyId = kid0
      · exact Or.inr ⟨by simp [updateKey, c], c⟩
      · exact Or.inl ⟨by simp [updateKey, c], c⟩
    · by_cases c : a0.keyId = kid0
      · have e : y.keyId ≠ kid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateKey, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateKey, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateKey, c, q.1], q.2⟩
grind_pattern updateKey_NoDupKeyId_yi_hh => updateKey kid0 st0 l, y ∈ l
theorem updateKey_NoDupKeyId_ye_hh (kid0 : Nat) (st0 : KeyState) (l : List KernelKey) (e x : KernelKey) (hf : ∀ y, ((fun w1 : KernelKey => { w1 with state := st0 }) y).keyId = y.keyId) (hn : NoDupKeyId l) (hm : e ∈ l) (hk : e.keyId = kid0) (h : x ∈ updateKey kid0 st0 l) : (x ∈ l ∧ x.keyId ≠ kid0) ∨ x = (fun w1 : KernelKey => { w1 with state := st0 }) e := by
  have q := hn; rw [NoDupKeyId_n_hh] at q
  rcases updateKey_keyId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupKeyId_KernelKey_keyId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateKey_NoDupKeyId_ye_hh => x ∈ updateKey kid0 st0 l, e ∈ l
theorem updateKey_NoDupKeyId_yk (kid0 : Nat) (st0 : KeyState) (l : List KernelKey) (hf : ∀ y, ((fun w1 : KernelKey => { w1 with state := st0 }) y).keyId = y.keyId) (hn : NoDupKeyId l) (x : KernelKey) (h : x ∈ updateKey kid0 st0 l) : (x ∈ l ∧ x.keyId ≠ kid0) ∨ ∃ y ∈ l, y.keyId = kid0 ∧ x = (fun w1 : KernelKey => { w1 with state := st0 }) y := by
  rw [NoDupKeyId_n_hh] at hn; exact updateKey_keyId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findKey_pk_hh (kid0 : Nat) (l : List KernelKey) (e : KernelKey) (h : findKey kid0 l = some e) : e ∈ l ∧ (e.keyId == kid0) := by
  induction l generalizing e with
  | nil => simp [findKey] at h
  | cons a0 t ih => first | grind [findKey] | (simp only [findKey] at h; (repeat' split at h) <;> grind)
grind_pattern findKey_pk_hh => findKey kid0 l, some e
theorem findKey_pk (kid0 : Nat) (l : List KernelKey) (e : KernelKey) (h : findKey kid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findKey] at h
  | cons a0 t ih => first | grind [findKey] | (simp only [findKey] at h; (repeat' split at h) <;> grind)
theorem countKeyState_ml_hh (st0 : KeyState) (l : List KernelKey) (e : KernelKey) (h : e ∈ l) : countKeyState st0 [e] ≤ countKeyState st0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countKeyState]; omega
                    · have := ih g; simp only [countKeyState] at *; omega
grind_pattern countKeyState_ml_hh => countKeyState st0 l, e ∈ l
theorem NoDupKeyId_pw_hh (l : List KernelKey) : NoDupKeyId l ↔ l.Pairwise (fun uu vv => uu.keyId ≠ vv.keyId) := by
  induction l with
  | nil => simp [NoDupKeyId]
  | cons a t ih => first | (simp only [NoDupKeyId, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupKeyId]
    | cons c u =>
      simp only [NoDupKeyId] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupKeyId_sl_hh (l m : List KernelKey) (h : m.Sublist l) (h2 : NoDupKeyId l) : NoDupKeyId m := by
  rw [NoDupKeyId_pw_hh] at *; exact h2.sublist h
theorem NoDupKeyId_tail_sq (l : List KernelKey) (h : NoDupKeyId l) : NoDupKeyId l.tail := NoDupKeyId_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupKeyId_dropLast_sq (l : List KernelKey) (h : NoDupKeyId l) : NoDupKeyId l.dropLast := NoDupKeyId_sl_hh _ _ (List.dropLast_sublist _) h
--auto
theorem be (a b : KeyState) (h : (a == b) = true) : a = b := by cases a <;> cases b <;> first | rfl | cases h
theorem uc (i : Nat) (st q : KeyState) (l : List KernelKey) (k : KernelKey) (h : findKey i l = some k) : countKeyState q (updateKey i st l) + (if k.state == q then 1 else 0) = countKeyState q l + (if st == q then 1 else 0) := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findKey] at h; simp only [updateKey]; split at h
    · rename_i c; rw [if_pos c]; cases h; simp only [countKeyState]; omega
    · rename_i c; rw [if_neg c]; have := ih h; simp only [countKeyState]; omega
theorem up (i j : Nat) (st : KeyState) (l : List KernelKey) (k : KernelKey) (h : findKey i l = some k) : ∃ m, findKey i (updateKey j st l) = some m ∧ (m = k ∨ (i = j ∧ m.state = st)) := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findKey] at h; simp only [updateKey]; split at h
    · rename_i c; cases h; split
      · rename_i d; exact ⟨{ k with state := st }, by simp only [findKey]; rw [if_pos c], Or.inr ⟨by simp at c d; omega, rfl⟩⟩
      · exact ⟨k, by simp only [findKey]; rw [if_pos c], Or.inl rfl⟩
    · rename_i c; split
      · exact ⟨k, by simp only [findKey]; rw [if_neg c]; exact h, Or.inl rfl⟩
      · obtain ⟨m, e, z⟩ := ih h; exact ⟨m, by simp only [findKey]; rw [if_neg c]; exact e, z⟩
def dd (k : KernelKey) : Prop := k.state = .revoked ∨ k.state = .invalidated
theorem us (i j : Nat) (st : KeyState) (l : List KernelKey) (k : KernelKey) (h : findKey i l = some k) (d : dd k) (z : i = j → st = .revoked ∨ st = .invalidated) : ∃ m, findKey i (updateKey j st l) = some m ∧ dd m := by
  obtain ⟨m, e, q⟩ := up i j st l k h; refine ⟨m, e, ?_⟩; rcases q with q | q
  · rw [q]; exact d
  · unfold dd; rw [q.2]; exact z q.1
theorem ds (s : KeyringState) (op : KeyringOp) (i : Nat) (k : KernelKey) (f : findKey i s.keys = some k) (d : dd k) : ∃ m, findKey i (stepKeyring s op).keys = some m ∧ dd m := by
  cases op with
  | allocKey j x =>
    simp only [stepKeyring]; split
    · rename_i c; simp only [Bool.and_eq_true, Bool.not_eq_true'] at c
      refine ⟨k, ?_, d⟩; simp only [findKey]; rw [if_neg ?_]; exact f
      intro e; have e : j = i := by simpa using e
      have c := c.2; rw [e] at c; simp only [hasKeyId, f, Option.isSome] at c; cases c
    · exact ⟨k, f, d⟩
  | instantiateKey j =>
    simp only [stepKeyring]; split
    · rename_i k2 e; split
      · rename_i c; refine us _ _ _ _ _ f d (fun ij => ?_); rw [ij, e] at f; cases f; have c := be _ _ c
        unfold dd at d; rw [c] at d; rcases d with d | d <;> cases d
      · exact ⟨k, f, d⟩
    · exact ⟨k, f, d⟩
  | revokeKey j => simp only [stepKeyring]; repeat' split
                   all_goals first | exact ⟨k, f, d⟩ | exact us _ _ _ _ _ f d (fun _ => Or.inl rfl)
  | invalidateKey j => simp only [stepKeyring]; repeat' split
                       all_goals first | exact ⟨k, f, d⟩ | exact us _ _ _ _ _ f d (fun _ => Or.inr rfl)
  | advanceClock j => simp only [stepKeyring]; repeat' split
                      all_goals exact ⟨k, f, d⟩
  | searchKey j => simp only [stepKeyring]; repeat' split
                   all_goals exact ⟨k, f, d⟩
theorem dr (i : Nat) (ops : List KeyringOp) : ∀ (s : KeyringState) (k : KernelKey), findKey i s.keys = some k → dd k → ∃ m, findKey i (runKeyring s ops).keys = some m ∧ dd m := by
  induction ops with
  | nil => exact fun s k f d => ⟨k, f, d⟩
  | cons op t ih => intro s k f d; obtain ⟨m, e, z⟩ := ds s op i k f d; exact ih _ m e z
--nohint be
--nohint uc
--nohint up
--nohint dd
--nohint us
--nohint ds
--nohint dr

set_option maxHeartbeats 0 in
theorem step_ok (s : KeyringState) (op : KeyringOp) (h : ValidKeyring s) : ValidKeyring (stepKeyring s op) := by
  simp only [ValidKeyring] at h
  cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidKeyring]); (repeat' apply And.intro)))
  · omega
  · grind [findKey, hasKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_gs, findKey_gn, findKey_pk]
  · grind [findKey, hasKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_gs, findKey_gn, findKey_pk]
  · grind [findKey, hasKeyId, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, NoDupKeyId_ap_id, findKey_pk, NoDupKeyId_tail_sq, NoDupKeyId_dropLast_sq]
  · grind [findKey, hasKeyId, countKeyState, findKey_mem, findKey_none, findKey_isNone, findKey_gs, findKey_gn, countKeyState_app_add, findKey_pk]
  · grind [findKey, hasKeyId, countKeyState, findKey_mem, findKey_none, findKey_isNone, findKey_gs, findKey_gn, countKeyState_app_add, findKey_pk]
  · grind [findKey, hasKeyId, countKeyState, findKey_mem, findKey_none, findKey_isNone, findKey_gs, findKey_gn, countKeyState_app_add, findKey_pk]
  · grind [findKey, hasKeyId, countKeyState, findKey_mem, findKey_none, findKey_isNone, findKey_gs, findKey_gn, countKeyState_app_add, findKey_pk]
  · grind [findKey, hasKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_gs, findKey_gn, findKey_pk]
  · omega
  · grind [findKey, updateKey, findKey_mem, findKey_none, findKey_isNone, updateKey_len_le, updateKey_len_eq, updateKey_key, findKey_gs, findKey_gn, updateKey_yw, updateKey_findKey_fs, updateKey_findKey_fo, findKey_pk]
  · grind [findKey, updateKey, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, NoDupKeyId_append, updateKey_len_le, updateKey_len_eq, updateKey_key, NoDupKeyId_updateKey_p, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, updateKey_yw, updateKey_findKey_fs, updateKey_findKey_fo, updateKey_NoDupKeyId_yk, findKey_pk, NoDupKeyId_tail_sq, NoDupKeyId_dropLast_sq]
  · rename_i f c; have a := uc _ .instantiated .embryonic _ _ f; rw [be _ _ c] at a; change _ + 1 = _ + 0 at a; have := h.2.2.2.1; omega
  · rename_i f c; have a := uc _ .instantiated .instantiated _ _ f; rw [be _ _ c] at a; change _ + 0 = _ + 1 at a; have := h.2.2.2.2.1; omega
  · rename_i f c; have a := uc _ .instantiated .revoked _ _ f; rw [be _ _ c] at a; change _ + 0 = _ + 0 at a; have := h.2.2.2.2.2.1; omega
  · rename_i f c; have a := uc _ .instantiated .invalidated _ _ f; rw [be _ _ c] at a; change _ + 0 = _ + 0 at a; have := h.2.2.2.2.2.2.1; omega
  · grind [findKey, updateKey, countKeyState, findKey_mem, findKey_none, findKey_isNone, updateKey_len_le, updateKey_len_eq, updateKey_key, findKey_gs, findKey_gn, updateKey_yw, updateKey_findKey_fs, updateKey_findKey_fo, findKey_pk]
  · omega
  · grind [findKey, updateKey, findKey_mem, findKey_none, findKey_isNone, updateKey_len_le, updateKey_len_eq, updateKey_key, findKey_gs, findKey_gn, updateKey_yw, updateKey_findKey_fs, updateKey_findKey_fo, findKey_pk]
  · grind [findKey, updateKey, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, NoDupKeyId_append, updateKey_len_le, updateKey_len_eq, updateKey_key, NoDupKeyId_updateKey_p, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, updateKey_yw, updateKey_findKey_fs, updateKey_findKey_fo, updateKey_NoDupKeyId_yk, findKey_pk, NoDupKeyId_tail_sq, NoDupKeyId_dropLast_sq]
  · rename_i f c; have a := uc _ .revoked .embryonic _ _ f; rw [be _ _ c] at a; change _ + 1 = _ + 0 at a; have := h.2.2.2.1; omega
  · rename_i f c; have a := uc _ .revoked .instantiated _ _ f; rw [be _ _ c] at a; change _ + 0 = _ + 0 at a; have := h.2.2.2.2.1; omega
  · rename_i f c; have a := uc _ .revoked .revoked _ _ f; rw [be _ _ c] at a; change _ + 0 = _ + 1 at a; have := h.2.2.2.2.2.1; omega
  · rename_i f c; have a := uc _ .revoked .invalidated _ _ f; rw [be _ _ c] at a; change _ + 0 = _ + 0 at a; have := h.2.2.2.2.2.2.1; omega
  · grind [findKey, updateKey, countKeyState, findKey_mem, findKey_none, findKey_isNone, updateKey_len_le, updateKey_len_eq, updateKey_key, findKey_gs, findKey_gn, updateKey_yw, updateKey_findKey_fs, updateKey_findKey_fo, findKey_pk]
  · omega
  · grind [findKey, updateKey, findKey_mem, findKey_none, findKey_isNone, updateKey_len_le, updateKey_len_eq, updateKey_key, findKey_gs, findKey_gn, updateKey_yw, updateKey_findKey_fs, updateKey_findKey_fo, findKey_pk]
  · grind [findKey, updateKey, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, NoDupKeyId_append, updateKey_len_le, updateKey_len_eq, updateKey_key, NoDupKeyId_updateKey_p, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, updateKey_yw, updateKey_findKey_fs, updateKey_findKey_fo, updateKey_NoDupKeyId_yk, findKey_pk, NoDupKeyId_tail_sq, NoDupKeyId_dropLast_sq]
  · rename_i f _ c; have a := uc _ .revoked .embryonic _ _ f; rw [be _ _ c] at a; change _ + 0 = _ + 0 at a; have := h.2.2.2.1; omega
  · rename_i f _ c; have a := uc _ .revoked .instantiated _ _ f; rw [be _ _ c] at a; change _ + 1 = _ + 0 at a; have := h.2.2.2.2.1; omega
  · rename_i f _ c; have a := uc _ .revoked .revoked _ _ f; rw [be _ _ c] at a; change _ + 0 = _ + 1 at a; have := h.2.2.2.2.2.1; omega
  · rename_i f _ c; have a := uc _ .revoked .invalidated _ _ f; rw [be _ _ c] at a; change _ + 0 = _ + 0 at a; have := h.2.2.2.2.2.2.1; omega
  · grind [findKey, updateKey, countKeyState, findKey_mem, findKey_none, findKey_isNone, updateKey_len_le, updateKey_len_eq, updateKey_key, findKey_gs, findKey_gn, updateKey_yw, updateKey_findKey_fs, updateKey_findKey_fo, findKey_pk]
  · omega
  · grind [findKey, updateKey, findKey_mem, findKey_none, findKey_isNone, updateKey_len_le, updateKey_len_eq, updateKey_key, findKey_gs, findKey_gn, updateKey_yw, updateKey_findKey_fs, updateKey_findKey_fo, findKey_pk]
  · grind [findKey, updateKey, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, NoDupKeyId_append, updateKey_len_le, updateKey_len_eq, updateKey_key, NoDupKeyId_updateKey_p, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, updateKey_yw, updateKey_findKey_fs, updateKey_findKey_fo, updateKey_NoDupKeyId_yk, findKey_pk, NoDupKeyId_tail_sq, NoDupKeyId_dropLast_sq]
  · rename_i f c; have a := uc _ .invalidated .embryonic _ _ f; rw [be _ _ c] at a; change _ + 1 = _ + 0 at a; have := h.2.2.2.1; omega
  · rename_i f c; have a := uc _ .invalidated .instantiated _ _ f; rw [be _ _ c] at a; change _ + 0 = _ + 0 at a; have := h.2.2.2.2.1; omega
  · rename_i f c; have a := uc _ .invalidated .revoked _ _ f; rw [be _ _ c] at a; change _ + 0 = _ + 0 at a; have := h.2.2.2.2.2.1; omega
  · rename_i f c; have a := uc _ .invalidated .invalidated _ _ f; rw [be _ _ c] at a; change _ + 0 = _ + 1 at a; have := h.2.2.2.2.2.2.1; omega
  · grind [findKey, updateKey, countKeyState, findKey_mem, findKey_none, findKey_isNone, updateKey_len_le, updateKey_len_eq, updateKey_key, findKey_gs, findKey_gn, updateKey_yw, updateKey_findKey_fs, updateKey_findKey_fo, findKey_pk]
  · omega
  · grind [findKey, updateKey, findKey_mem, findKey_none, findKey_isNone, updateKey_len_le, updateKey_len_eq, updateKey_key, findKey_gs, findKey_gn, updateKey_yw, updateKey_findKey_fs, updateKey_findKey_fo, findKey_pk]
  · grind [findKey, updateKey, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, NoDupKeyId_append, updateKey_len_le, updateKey_len_eq, updateKey_key, NoDupKeyId_updateKey_p, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, updateKey_yw, updateKey_findKey_fs, updateKey_findKey_fo, updateKey_NoDupKeyId_yk, findKey_pk, NoDupKeyId_tail_sq, NoDupKeyId_dropLast_sq]
  · rename_i f _ c; have a := uc _ .invalidated .embryonic _ _ f; rw [be _ _ c] at a; change _ + 0 = _ + 0 at a; have := h.2.2.2.1; omega
  · rename_i f _ c; have a := uc _ .invalidated .instantiated _ _ f; rw [be _ _ c] at a; change _ + 1 = _ + 0 at a; have := h.2.2.2.2.1; omega
  · rename_i f _ c; have a := uc _ .invalidated .revoked _ _ f; rw [be _ _ c] at a; change _ + 0 = _ + 0 at a; have := h.2.2.2.2.2.1; omega
  · rename_i f _ c; have a := uc _ .invalidated .invalidated _ _ f; rw [be _ _ c] at a; change _ + 0 = _ + 1 at a; have := h.2.2.2.2.2.2.1; omega
  · grind [findKey, updateKey, countKeyState, findKey_mem, findKey_none, findKey_isNone, updateKey_len_le, updateKey_len_eq, updateKey_key, findKey_gs, findKey_gn, updateKey_yw, updateKey_findKey_fs, updateKey_findKey_fo, findKey_pk]
  · omega
  · grind [findKey, updateKey, findKey_mem, findKey_none, findKey_isNone, updateKey_len_le, updateKey_len_eq, updateKey_key, findKey_gs, findKey_gn, updateKey_yw, updateKey_findKey_fs, updateKey_findKey_fo, findKey_pk]
  · grind [findKey, updateKey, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, NoDupKeyId_append, updateKey_len_le, updateKey_len_eq, updateKey_key, NoDupKeyId_updateKey_p, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, updateKey_yw, updateKey_findKey_fs, updateKey_findKey_fo, updateKey_NoDupKeyId_yk, findKey_pk, NoDupKeyId_tail_sq, NoDupKeyId_dropLast_sq]
  · rename_i f _ _ c; have a := uc _ .invalidated .embryonic _ _ f; rw [be _ _ c] at a; change _ + 0 = _ + 0 at a; have := h.2.2.2.1; omega
  · rename_i f _ _ c; have a := uc _ .invalidated .instantiated _ _ f; rw [be _ _ c] at a; change _ + 0 = _ + 0 at a; have := h.2.2.2.2.1; omega
  · rename_i f _ _ c; have a := uc _ .invalidated .revoked _ _ f; rw [be _ _ c] at a; change _ + 1 = _ + 0 at a; have := h.2.2.2.2.2.1; omega
  · rename_i f _ _ c; have a := uc _ .invalidated .invalidated _ _ f; rw [be _ _ c] at a; change _ + 0 = _ + 1 at a; have := h.2.2.2.2.2.2.1; omega
  · grind [findKey, updateKey, countKeyState, findKey_mem, findKey_none, findKey_isNone, updateKey_len_le, updateKey_len_eq, updateKey_key, findKey_gs, findKey_gn, updateKey_yw, updateKey_findKey_fs, updateKey_findKey_fo, findKey_pk]
theorem run_ok (ops : List KeyringOp) : ∀ s, ValidKeyring s → ValidKeyring (runKeyring s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) : ValidKeyring (initKeyring cap) := by
  first | (simp [ValidKeyring, initKeyring, findKey, hasKeyId, updateKey, countKeyState, keyUsable, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, NoDupKeyId_append, updateKey_len_le, updateKey_len_eq, updateKey_key, NoDupKeyId_updateKey_p, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countKeyState_app_add, countKeyState_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countKeyState_findKey_fle, updateKey_yw, updateKey_findKey_fs, updateKey_findKey_fo, updateKey_NoDupKeyId_yk, findKey_pk, NoDupKeyId_tail_sq, NoDupKeyId_dropLast_sq]; done) | grind [ValidKeyring, initKeyring, findKey, hasKeyId, updateKey, countKeyState, keyUsable, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, NoDupKeyId_append, updateKey_len_le, updateKey_len_eq, updateKey_key, NoDupKeyId_updateKey_p, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countKeyState_app_add, countKeyState_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countKeyState_findKey_fle, updateKey_yw, updateKey_findKey_fs, updateKey_findKey_fo, updateKey_NoDupKeyId_yk, findKey_pk, NoDupKeyId_tail_sq, NoDupKeyId_dropLast_sq] | (simp [ValidKeyring, initKeyring, findKey, hasKeyId, updateKey, countKeyState, keyUsable, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, NoDupKeyId_append, updateKey_len_le, updateKey_len_eq, updateKey_key, NoDupKeyId_updateKey_p, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countKeyState_app_add, countKeyState_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countKeyState_findKey_fle, updateKey_yw, updateKey_findKey_fs, updateKey_findKey_fo, updateKey_NoDupKeyId_yk, findKey_pk, NoDupKeyId_tail_sq, NoDupKeyId_dropLast_sq]; omega)
theorem reach_ok (cap : Nat) (ops : List KeyringOp) : ValidKeyring (runKeyring (initKeyring cap) ops) := run_ok ops _ (init_ok cap)
grind_pattern reach_ok => runKeyring (initKeyring cap) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidKeyring, initKeyring, findKey, hasKeyId, updateKey, countKeyState, keyUsable, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, NoDupKeyId_append, updateKey_len_le, updateKey_len_eq, updateKey_key, NoDupKeyId_updateKey_p, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countKeyState_app_add, countKeyState_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countKeyState_findKey_fle, updateKey_yw, updateKey_findKey_fs, updateKey_findKey_fo, updateKey_NoDupKeyId_yk, findKey_pk, NoDupKeyId_tail_sq, NoDupKeyId_dropLast_sq]; done) | grind [ValidKeyring, initKeyring, findKey, hasKeyId, updateKey, countKeyState, keyUsable, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, NoDupKeyId_append, updateKey_len_le, updateKey_len_eq, updateKey_key, NoDupKeyId_updateKey_p, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countKeyState_app_add, countKeyState_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countKeyState_findKey_fle, updateKey_yw, updateKey_findKey_fs, updateKey_findKey_fo, updateKey_NoDupKeyId_yk, findKey_pk, NoDupKeyId_tail_sq, NoDupKeyId_dropLast_sq] | (simp [ValidKeyring, initKeyring, findKey, hasKeyId, updateKey, countKeyState, keyUsable, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, NoDupKeyId_append, updateKey_len_le, updateKey_len_eq, updateKey_key, NoDupKeyId_updateKey_p, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countKeyState_app_add, countKeyState_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countKeyState_findKey_fle, updateKey_yw, updateKey_findKey_fs, updateKey_findKey_fo, updateKey_NoDupKeyId_yk, findKey_pk, NoDupKeyId_tail_sq, NoDupKeyId_dropLast_sq]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKey, hasKeyId, updateKey, countKeyState, keyUsable, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, NoDupKeyId_append, updateKey_len_le, updateKey_len_eq, updateKey_key, NoDupKeyId_updateKey_p, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countKeyState_app_add, countKeyState_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countKeyState_findKey_fle, updateKey_yw, updateKey_findKey_fs, updateKey_findKey_fo, updateKey_NoDupKeyId_yk, findKey_pk, NoDupKeyId_tail_sq, NoDupKeyId_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [findKey, hasKeyId, updateKey, countKeyState, keyUsable, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, NoDupKeyId_append, updateKey_len_le, updateKey_len_eq, updateKey_key, NoDupKeyId_updateKey_p, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countKeyState_app_add, countKeyState_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countKeyState_findKey_fle, updateKey_yw, updateKey_findKey_fs, updateKey_findKey_fo, updateKey_NoDupKeyId_yk, findKey_pk, NoDupKeyId_tail_sq, NoDupKeyId_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKey, hasKeyId, updateKey, countKeyState, keyUsable, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, NoDupKeyId_append, updateKey_len_le, updateKey_len_eq, updateKey_key, NoDupKeyId_updateKey_p, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countKeyState_app_add, countKeyState_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countKeyState_findKey_fle, updateKey_yw, updateKey_findKey_fs, updateKey_findKey_fo, updateKey_NoDupKeyId_yk, findKey_pk, NoDupKeyId_tail_sq, NoDupKeyId_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [findKey, hasKeyId, updateKey, countKeyState, keyUsable, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, NoDupKeyId_append, updateKey_len_le, updateKey_len_eq, updateKey_key, NoDupKeyId_updateKey_p, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countKeyState_app_add, countKeyState_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countKeyState_findKey_fle, updateKey_yw, updateKey_findKey_fs, updateKey_findKey_fo, updateKey_NoDupKeyId_yk, findKey_pk, NoDupKeyId_tail_sq, NoDupKeyId_dropLast_sq]))
  · (simp_all [findKey, hasKeyId, updateKey, countKeyState, keyUsable, initKeyring, stepKeyring, runKeyring, NoDupKeyId, ValidKeyring, keyringWitnessTrace, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, NoDupKeyId_append, updateKey_len_le, updateKey_len_eq, updateKey_key, NoDupKeyId_updateKey_p, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countKeyState_app_add, countKeyState_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countKeyState_findKey_fle, updateKey_yw, updateKey_findKey_fs, updateKey_findKey_fo, updateKey_NoDupKeyId_yk, findKey_pk, NoDupKeyId_tail_sq, NoDupKeyId_dropLast_sq]; done)
  · (simp_all [findKey, hasKeyId, updateKey, countKeyState, keyUsable, initKeyring, stepKeyring, runKeyring, NoDupKeyId, ValidKeyring, keyringWitnessTrace, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, NoDupKeyId_append, updateKey_len_le, updateKey_len_eq, updateKey_key, NoDupKeyId_updateKey_p, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countKeyState_app_add, countKeyState_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countKeyState_findKey_fle, updateKey_yw, updateKey_findKey_fs, updateKey_findKey_fo, updateKey_NoDupKeyId_yk, findKey_pk, NoDupKeyId_tail_sq, NoDupKeyId_dropLast_sq]; done)
  · rename_i s ops i k h f d; obtain ⟨m, e, z⟩ := dr i ops s k f d
    refine ⟨m, e, z, ?_⟩; unfold dd at z; simp only [keyUsable]; rcases z with z | z <;> rw [z] <;> rfl
  · grind [ValidKeyring, stepKeyring, findKey, hasKeyId, updateKey, countKeyState, keyUsable, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, NoDupKeyId_append, updateKey_len_le, updateKey_len_eq, updateKey_key, NoDupKeyId_updateKey_p, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countKeyState_app_add, countKeyState_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countKeyState_findKey_fle, updateKey_yw, updateKey_findKey_fs, updateKey_findKey_fo, updateKey_NoDupKeyId_yk, findKey_pk, NoDupKeyId_tail_sq, NoDupKeyId_dropLast_sq]
  · grind [ValidKeyring, stepKeyring, findKey, hasKeyId, updateKey, countKeyState, keyUsable, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, NoDupKeyId_append, updateKey_len_le, updateKey_len_eq, updateKey_key, NoDupKeyId_updateKey_p, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countKeyState_app_add, countKeyState_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countKeyState_findKey_fle, updateKey_yw, updateKey_findKey_fs, updateKey_findKey_fo, updateKey_NoDupKeyId_yk, findKey_pk, NoDupKeyId_tail_sq, NoDupKeyId_dropLast_sq]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
