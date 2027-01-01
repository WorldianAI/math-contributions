/-
  AutoPrize (autoprize.org), problem linux-drivers-regulator-volt-window-ref-fsm
  Accepted 2026-12-31, proof id 59729, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findConsumer_mem (k : Nat) (l : List RegConsumer) (e : RegConsumer) (h : findConsumer k l = some e) : e ∈ l ∧ e.cid = k := by
  induction l <;> first | grind [findConsumer] | grind (splits := 20) [findConsumer, Option.isSome]
theorem findConsumer_none (k : Nat) (l : List RegConsumer) (h : findConsumer k l = none) : ∀ e ∈ l, e.cid ≠ k := by
  induction l <;> first | grind [findConsumer] | grind (splits := 20) [findConsumer, Option.isSome]
theorem findConsumer_isNone (k : Nat) (l : List RegConsumer) (h : (findConsumer k l).isSome = false) : findConsumer k l = none := by
  induction l <;> first | grind [findConsumer, Option.isSome] | grind (splits := 20) [findConsumer, Option.isSome, Option.isSome]
theorem countEnabled_findConsumer_le (k : Nat) (l : List RegConsumer) (e : RegConsumer) (h : findConsumer k l = some e) : ((if e.enabled then 1 else 0)) ≤ countEnabled l := by
  induction l <;> first | grind [findConsumer, countEnabled] | grind (splits := 20) [findConsumer, countEnabled, Option.isSome]
theorem removeConsumerList_mem (k : Nat) (l : List RegConsumer) (x : RegConsumer) (h : x ∈ removeConsumerList k l) : x ∈ l := by
  induction l <;> first | grind [removeConsumerList] | grind (splits := 20) [removeConsumerList, Option.isSome]
theorem countEnabled_append (l m : List RegConsumer) : countEnabled (l ++ m) = countEnabled l + countEnabled m := by
  induction l <;> first | grind [countEnabled] | grind (splits := 20) [countEnabled, Option.isSome]
theorem updateConsumerVolt_len_le (cid lo hi : Nat) (l : List RegConsumer) : (updateConsumerVolt cid lo hi l).length ≤ l.length := by
  induction l <;> first | grind [updateConsumerVolt] | grind (splits := 20) [updateConsumerVolt, Option.isSome]
theorem updateConsumerVolt_len_eq (cid lo hi : Nat) (l : List RegConsumer) : (updateConsumerVolt cid lo hi l).length = l.length := by
  induction l <;> first | grind [updateConsumerVolt] | grind (splits := 20) [updateConsumerVolt, Option.isSome]
theorem countEnabled_updateConsumerVolt_eq (cid lo hi : Nat) (l : List RegConsumer) : countEnabled (updateConsumerVolt cid lo hi l) = countEnabled l := by
  induction l <;> first | grind [updateConsumerVolt, countEnabled] | grind (splits := 20) [updateConsumerVolt, countEnabled, Option.isSome]
theorem countEnabled_updateConsumerVolt_le (cid lo hi : Nat) (l : List RegConsumer) : countEnabled (updateConsumerVolt cid lo hi l) ≤ countEnabled l := by
  induction l <;> first | grind [updateConsumerVolt, countEnabled] | grind (splits := 20) [updateConsumerVolt, countEnabled, Option.isSome]
theorem setConsumerEnabled_len_le (cid : Nat) (en : Bool) (l : List RegConsumer) : (setConsumerEnabled cid en l).length ≤ l.length := by
  induction l <;> first | grind [setConsumerEnabled] | grind (splits := 20) [setConsumerEnabled, Option.isSome]
theorem setConsumerEnabled_len_eq (cid : Nat) (en : Bool) (l : List RegConsumer) : (setConsumerEnabled cid en l).length = l.length := by
  induction l <;> first | grind [setConsumerEnabled] | grind (splits := 20) [setConsumerEnabled, Option.isSome]
theorem findConsumer_gs (cid : Nat) (l : List RegConsumer) (x : RegConsumer) (h : findConsumer cid l = some x) : x ∈ l ∧ (x.cid == cid) := by
  induction l <;> first | grind [findConsumer] | grind (splits := 20) [findConsumer, Option.isSome]
theorem findConsumer_gn (cid : Nat) (l : List RegConsumer) (h : findConsumer cid l = none) : ∀ x ∈ l, ¬(x.cid == cid) := by
  induction l <;> first | grind [findConsumer] | grind (splits := 20) [findConsumer, Option.isSome]
theorem removeConsumerList_gm (cid : Nat) (l : List RegConsumer) (x : RegConsumer) (h : x ∈ removeConsumerList cid l) : x ∈ l := by
  induction l <;> first | grind [removeConsumerList] | grind (splits := 20) [removeConsumerList, Option.isSome]
theorem removeConsumerList_gi (cid : Nat) (l : List RegConsumer) (x : RegConsumer) : x ∈ removeConsumerList cid l ↔ x ∈ l ∧ ¬(x.cid == cid) := by
  induction l <;> first | grind [removeConsumerList] | grind (splits := 20) [removeConsumerList, Option.isSome]
theorem AllConsumersValid_gp (hwLo hwHi cur : Nat) (l : List RegConsumer) : AllConsumersValid hwLo hwHi cur l ↔ ∀ x ∈ l, (0 < x.cid ∧ hwLo ≤ x.minUv ∧ x.minUv ≤ cur ∧ cur ≤ x.maxUv ∧ x.maxUv ≤ hwHi) := by
  induction l <;> first | grind [AllConsumersValid] | grind (splits := 20) [AllConsumersValid, Option.isSome]
theorem countEnabled_app_add  (l m : List RegConsumer) : countEnabled  (l ++ m) = countEnabled  l + countEnabled  m := by
  induction l <;> first | grind [countEnabled] | grind (splits := 20) [countEnabled, Option.isSome]
theorem UniqueConsumers_n_hh (l : List RegConsumer) : (UniqueConsumers l) ↔ (l.map (·.cid)).Nodup := by
  induction l with
  | nil => simp [UniqueConsumers]
  | cons a0 t ih => simp only [UniqueConsumers, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem UniqueConsumers_ap_id (a : RegConsumer) (l : List RegConsumer) (h : UniqueConsumers l) (h2 : ∀ x ∈ l, x.cid ≠ a.cid) : UniqueConsumers (l ++ [a]) := by
  rw [UniqueConsumers_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateConsumerVolt_cid_s_hh (cid lo hi : Nat) (l : List RegConsumer) : ((updateConsumerVolt cid lo hi l).map (·.cid)).Sublist (l.map (·.cid)) := by
  induction l with
  | nil => simp [updateConsumerVolt]
  | cons a0 t ih =>
    simp only [updateConsumerVolt, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem UniqueConsumers_updateConsumerVolt_id (cid lo hi : Nat) (l : List RegConsumer) (h : UniqueConsumers l) : UniqueConsumers (updateConsumerVolt cid lo hi l) := by
  rw [UniqueConsumers_n_hh] at h ⊢; exact h.sublist (updateConsumerVolt_cid_s_hh cid lo hi l)
theorem setConsumerEnabled_cid_s_hh (cid : Nat) (en : Bool) (l : List RegConsumer) : ((setConsumerEnabled cid en l).map (·.cid)).Sublist (l.map (·.cid)) := by
  induction l with
  | nil => simp [setConsumerEnabled]
  | cons a0 t ih =>
    simp only [setConsumerEnabled, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem UniqueConsumers_setConsumerEnabled_id (cid : Nat) (en : Bool) (l : List RegConsumer) (h : UniqueConsumers l) : UniqueConsumers (setConsumerEnabled cid en l) := by
  rw [UniqueConsumers_n_hh] at h ⊢; exact h.sublist (setConsumerEnabled_cid_s_hh cid en l)
theorem removeConsumerList_cid_s_hh (cid : Nat) (l : List RegConsumer) : ((removeConsumerList cid l).map (·.cid)).Sublist (l.map (·.cid)) := by
  induction l with
  | nil => simp [removeConsumerList]
  | cons a0 t ih =>
    simp only [removeConsumerList, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem UniqueConsumers_removeConsumerList_id (cid : Nat) (l : List RegConsumer) (h : UniqueConsumers l) : UniqueConsumers (removeConsumerList cid l) := by
  rw [UniqueConsumers_n_hh] at h ⊢; exact h.sublist (removeConsumerList_cid_s_hh cid l)
theorem countEnabled_findConsumer_fle  (k0 : Nat) (l0 : List RegConsumer) (e0 : RegConsumer) (h : findConsumer k0 l0 = some e0) : (if e0.enabled then 1 else 0) ≤ countEnabled l0 := by
  induction l0 with
  | nil => simp [findConsumer] at h
  | cons a0 t0 ih =>
    simp only [findConsumer] at h; split at h
    · cases h; simp only [countEnabled]; omega
    · have := ih h; simp only [countEnabled]; omega
theorem av (lo hi c : Nat) (l : List RegConsumer) : AllConsumersValid lo hi c l ↔ ∀ x ∈ l, 0 < x.cid ∧ lo ≤ x.minUv ∧ x.minUv ≤ c ∧ c ≤ x.maxUv ∧ x.maxUv ≤ hi := by
  induction l with
  | nil => simp [AllConsumersValid]
  | cons a t ih => simp only [AllConsumersValid, ih, List.forall_mem_cons, and_assoc]
theorem um (k a b : Nat) (l : List RegConsumer) (x : RegConsumer) (h : x ∈ updateConsumerVolt k a b l) : ∃ y ∈ l, y.cid = x.cid ∧ ((x.minUv = y.minUv ∧ x.maxUv = y.maxUv) ∨ (x.minUv = a ∧ x.maxUv = b)) := by
  induction l with
  | nil => simp [updateConsumerVolt] at h
  | cons c t ih =>
    simp only [updateConsumerVolt] at h; split at h <;> rcases List.mem_cons.1 h with h | h
    · exact ⟨c, by simp, by rw [h], by rw [h]; exact Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨x, by simp [h], rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨c, by simp, by rw [h], by rw [h]; exact Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨y, h1, h2⟩ := ih h; exact ⟨y, by simp [h1], h2⟩
theorem em (k : Nat) (b : Bool) (l : List RegConsumer) (x : RegConsumer) (h : x ∈ setConsumerEnabled k b l) : ∃ y ∈ l, y.cid = x.cid ∧ x.minUv = y.minUv ∧ x.maxUv = y.maxUv := by
  induction l with
  | nil => simp [setConsumerEnabled] at h
  | cons c t ih =>
    simp only [setConsumerEnabled] at h; split at h <;> rcases List.mem_cons.1 h with h | h
    · exact ⟨c, by simp, by rw [h], by rw [h], by rw [h]⟩
    · exact ⟨x, by simp [h], rfl, rfl, rfl⟩
    · exact ⟨c, by simp, by rw [h], by rw [h], by rw [h]⟩
    · obtain ⟨y, h1, h2⟩ := ih h; exact ⟨y, by simp [h1], h2⟩
theorem rs (k : Nat) (l : List RegConsumer) : ∀ x ∈ removeConsumerList k l, x ∈ l := by
  induction l with
  | nil => simp [removeConsumerList]
  | cons a t ih => intro x hx; simp only [removeConsumerList] at hx; split at hx <;> grind
theorem mb (b : Nat) (l : List RegConsumer) : b ≤ maxMinUv b l ∧ ∀ x ∈ l, x.minUv ≤ maxMinUv b l := by
  induction l with
  | nil => simp [maxMinUv]
  | cons a t ih =>
    simp only [maxMinUv]; refine ⟨by omega, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with h | h
    · rw [h]; omega
    · have := ih.2 x h; omega
theorem mh (b : Nat) (l : List RegConsumer) : minMaxUv b l ≤ b ∧ ∀ x ∈ l, minMaxUv b l ≤ x.maxUv := by
  induction l with
  | nil => simp [minMaxUv]
  | cons a t ih =>
    simp only [minMaxUv]; refine ⟨by omega, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with h | h
    · rw [h]; omega
    · have := ih.2 x h; omega
theorem sv (lo hi c k a b : Nat) (l : List RegConsumer) (h : AllConsumersValid lo hi c l) (h1 : (decide (lo ≤ a) && decide (a ≤ b) && decide (b ≤ hi)) = true) (h2 : maxMinUv lo (updateConsumerVolt k a b l) ≤ minMaxUv hi (updateConsumerVolt k a b l)) : AllConsumersValid lo hi (maxMinUv lo (updateConsumerVolt k a b l)) (updateConsumerVolt k a b l) := by
  rw [av] at *; simp at h1; intro x hx
  have p := (mb lo _).2 x hx; have q := (mh hi _).2 x hx
  obtain ⟨y, g1, g2, g3⟩ := um _ _ _ _ _ hx; have r := h y g1; omega
theorem s1 (lo hi k a b : Nat) (l : List RegConsumer) (h2 : maxMinUv lo (updateConsumerVolt k a b l) ≤ minMaxUv hi (updateConsumerVolt k a b l)) : lo ≤ maxMinUv lo (updateConsumerVolt k a b l) ∧ maxMinUv lo (updateConsumerVolt k a b l) ≤ hi := by
  have := (mb lo (updateConsumerVolt k a b l)).1; have := (mh hi (updateConsumerVolt k a b l)).1; omega
theorem ev (lo hi c k : Nat) (b : Bool) (l : List RegConsumer) (h : AllConsumersValid lo hi c l) : AllConsumersValid lo hi c (setConsumerEnabled k b l) := by
  rw [av] at *; intro x hx; obtain ⟨y, g1, g2, g3⟩ := em _ _ _ _ hx; have r := h y g1; omega
theorem rv (lo hi c k : Nat) (l : List RegConsumer) (h : AllConsumersValid lo hi c l) : AllConsumersValid lo hi c (removeConsumerList k l) := by
  rw [av] at *; exact fun x hx => h x (rs _ _ x hx)
theorem ut (k a b : Nat) (l : List RegConsumer) : countEnabled (updateConsumerVolt k a b l) = countEnabled l ∧ (updateConsumerVolt k a b l).length = l.length := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons c t ih => obtain ⟨i, j⟩ := ih; simp only [updateConsumerVolt]; split <;> simp [countEnabled, i, j]
theorem en (k : Nat) (b : Bool) (l : List RegConsumer) (e : RegConsumer) (h : findConsumer k l = some e) : countEnabled (setConsumerEnabled k b l) + (if e.enabled then 1 else 0) = countEnabled l + (if b then 1 else 0) := by
  induction l with
  | nil => simp [findConsumer] at h
  | cons a t ih =>
    simp only [findConsumer] at h; simp only [setConsumerEnabled]; split at h
    · rename_i c; cases h; simp only [c, if_true, countEnabled]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, countEnabled]; omega
theorem e1 (k : Nat) (l : List RegConsumer) (e : RegConsumer) (h : findConsumer k l = some e) (he : (!e.enabled) = true) : countEnabled (setConsumerEnabled k true l) = countEnabled l + 1 := by
  have := en k true l e h; simp at he; simpa [he] using this
theorem e2 (k : Nat) (l : List RegConsumer) (e : RegConsumer) (h : findConsumer k l = some e) (he : e.enabled = true) : countEnabled (setConsumerEnabled k false l) + 1 = countEnabled l := by
  have := en k false l e h; simpa [he] using this
theorem el (k : Nat) (b : Bool) (l : List RegConsumer) : (setConsumerEnabled k b l).length = l.length := by
  induction l with
  | nil => rfl
  | cons c t ih => simp only [setConsumerEnabled]; split <;> simp [ih]
theorem rz (k : Nat) (l : List RegConsumer) (h : ∀ x ∈ l, x.cid ≠ k) : removeConsumerList k l = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [removeConsumerList]; rw [if_neg (by have := h a (by simp); simpa using this), ih (fun x hx => h x (by simp [hx]))]
theorem rc (k : Nat) (l : List RegConsumer) (e : RegConsumer) (h : UniqueConsumers l) (hf : findConsumer k l = some e) (he : (!e.enabled) = true) : (removeConsumerList k l).length + 1 = l.length ∧ countEnabled (removeConsumerList k l) = countEnabled l := by
  induction l with
  | nil => simp [findConsumer] at hf
  | cons a t ih =>
    simp only [findConsumer] at hf; simp only [removeConsumerList]; split at hf
    · rename_i c; cases hf; simp only [c, if_true]; simp at c he
      rw [rz _ _ (fun x hx => by have := h.1 x hx; omega)]; simp [countEnabled, he]
    · rename_i c; have := ih h.2 hf; simp only [c, Bool.false_eq_true, if_false, List.length_cons, countEnabled]; omega
--nohint av
--nohint um
--nohint em
--nohint rs
--nohint mb
--nohint mh
--nohint en
--nohint rz
--stepalt exact (s1 _ _ _ _ _ _ (by assumption)).1
--stepalt exact (s1 _ _ _ _ _ _ (by assumption)).2
--nohint s1

theorem step_ok (s : RegulatorState) (op : RegulatorOp) (h : ValidRegulator s) : ValidRegulator (stepRegulator s op) := by
  simp only [ValidRegulator] at h
  cases op <;> (try simp only [stepRegulator]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRegulator]); (repeat' apply And.intro) <;> first | omega | (exact (s1 _ _ _ _ _ _ (by assumption)).1) | (exact (s1 _ _ _ _ _ _ (by assumption)).2) | grind [ValidRegulator, findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc] | grind (splits := 20) [ValidRegulator, Option.isSome, findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidRegulator, findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc]) | ((skip) <;> grind [ValidRegulator, Option.isSome, findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc]) | (simp_all [Option.isSome]; grind [findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc]) | grind (splits := 25) (ematch := 10) [ValidRegulator, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc]))
theorem run_ok (ops : List RegulatorOp) : ∀ s, ValidRegulator s → ValidRegulator (runRegulator s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (hwLo hwHi : Nat) : ValidRegulator (initRegulator hwLo hwHi) := by
  first | (simp [ValidRegulator, initRegulator, findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc]; done) | grind [ValidRegulator, initRegulator, findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc] | (simp [ValidRegulator, initRegulator, findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc]; omega)
theorem reach_ok (hwLo hwHi : Nat) (ops : List RegulatorOp) : ValidRegulator (runRegulator (initRegulator hwLo hwHi) ops) := run_ok ops _ (init_ok hwLo hwHi)
grind_pattern reach_ok => runRegulator (initRegulator hwLo hwHi) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRegulator, initRegulator, findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc]; done) | grind [ValidRegulator, initRegulator, findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc] | (simp [ValidRegulator, initRegulator, findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRegulator]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRegulator]) <;> (repeat' split) <;> first | rfl | grind [findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRegulator]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRegulator]) <;> (repeat' split) <;> first | rfl | grind [findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRegulator]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRegulator]) <;> (repeat' split) <;> first | rfl | grind [findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRegulator]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRegulator]) <;> (repeat' split) <;> first | rfl | grind [findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRegulator]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRegulator]) <;> (repeat' split) <;> first | rfl | grind [findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRegulator]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRegulator]) <;> (repeat' split) <;> first | rfl | grind [findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRegulator]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRegulator]) <;> (repeat' split) <;> first | rfl | grind [findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRegulator]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRegulator]) <;> (repeat' split) <;> first | rfl | grind [findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc]))
  · grind [ValidRegulator, stepRegulator, findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc]
  · grind [ValidRegulator, stepRegulator, findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc]
  · grind [ValidRegulator, stepRegulator, findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc]
  · (simp_all [findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, initRegulator, stepRegulator, runRegulator, ValidRegulator, regulatorWitnessTrace, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc]; done)
  · (simp_all [findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, initRegulator, stepRegulator, runRegulator, ValidRegulator, regulatorWitnessTrace, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc]; done)
  · (simp_all [findConsumer, updateConsumerVolt, setConsumerEnabled, removeConsumerList, maxMinUv, minMaxUv, countEnabled, AllConsumersValid, UniqueConsumers, initRegulator, stepRegulator, runRegulator, ValidRegulator, regulatorWitnessTrace, findConsumer_mem, findConsumer_none, findConsumer_isNone, countEnabled_findConsumer_le, removeConsumerList_mem, countEnabled_append, updateConsumerVolt_len_le, updateConsumerVolt_len_eq, countEnabled_updateConsumerVolt_eq, countEnabled_updateConsumerVolt_le, setConsumerEnabled_len_le, setConsumerEnabled_len_eq, findConsumer_gs, findConsumer_gn, removeConsumerList_gm, removeConsumerList_gi, AllConsumersValid_gp, countEnabled_app_add, UniqueConsumers_ap_id, UniqueConsumers_updateConsumerVolt_id, UniqueConsumers_setConsumerEnabled_id, UniqueConsumers_removeConsumerList_id, countEnabled_findConsumer_fle, sv, ev, rv, ut, e1, e2, el, rc]; done)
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
