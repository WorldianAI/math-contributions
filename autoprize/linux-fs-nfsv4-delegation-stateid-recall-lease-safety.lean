/-
  AutoPrize (autoprize.org), problem linux-fs-nfsv4-delegation-stateid-recall-lease-safety
  Accepted 2026-12-31, proof id 59989, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findDeleg_mem (k : Nat) (l : List Delegation) (e : Delegation) (h : findDeleg k l = some e) : e ∈ l ∧ e.delegId = k := by
  induction l <;> first | grind [findDeleg] | grind (splits := 20) [findDeleg, Option.isSome]
theorem findDeleg_none (k : Nat) (l : List Delegation) (h : findDeleg k l = none) : ∀ e ∈ l, e.delegId ≠ k := by
  induction l <;> first | grind [findDeleg] | grind (splits := 20) [findDeleg, Option.isSome]
theorem findDeleg_isNone (k : Nat) (l : List Delegation) (h : (findDeleg k l).isSome = false) : findDeleg k l = none := by
  induction l <;> first | grind [findDeleg, Option.isSome] | grind (splits := 20) [findDeleg, Option.isSome, Option.isSome]
theorem findDeleg_uniq (l : List Delegation) (e : Delegation) (hn : NoDupDelegs l) (h : e ∈ l) : findDeleg e.delegId l = some e := by
  induction l <;> first | grind [findDeleg, NoDupDelegs] | grind (splits := 20) [findDeleg, NoDupDelegs, Option.isSome]
theorem updDeleg_mem (k : Nat) (fn : Delegation → Delegation) (l : List Delegation) (x : Delegation) (h : x ∈ updDeleg k fn l) : x ∈ l ∨ ∃ e, findDeleg k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findDeleg, updDeleg] | grind (splits := 20) [findDeleg, updDeleg, Option.isSome]
theorem updDeleg_same (k : Nat) (fn : Delegation → Delegation) (l : List Delegation) (hf : ∀ e, (fn e).delegId = e.delegId) : findDeleg k (updDeleg k fn l) = (findDeleg k l).map fn := by
  induction l <;> first | grind [findDeleg, updDeleg] | grind (splits := 20) [findDeleg, updDeleg, Option.isSome]
theorem updDeleg_other (k j : Nat) (fn : Delegation → Delegation) (l : List Delegation) (hf : ∀ e, (fn e).delegId = e.delegId) (h : j ≠ k) : findDeleg j (updDeleg k fn l) = findDeleg j l := by
  induction l <;> first | grind [findDeleg, updDeleg] | grind (splits := 20) [findDeleg, updDeleg, Option.isSome]
theorem updDeleg_memk (k : Nat) (fn : Delegation → Delegation) (l : List Delegation) (x : Delegation) (hf : ∀ e, (fn e).delegId = e.delegId) (hn : NoDupDelegs l) (h : x ∈ updDeleg k fn l) : (x ∈ l ∧ x.delegId ≠ k) ∨ ∃ e, findDeleg k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findDeleg, updDeleg, NoDupDelegs, updDeleg_mem, findDeleg_mem] | grind (splits := 20) [findDeleg, updDeleg, NoDupDelegs, updDeleg_mem, findDeleg_mem, Option.isSome]
theorem updDeleg_length (k : Nat) (fn : Delegation → Delegation) (l : List Delegation) : (updDeleg k fn l).length = l.length := by
  induction l <;> first | grind [updDeleg] | grind (splits := 20) [updDeleg, Option.isSome]
theorem NoDupDelegs_updDeleg (k : Nat) (fn : Delegation → Delegation) (l : List Delegation) (hf : ∀ e, (fn e).delegId = e.delegId) (h : NoDupDelegs l) : NoDupDelegs (updDeleg k fn l) := by
  induction l <;> first | grind [updDeleg, NoDupDelegs, findDeleg_mem, updDeleg_mem] | grind (splits := 20) [updDeleg, NoDupDelegs, findDeleg_mem, updDeleg_mem, Option.isSome]
theorem NoDupDelegs_append (l : List Delegation) (a : Delegation) (h : NoDupDelegs l) (h2 : ∀ x ∈ l, x.delegId ≠ a.delegId) : NoDupDelegs (l ++ [a]) := by
  induction l <;> first | grind [NoDupDelegs] | grind (splits := 20) [NoDupDelegs, Option.isSome]
theorem NoDupDelegs_cat_delegId (l m : List Delegation) : NoDupDelegs (l ++ m) ↔ NoDupDelegs l ∧ NoDupDelegs m ∧ ∀ x ∈ l, ∀ y ∈ m, x.delegId ≠ y.delegId := by
  induction l <;> first | grind [NoDupDelegs] | grind (splits := 20) [NoDupDelegs, Option.isSome]
theorem findDeleg_gs (did : Nat) (l : List Delegation) (x : Delegation) (h : findDeleg did l = some x) : x ∈ l ∧ (x.delegId == did) := by
  induction l <;> first | grind [findDeleg] | grind (splits := 20) [findDeleg, Option.isSome]
theorem findDeleg_gn (did : Nat) (l : List Delegation) (h : findDeleg did l = none) : ∀ x ∈ l, ¬(x.delegId == did) := by
  induction l <;> first | grind [findDeleg] | grind (splits := 20) [findDeleg, Option.isSome]
theorem hasConflict_gx (fileId : Nat) (kind : DelegKind) (l : List Delegation) : hasConflict fileId kind l = true ↔ ∃ x ∈ l, ((x.fileId == fileId && isLiveState x.state && (kind == .dWrite || x.kind == .dWrite))) := by
  induction l <;> first | grind [hasConflict] | grind (splits := 20) [hasConflict, Option.isSome]
theorem hasConflict_app_or (fileId : Nat) (kind : DelegKind) (l m : List Delegation) : hasConflict fileId kind (l ++ m) = (hasConflict fileId kind l || hasConflict fileId kind m) := by
  induction l <;> first | grind [hasConflict] | grind (splits := 20) [hasConflict, Option.isSome]
theorem countDelegState_app_add (st : DelegState) (l m : List Delegation) : countDelegState st (l ++ m) = countDelegState st l + countDelegState st m := by
  induction l <;> first | grind [countDelegState] | grind (splits := 20) [countDelegState, Option.isSome]
theorem countDelegState_updDeleg (st : DelegState) (k : Nat) (fn : Delegation → Delegation) (l : List Delegation) (e : Delegation) (h : findDeleg k l = some e) : countDelegState st (updDeleg k fn l) + ((if e.state == st then 1 else 0)) = countDelegState st l + ((if (fn e).state == st then 1 else 0)) := by
  induction l <;> first | grind [findDeleg, updDeleg, countDelegState] | grind (splits := 20) [findDeleg, updDeleg, countDelegState, Option.isSome]
theorem countDelegState_findDeleg_ge (st : DelegState) (k : Nat) (l : List Delegation) (e : Delegation) (h : findDeleg k l = some e) : ((if e.state == st then 1 else 0)) ≤ countDelegState st l := by
  induction l <;> first | grind [findDeleg, countDelegState] | grind (splits := 20) [findDeleg, countDelegState, Option.isSome]
theorem NoDupDelegs_n_hh (l : List Delegation) : (NoDupDelegs l) ↔ (l.map (·.delegId)).Nodup := by
  induction l with
  | nil => simp [NoDupDelegs]
  | cons a0 t ih => simp only [NoDupDelegs, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupDelegs_ap_id (a : Delegation) (l : List Delegation) (h : NoDupDelegs l) (h2 : ∀ x ∈ l, x.delegId ≠ a.delegId) : NoDupDelegs (l ++ [a]) := by
  rw [NoDupDelegs_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updDeleg_delegId_s_hh (did : Nat) (fn : Delegation → Delegation) (l : List Delegation) (hf_fn : ∀ x, (fn x).delegId = x.delegId) : ((updDeleg did fn l).map (·.delegId)).Sublist (l.map (·.delegId)) := by
  induction l with
  | nil => simp [updDeleg]
  | cons a0 t ih =>
    simp only [updDeleg, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupDelegs_updDeleg_id (did : Nat) (fn : Delegation → Delegation) (l : List Delegation) (hf_fn : ∀ x, (fn x).delegId = x.delegId) (h : NoDupDelegs l) : NoDupDelegs (updDeleg did fn l) := by
  rw [NoDupDelegs_n_hh] at h ⊢; exact h.sublist (updDeleg_delegId_s_hh did fn l hf_fn)
theorem countDelegState_findDeleg_fle (st : DelegState) (k0 : Nat) (l0 : List Delegation) (e0 : Delegation) (h : findDeleg k0 l0 = some e0) : (if e0.state == st then 1 else 0) ≤ countDelegState st l0 := by
  induction l0 with
  | nil => simp [findDeleg] at h
  | cons a0 t0 ih =>
    simp only [findDeleg] at h; split at h
    · cases h; simp only [countDelegState]; omega
    · have := ih h; simp only [countDelegState]; omega
--auto
theorem foz (j k : Nat) (f : Delegation → Delegation) (hf : ∀ x, (f x).delegId = x.delegId) (l : List Delegation) (h : j ≠ k) : findDeleg j (updDeleg k f l) = findDeleg j l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updDeleg]; split
                   · rename_i c; simp only [beq_iff_eq] at c; have z : ¬ (a.delegId == j) = true := by simp only [beq_iff_eq]; exact fun z => h (z.symm.trans c)
                     simp only [findDeleg, hf, if_neg z]
                   · simp only [findDeleg, ih]
theorem fqz (k : Nat) (f : Delegation → Delegation) (hf : ∀ x, (f x).delegId = x.delegId) (l : List Delegation) (e : Delegation) (h : findDeleg k l = some e) : findDeleg k (updDeleg k f l) = some (f e) := by
  induction l with
  | nil => simp [findDeleg] at h
  | cons a t ih => simp only [findDeleg] at h; simp only [updDeleg]; split at h
                   · rename_i c; rw [if_pos c]; have h := Option.some.inj h; subst h; simp only [findDeleg, hf, if_pos c]
                   · rename_i c; rw [if_neg c]; simp only [findDeleg, if_neg c]; exact ih h
--nohint foz
--nohint fqz

theorem fmz (k : Nat) (l : List Delegation) (v : Delegation) (h : findDeleg k l = some v) : v ∈ l ∧ v.delegId = k := by
  induction l with
  | nil => simp [findDeleg] at h
  | cons a t ih => simp only [findDeleg] at h; split at h
                   · rename_i c; cases h; exact ⟨by simp, by simpa using c⟩
                   · have := ih h; exact ⟨by simp [this.1], this.2⟩
--nohint fmz

def Rz (v w : Delegation) : Prop := v.seqid ≤ w.seqid
theorem evz (s : NfsDelegState) (op : NfsDelegOp) (k : Nat) (v : Delegation) (hv : ValidNfsDeleg s) (h : findDeleg k s.delegs = some v) : ∃ w, findDeleg k (stepNfsDeleg s op).delegs = some w ∧ Rz v w := by
  have hm := fmz _ _ _ h
  have rf : Rz v v := by simp [Rz]
  have U : ∀ (j : Nat) (f : Delegation → Delegation), (∀ x, (f x).delegId = x.delegId) → (j = k → Rz v (f v)) → ∃ w, findDeleg k (updDeleg j f s.delegs) = some w ∧ Rz v w := by
    intro j f hf hr; by_cases e : j = k
    · subst e; exact ⟨_, fqz _ f hf _ _ h, hr rfl⟩
    · exact ⟨v, (foz _ _ _ hf _ (fun z => e z.symm)).trans h, rf⟩
  have hw := hv
  simp only [ValidNfsDeleg] at hw
  cases op <;> simp only [stepNfsDeleg] <;> (repeat' split) <;> first | exact ⟨v, h, rf⟩ | (refine U _ _ (by intro _; rfl) ?_; intro e; subst e; simp only [Rz]; first | omega | (simp_all; done) | (simp_all; omega) | grind) | (refine ⟨v, ?_, rf⟩; grind [findDeleg])
--nohint Rz
--nohint evz

def Moz (s t : NfsDelegState) : Prop := s.now ≤ t.now
theorem msz (s : NfsDelegState) (op : NfsDelegOp) : Moz s (stepNfsDeleg s op) := by
  cases op <;> simp only [stepNfsDeleg] <;> (repeat' split) <;> simp [Moz] <;> omega
theorem mrz (ops : List NfsDelegOp) : ∀ s, Moz s (runNfsDeleg s ops) := by
  induction ops with
  | nil => intro s; simp [runNfsDeleg, Moz]
  | cons o r ih => intro s; have a := msz s o; have b := ih (stepNfsDeleg s o); simp only [runNfsDeleg]; unfold Moz at a b ⊢; omega
--nohint Moz
--nohint msz
--nohint mrz

theorem step_ok (s : NfsDelegState) (op : NfsDelegOp) (h : ValidNfsDeleg s) : ValidNfsDeleg (stepNfsDeleg s op) := by
  have hv0 := h
  simp only [ValidNfsDeleg] at h
  cases op <;> (try simp only [stepNfsDeleg]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidNfsDeleg]); (repeat' apply And.intro) <;> first | omega | grind [ValidNfsDeleg, isLiveState, findDeleg, updDeleg, hasConflict, countDelegState, NoDupDelegs, findDeleg_mem, findDeleg_none, findDeleg_isNone, findDeleg_uniq, updDeleg_mem, updDeleg_same, updDeleg_other, updDeleg_memk, updDeleg_length, NoDupDelegs_updDeleg, NoDupDelegs_append, NoDupDelegs_cat_delegId, findDeleg_gs, findDeleg_gn, hasConflict_gx, hasConflict_app_or, countDelegState_app_add, countDelegState_updDeleg, countDelegState_findDeleg_ge, NoDupDelegs_ap_id, NoDupDelegs_updDeleg_id, countDelegState_findDeleg_fle] | ((try have q0 := countDelegState_findDeleg_fle (h := by assumption) ..); first | omega | grind [ValidNfsDeleg, isLiveState, findDeleg, updDeleg, hasConflict, countDelegState, NoDupDelegs, findDeleg_mem, findDeleg_none, findDeleg_isNone, findDeleg_uniq, updDeleg_mem, updDeleg_same, updDeleg_other, updDeleg_memk, updDeleg_length, NoDupDelegs_updDeleg, NoDupDelegs_append, NoDupDelegs_cat_delegId, findDeleg_gs, findDeleg_gn, hasConflict_gx, hasConflict_app_or, countDelegState_app_add, countDelegState_updDeleg, countDelegState_findDeleg_ge, NoDupDelegs_ap_id, NoDupDelegs_updDeleg_id, countDelegState_findDeleg_fle]) | grind (splits := 20) [ValidNfsDeleg, Option.isSome, isLiveState, findDeleg, updDeleg, hasConflict, countDelegState, NoDupDelegs, findDeleg_mem, findDeleg_none, findDeleg_isNone, findDeleg_uniq, updDeleg_mem, updDeleg_same, updDeleg_other, updDeleg_memk, updDeleg_length, NoDupDelegs_updDeleg, NoDupDelegs_append, NoDupDelegs_cat_delegId, findDeleg_gs, findDeleg_gn, hasConflict_gx, hasConflict_app_or, countDelegState_app_add, countDelegState_updDeleg, countDelegState_findDeleg_ge, NoDupDelegs_ap_id, NoDupDelegs_updDeleg_id, countDelegState_findDeleg_fle, cases DelegKind, cases DelegState] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidNfsDeleg, isLiveState, findDeleg, updDeleg, hasConflict, countDelegState, NoDupDelegs, findDeleg_mem, findDeleg_none, findDeleg_isNone, findDeleg_uniq, updDeleg_mem, updDeleg_same, updDeleg_other, updDeleg_memk, updDeleg_length, NoDupDelegs_updDeleg, NoDupDelegs_append, NoDupDelegs_cat_delegId, findDeleg_gs, findDeleg_gn, hasConflict_gx, hasConflict_app_or, countDelegState_app_add, countDelegState_updDeleg, countDelegState_findDeleg_ge, NoDupDelegs_ap_id, NoDupDelegs_updDeleg_id, countDelegState_findDeleg_fle, cases DelegKind, cases DelegState]) | ((skip) <;> grind [ValidNfsDeleg, Option.isSome, isLiveState, findDeleg, updDeleg, hasConflict, countDelegState, NoDupDelegs, findDeleg_mem, findDeleg_none, findDeleg_isNone, findDeleg_uniq, updDeleg_mem, updDeleg_same, updDeleg_other, updDeleg_memk, updDeleg_length, NoDupDelegs_updDeleg, NoDupDelegs_append, NoDupDelegs_cat_delegId, findDeleg_gs, findDeleg_gn, hasConflict_gx, hasConflict_app_or, countDelegState_app_add, countDelegState_updDeleg, countDelegState_findDeleg_ge, NoDupDelegs_ap_id, NoDupDelegs_updDeleg_id, countDelegState_findDeleg_fle, cases DelegKind, cases DelegState]) | (simp_all [Option.isSome]; grind [isLiveState, findDeleg, updDeleg, hasConflict, countDelegState, NoDupDelegs, findDeleg_mem, findDeleg_none, findDeleg_isNone, findDeleg_uniq, updDeleg_mem, updDeleg_same, updDeleg_other, updDeleg_memk, updDeleg_length, NoDupDelegs_updDeleg, NoDupDelegs_append, NoDupDelegs_cat_delegId, findDeleg_gs, findDeleg_gn, hasConflict_gx, hasConflict_app_or, countDelegState_app_add, countDelegState_updDeleg, countDelegState_findDeleg_ge, NoDupDelegs_ap_id, NoDupDelegs_updDeleg_id, countDelegState_findDeleg_fle]) | grind (splits := 25) (ematch := 10) [ValidNfsDeleg, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, isLiveState, findDeleg, updDeleg, hasConflict, countDelegState, NoDupDelegs, findDeleg_mem, findDeleg_none, findDeleg_isNone, findDeleg_uniq, updDeleg_mem, updDeleg_same, updDeleg_other, updDeleg_memk, updDeleg_length, NoDupDelegs_updDeleg, NoDupDelegs_append, NoDupDelegs_cat_delegId, findDeleg_gs, findDeleg_gn, hasConflict_gx, hasConflict_app_or, countDelegState_app_add, countDelegState_updDeleg, countDelegState_findDeleg_ge, NoDupDelegs_ap_id, NoDupDelegs_updDeleg_id, countDelegState_findDeleg_fle, cases DelegKind, cases DelegState]))
theorem run_ok (ops : List NfsDelegOp) : ∀ s, ValidNfsDeleg s → ValidNfsDeleg (runNfsDeleg s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidNfsDeleg (initNfsDeleg ) := by
  first | (simp [ValidNfsDeleg, initNfsDeleg, isLiveState, findDeleg, updDeleg, hasConflict, countDelegState, NoDupDelegs, findDeleg_mem, findDeleg_none, findDeleg_isNone, findDeleg_uniq, updDeleg_mem, updDeleg_same, updDeleg_other, updDeleg_memk, updDeleg_length, NoDupDelegs_updDeleg, NoDupDelegs_append, NoDupDelegs_cat_delegId, findDeleg_gs, findDeleg_gn, hasConflict_gx, hasConflict_app_or, countDelegState_app_add, countDelegState_updDeleg, countDelegState_findDeleg_ge, NoDupDelegs_ap_id, NoDupDelegs_updDeleg_id, countDelegState_findDeleg_fle]; done) | grind [ValidNfsDeleg, initNfsDeleg, isLiveState, findDeleg, updDeleg, hasConflict, countDelegState, NoDupDelegs, findDeleg_mem, findDeleg_none, findDeleg_isNone, findDeleg_uniq, updDeleg_mem, updDeleg_same, updDeleg_other, updDeleg_memk, updDeleg_length, NoDupDelegs_updDeleg, NoDupDelegs_append, NoDupDelegs_cat_delegId, findDeleg_gs, findDeleg_gn, hasConflict_gx, hasConflict_app_or, countDelegState_app_add, countDelegState_updDeleg, countDelegState_findDeleg_ge, NoDupDelegs_ap_id, NoDupDelegs_updDeleg_id, countDelegState_findDeleg_fle] | (simp [ValidNfsDeleg, initNfsDeleg, isLiveState, findDeleg, updDeleg, hasConflict, countDelegState, NoDupDelegs, findDeleg_mem, findDeleg_none, findDeleg_isNone, findDeleg_uniq, updDeleg_mem, updDeleg_same, updDeleg_other, updDeleg_memk, updDeleg_length, NoDupDelegs_updDeleg, NoDupDelegs_append, NoDupDelegs_cat_delegId, findDeleg_gs, findDeleg_gn, hasConflict_gx, hasConflict_app_or, countDelegState_app_add, countDelegState_updDeleg, countDelegState_findDeleg_ge, NoDupDelegs_ap_id, NoDupDelegs_updDeleg_id, countDelegState_findDeleg_fle]; omega)
theorem reach_ok  (ops : List NfsDelegOp) : ValidNfsDeleg (runNfsDeleg (initNfsDeleg ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runNfsDeleg (initNfsDeleg ) ops

theorem evr (k : Nat) (ops : List NfsDelegOp) : ∀ (s : NfsDelegState) (v : Delegation), ValidNfsDeleg s → findDeleg k s.delegs = some v → ∃ w, findDeleg k (runNfsDeleg s ops).delegs = some w ∧ Rz v w := by
  induction ops with
  | nil => intro s v _ h; exact ⟨v, h, by simp [Rz]⟩
  | cons o r ih => intro s v hv h; obtain ⟨w, a, b⟩ := evz s o k v hv h; obtain ⟨x, c, d⟩ := ih _ w (step_ok s o hv) a
                   refine ⟨x, c, ?_⟩; unfold Rz at b d ⊢; first | omega | (simp_all; done) | grind

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidNfsDeleg, initNfsDeleg, isLiveState, findDeleg, updDeleg, hasConflict, countDelegState, NoDupDelegs, findDeleg_mem, findDeleg_none, findDeleg_isNone, findDeleg_uniq, updDeleg_mem, updDeleg_same, updDeleg_other, updDeleg_memk, updDeleg_length, NoDupDelegs_updDeleg, NoDupDelegs_append, NoDupDelegs_cat_delegId, findDeleg_gs, findDeleg_gn, hasConflict_gx, hasConflict_app_or, countDelegState_app_add, countDelegState_updDeleg, countDelegState_findDeleg_ge, NoDupDelegs_ap_id, NoDupDelegs_updDeleg_id, countDelegState_findDeleg_fle]; done) | grind [ValidNfsDeleg, initNfsDeleg, isLiveState, findDeleg, updDeleg, hasConflict, countDelegState, NoDupDelegs, findDeleg_mem, findDeleg_none, findDeleg_isNone, findDeleg_uniq, updDeleg_mem, updDeleg_same, updDeleg_other, updDeleg_memk, updDeleg_length, NoDupDelegs_updDeleg, NoDupDelegs_append, NoDupDelegs_cat_delegId, findDeleg_gs, findDeleg_gn, hasConflict_gx, hasConflict_app_or, countDelegState_app_add, countDelegState_updDeleg, countDelegState_findDeleg_ge, NoDupDelegs_ap_id, NoDupDelegs_updDeleg_id, countDelegState_findDeleg_fle] | (simp [ValidNfsDeleg, initNfsDeleg, isLiveState, findDeleg, updDeleg, hasConflict, countDelegState, NoDupDelegs, findDeleg_mem, findDeleg_none, findDeleg_isNone, findDeleg_uniq, updDeleg_mem, updDeleg_same, updDeleg_other, updDeleg_memk, updDeleg_length, NoDupDelegs_updDeleg, NoDupDelegs_append, NoDupDelegs_cat_delegId, findDeleg_gs, findDeleg_gn, hasConflict_gx, hasConflict_app_or, countDelegState_app_add, countDelegState_updDeleg, countDelegState_findDeleg_ge, NoDupDelegs_ap_id, NoDupDelegs_updDeleg_id, countDelegState_findDeleg_fle]; omega))
  · grind [ValidNfsDeleg, stepNfsDeleg, isLiveState, findDeleg, updDeleg, hasConflict, countDelegState, NoDupDelegs, findDeleg_mem, findDeleg_none, findDeleg_isNone, findDeleg_uniq, updDeleg_mem, updDeleg_same, updDeleg_other, updDeleg_memk, updDeleg_length, NoDupDelegs_updDeleg, NoDupDelegs_append, NoDupDelegs_cat_delegId, findDeleg_gs, findDeleg_gn, hasConflict_gx, hasConflict_app_or, countDelegState_app_add, countDelegState_updDeleg, countDelegState_findDeleg_ge, NoDupDelegs_ap_id, NoDupDelegs_updDeleg_id, countDelegState_findDeleg_fle]
  · grind [ValidNfsDeleg, stepNfsDeleg, isLiveState, findDeleg, updDeleg, hasConflict, countDelegState, NoDupDelegs, findDeleg_mem, findDeleg_none, findDeleg_isNone, findDeleg_uniq, updDeleg_mem, updDeleg_same, updDeleg_other, updDeleg_memk, updDeleg_length, NoDupDelegs_updDeleg, NoDupDelegs_append, NoDupDelegs_cat_delegId, findDeleg_gs, findDeleg_gn, hasConflict_gx, hasConflict_app_or, countDelegState_app_add, countDelegState_updDeleg, countDelegState_findDeleg_ge, NoDupDelegs_ap_id, NoDupDelegs_updDeleg_id, countDelegState_findDeleg_fle]
  · grind [ValidNfsDeleg, stepNfsDeleg, isLiveState, findDeleg, updDeleg, hasConflict, countDelegState, NoDupDelegs, findDeleg_mem, findDeleg_none, findDeleg_isNone, findDeleg_uniq, updDeleg_mem, updDeleg_same, updDeleg_other, updDeleg_memk, updDeleg_length, NoDupDelegs_updDeleg, NoDupDelegs_append, NoDupDelegs_cat_delegId, findDeleg_gs, findDeleg_gn, hasConflict_gx, hasConflict_app_or, countDelegState_app_add, countDelegState_updDeleg, countDelegState_findDeleg_ge, NoDupDelegs_ap_id, NoDupDelegs_updDeleg_id, countDelegState_findDeleg_fle]
  · grind [ValidNfsDeleg, stepNfsDeleg, isLiveState, findDeleg, updDeleg, hasConflict, countDelegState, NoDupDelegs, findDeleg_mem, findDeleg_none, findDeleg_isNone, findDeleg_uniq, updDeleg_mem, updDeleg_same, updDeleg_other, updDeleg_memk, updDeleg_length, NoDupDelegs_updDeleg, NoDupDelegs_append, NoDupDelegs_cat_delegId, findDeleg_gs, findDeleg_gn, hasConflict_gx, hasConflict_app_or, countDelegState_app_add, countDelegState_updDeleg, countDelegState_findDeleg_ge, NoDupDelegs_ap_id, NoDupDelegs_updDeleg_id, countDelegState_findDeleg_fle]
  · grind [ValidNfsDeleg, stepNfsDeleg, isLiveState, findDeleg, updDeleg, hasConflict, countDelegState, NoDupDelegs, findDeleg_mem, findDeleg_none, findDeleg_isNone, findDeleg_uniq, updDeleg_mem, updDeleg_same, updDeleg_other, updDeleg_memk, updDeleg_length, NoDupDelegs_updDeleg, NoDupDelegs_append, NoDupDelegs_cat_delegId, findDeleg_gs, findDeleg_gn, hasConflict_gx, hasConflict_app_or, countDelegState_app_add, countDelegState_updDeleg, countDelegState_findDeleg_ge, NoDupDelegs_ap_id, NoDupDelegs_updDeleg_id, countDelegState_findDeleg_fle]
  · rename_i s ops k v w h h1 h2
    exact mrz ops s
  · rename_i s ops k v w h h1 h2
    obtain ⟨x, a, b⟩ := evr k ops s v h h1
    rw [h2] at a; cases a; exact b
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
