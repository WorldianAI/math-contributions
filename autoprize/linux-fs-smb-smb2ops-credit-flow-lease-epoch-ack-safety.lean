/-
  AutoPrize (autoprize.org), problem linux-fs-smb-smb2ops-credit-flow-lease-epoch-ack-safety
  Accepted 2026-12-31, proof id 59991, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findReq_mem (k : Nat) (l : List InFlightReq) (e : InFlightReq) (h : findReq k l = some e) : e ∈ l ∧ e.mid = k := by
  induction l <;> first | grind [findReq] | grind (splits := 20) [findReq, Option.isSome]
theorem findReq_none (k : Nat) (l : List InFlightReq) (h : findReq k l = none) : ∀ e ∈ l, e.mid ≠ k := by
  induction l <;> first | grind [findReq] | grind (splits := 20) [findReq, Option.isSome]
theorem findReq_isNone (k : Nat) (l : List InFlightReq) (h : (findReq k l).isSome = false) : findReq k l = none := by
  induction l <;> first | grind [findReq, Option.isSome] | grind (splits := 20) [findReq, Option.isSome, Option.isSome]
theorem findReq_uniq (l : List InFlightReq) (e : InFlightReq) (hn : NoDupReqs l) (h : e ∈ l) : findReq e.mid l = some e := by
  induction l <;> first | grind [findReq, NoDupReqs] | grind (splits := 20) [findReq, NoDupReqs, Option.isSome]
theorem sumInFlight_findReq_le (k : Nat) (l : List InFlightReq) (e : InFlightReq) (h : findReq k l = some e) : (e.charge) ≤ sumInFlight l := by
  induction l <;> first | grind [findReq, sumInFlight] | grind (splits := 20) [findReq, sumInFlight, Option.isSome]
theorem sumInFlight_removeReq (k : Nat) (l : List InFlightReq) (e : InFlightReq) (h : findReq k l = some e) : sumInFlight (removeReq k l) + (e.charge) = sumInFlight l := by
  induction l <;> first | grind [findReq, removeReq, sumInFlight] | grind (splits := 20) [findReq, removeReq, sumInFlight, Option.isSome]
theorem removeReq_len (k : Nat) (l : List InFlightReq) (e : InFlightReq) (h : findReq k l = some e) : (removeReq k l).length + 1 = l.length := by
  induction l <;> first | grind [findReq, removeReq] | grind (splits := 20) [findReq, removeReq, Option.isSome]
theorem findLease_mem (k : Nat) (l : List SmbLease) (e : SmbLease) (h : findLease k l = some e) : e ∈ l ∧ e.leaseKey = k := by
  induction l <;> first | grind [findLease] | grind (splits := 20) [findLease, Option.isSome]
theorem findLease_none (k : Nat) (l : List SmbLease) (h : findLease k l = none) : ∀ e ∈ l, e.leaseKey ≠ k := by
  induction l <;> first | grind [findLease] | grind (splits := 20) [findLease, Option.isSome]
theorem findLease_isNone (k : Nat) (l : List SmbLease) (h : (findLease k l).isSome = false) : findLease k l = none := by
  induction l <;> first | grind [findLease, Option.isSome] | grind (splits := 20) [findLease, Option.isSome, Option.isSome]
theorem findLease_uniq (l : List SmbLease) (e : SmbLease) (hn : NoDupLeases l) (h : e ∈ l) : findLease e.leaseKey l = some e := by
  induction l <;> first | grind [findLease, NoDupLeases] | grind (splits := 20) [findLease, NoDupLeases, Option.isSome]
theorem updLease_mem (k : Nat) (fn : SmbLease → SmbLease) (l : List SmbLease) (x : SmbLease) (h : x ∈ updLease k fn l) : x ∈ l ∨ ∃ e, findLease k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findLease, updLease] | grind (splits := 20) [findLease, updLease, Option.isSome]
theorem updLease_same (k : Nat) (fn : SmbLease → SmbLease) (l : List SmbLease) (hf : ∀ e, (fn e).leaseKey = e.leaseKey) : findLease k (updLease k fn l) = (findLease k l).map fn := by
  induction l <;> first | grind [findLease, updLease] | grind (splits := 20) [findLease, updLease, Option.isSome]
theorem updLease_other (k j : Nat) (fn : SmbLease → SmbLease) (l : List SmbLease) (hf : ∀ e, (fn e).leaseKey = e.leaseKey) (h : j ≠ k) : findLease j (updLease k fn l) = findLease j l := by
  induction l <;> first | grind [findLease, updLease] | grind (splits := 20) [findLease, updLease, Option.isSome]
theorem updLease_memk (k : Nat) (fn : SmbLease → SmbLease) (l : List SmbLease) (x : SmbLease) (hf : ∀ e, (fn e).leaseKey = e.leaseKey) (hn : NoDupLeases l) (h : x ∈ updLease k fn l) : (x ∈ l ∧ x.leaseKey ≠ k) ∨ ∃ e, findLease k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findLease, updLease, NoDupLeases, updLease_mem, findLease_mem] | grind (splits := 20) [findLease, updLease, NoDupLeases, updLease_mem, findLease_mem, Option.isSome]
theorem updLease_length (k : Nat) (fn : SmbLease → SmbLease) (l : List SmbLease) : (updLease k fn l).length = l.length := by
  induction l <;> first | grind [updLease] | grind (splits := 20) [updLease, Option.isSome]
theorem NoDupLeases_updLease (k : Nat) (fn : SmbLease → SmbLease) (l : List SmbLease) (hf : ∀ e, (fn e).leaseKey = e.leaseKey) (h : NoDupLeases l) : NoDupLeases (updLease k fn l) := by
  induction l <;> first | grind [updLease, NoDupLeases, findLease_mem, updLease_mem] | grind (splits := 20) [updLease, NoDupLeases, findLease_mem, updLease_mem, Option.isSome]
theorem removeReq_mem (k : Nat) (l : List InFlightReq) (x : InFlightReq) (h : x ∈ removeReq k l) : x ∈ l := by
  induction l <;> first | grind [removeReq] | grind (splits := 20) [removeReq, Option.isSome]
theorem NoDupReqs_removeReq (k : Nat) (l : List InFlightReq) (h : NoDupReqs l) : NoDupReqs (removeReq k l) := by
  induction l <;> first | grind [removeReq, NoDupReqs, removeReq_mem] | grind (splits := 20) [removeReq, NoDupReqs, removeReq_mem, Option.isSome]
theorem removeReq_ne (k : Nat) (l : List InFlightReq) (x : InFlightReq) (hn : NoDupReqs l) (h : x ∈ removeReq k l) : x.mid ≠ k := by
  induction l <;> first | grind [removeReq, NoDupReqs, removeReq_mem] | grind (splits := 20) [removeReq, NoDupReqs, removeReq_mem, Option.isSome]
theorem sumInFlight_append (l m : List InFlightReq) : sumInFlight (l ++ m) = sumInFlight l + sumInFlight m := by
  induction l <;> first | grind [sumInFlight] | grind (splits := 20) [sumInFlight, Option.isSome]
theorem NoDupReqs_append (l : List InFlightReq) (a : InFlightReq) (h : NoDupReqs l) (h2 : ∀ x ∈ l, x.mid ≠ a.mid) : NoDupReqs (l ++ [a]) := by
  induction l <;> first | grind [NoDupReqs] | grind (splits := 20) [NoDupReqs, Option.isSome]
theorem NoDupLeases_append (l : List SmbLease) (a : SmbLease) (h : NoDupLeases l) (h2 : ∀ x ∈ l, x.leaseKey ≠ a.leaseKey) : NoDupLeases (l ++ [a]) := by
  induction l <;> first | grind [NoDupLeases] | grind (splits := 20) [NoDupLeases, Option.isSome]
theorem NoDupReqs_cat_mid (l m : List InFlightReq) : NoDupReqs (l ++ m) ↔ NoDupReqs l ∧ NoDupReqs m ∧ ∀ x ∈ l, ∀ y ∈ m, x.mid ≠ y.mid := by
  induction l <;> first | grind [NoDupReqs] | grind (splits := 20) [NoDupReqs, Option.isSome]
theorem NoDupLeases_cat_leaseKey (l m : List SmbLease) : NoDupLeases (l ++ m) ↔ NoDupLeases l ∧ NoDupLeases m ∧ ∀ x ∈ l, ∀ y ∈ m, x.leaseKey ≠ y.leaseKey := by
  induction l <;> first | grind [NoDupLeases] | grind (splits := 20) [NoDupLeases, Option.isSome]
theorem findReq_gs (mid : Nat) (l : List InFlightReq) (x : InFlightReq) (h : findReq mid l = some x) : x ∈ l ∧ (x.mid == mid) := by
  induction l <;> first | grind [findReq] | grind (splits := 20) [findReq, Option.isSome]
theorem findReq_gn (mid : Nat) (l : List InFlightReq) (h : findReq mid l = none) : ∀ x ∈ l, ¬(x.mid == mid) := by
  induction l <;> first | grind [findReq] | grind (splits := 20) [findReq, Option.isSome]
theorem removeReq_gm (mid : Nat) (l : List InFlightReq) (x : InFlightReq) (h : x ∈ removeReq mid l) : x ∈ l := by
  induction l <;> first | grind [removeReq] | grind (splits := 20) [removeReq, Option.isSome]
theorem removeReq_gk (mid : Nat) (l : List InFlightReq) (x : InFlightReq) (h : x ∈ l) (hc : ¬(x.mid == mid)) : x ∈ removeReq mid l := by
  induction l <;> first | grind [removeReq] | grind (splits := 20) [removeReq, Option.isSome]
theorem removeReq_findReq_gl (mid : Nat) (l : List InFlightReq) (h : (findReq mid l).isSome = true) : (removeReq mid l).length + 1 = l.length := by
  induction l <;> first | grind [removeReq, findReq, Option.isSome] | grind (splits := 20) [removeReq, findReq, Option.isSome, Option.isSome]
theorem findLease_gs (key : Nat) (l : List SmbLease) (x : SmbLease) (h : findLease key l = some x) : x ∈ l ∧ (x.leaseKey == key) := by
  induction l <;> first | grind [findLease] | grind (splits := 20) [findLease, Option.isSome]
theorem findLease_gn (key : Nat) (l : List SmbLease) (h : findLease key l = none) : ∀ x ∈ l, ¬(x.leaseKey == key) := by
  induction l <;> first | grind [findLease] | grind (splits := 20) [findLease, Option.isSome]
theorem sumInFlight_app_add  (l m : List InFlightReq) : sumInFlight  (l ++ m) = sumInFlight  l + sumInFlight  m := by
  induction l <;> first | grind [sumInFlight] | grind (splits := 20) [sumInFlight, Option.isSome]
theorem removeReq_idn (k : Nat) (l : List InFlightReq) (h : ∀ e ∈ l, e.mid ≠ k) : removeReq k l = l := by
  induction l <;> first | grind [removeReq] | grind (splits := 20) [removeReq, Option.isSome]
theorem removeReq_findReq_l (k : Nat) (l : List InFlightReq) (e : InFlightReq) (h : NoDupReqs l) (h2 : findReq k l = some e) : (removeReq k l).length + 1 = l.length := by
  induction l <;> first | grind [NoDupReqs, removeReq, findReq, removeReq_idn] | grind (splits := 20) [NoDupReqs, removeReq, findReq, removeReq_idn, Option.isSome]
theorem NoDupReqs_n_hh (l : List InFlightReq) : (NoDupReqs l) ↔ (l.map (·.mid)).Nodup := by
  induction l with
  | nil => simp [NoDupReqs]
  | cons a0 t ih => simp only [NoDupReqs, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupLeases_n_hh (l : List SmbLease) : (NoDupLeases l) ↔ (l.map (·.leaseKey)).Nodup := by
  induction l with
  | nil => simp [NoDupLeases]
  | cons a0 t ih => simp only [NoDupLeases, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupReqs_ap_id (a : InFlightReq) (l : List InFlightReq) (h : NoDupReqs l) (h2 : ∀ x ∈ l, x.mid ≠ a.mid) : NoDupReqs (l ++ [a]) := by
  rw [NoDupReqs_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeReq_mid_s_hh (mid : Nat) (l : List InFlightReq) : ((removeReq mid l).map (·.mid)).Sublist (l.map (·.mid)) := by
  induction l with
  | nil => simp [removeReq]
  | cons a0 t ih =>
    simp only [removeReq, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupReqs_removeReq_id (mid : Nat) (l : List InFlightReq) (h : NoDupReqs l) : NoDupReqs (removeReq mid l) := by
  rw [NoDupReqs_n_hh] at h ⊢; exact h.sublist (removeReq_mid_s_hh mid l)
theorem NoDupLeases_ap_id (a : SmbLease) (l : List SmbLease) (h : NoDupLeases l) (h2 : ∀ x ∈ l, x.leaseKey ≠ a.leaseKey) : NoDupLeases (l ++ [a]) := by
  rw [NoDupLeases_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updLease_leaseKey_s_hh (key : Nat) (fn : SmbLease → SmbLease) (l : List SmbLease) (hf_fn : ∀ x, (fn x).leaseKey = x.leaseKey) : ((updLease key fn l).map (·.leaseKey)).Sublist (l.map (·.leaseKey)) := by
  induction l with
  | nil => simp [updLease]
  | cons a0 t ih =>
    simp only [updLease, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupLeases_updLease_id (key : Nat) (fn : SmbLease → SmbLease) (l : List SmbLease) (hf_fn : ∀ x, (fn x).leaseKey = x.leaseKey) (h : NoDupLeases l) : NoDupLeases (updLease key fn l) := by
  rw [NoDupLeases_n_hh] at h ⊢; exact h.sublist (updLease_leaseKey_s_hh key fn l hf_fn)
theorem sumInFlight_findReq_fle  (k0 : Nat) (l0 : List InFlightReq) (e0 : InFlightReq) (h : findReq k0 l0 = some e0) : e0.charge ≤ sumInFlight l0 := by
  induction l0 with
  | nil => simp [findReq] at h
  | cons a0 t0 ih =>
    simp only [findReq] at h; split at h
    · cases h; simp only [sumInFlight]; omega
    · have := ih h; simp only [sumInFlight]; omega
theorem sumInFlight_removeReq_frm  (k0 : Nat) (l0 : List InFlightReq) (e0 : InFlightReq) (h : findReq k0 l0 = some e0) : sumInFlight (removeReq k0 l0) + e0.charge = sumInFlight l0 := by
  induction l0 with
  | nil => simp [findReq] at h
  | cons a0 t0 ih =>
    simp only [findReq] at h; simp only [removeReq]; split at h
    · rename_i c; cases h; simp only [c, if_true, sumInFlight]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, sumInFlight]; omega
--auto
theorem foz (j k : Nat) (f : SmbLease → SmbLease) (hf : ∀ x, (f x).leaseKey = x.leaseKey) (l : List SmbLease) (h : j ≠ k) : findLease j (updLease k f l) = findLease j l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updLease]; split
                   · rename_i c; simp only [beq_iff_eq] at c; have z : ¬ (a.leaseKey == j) = true := by simp only [beq_iff_eq]; exact fun z => h (z.symm.trans c)
                     simp only [findLease, hf, if_neg z]
                   · simp only [findLease, ih]
theorem fqz (k : Nat) (f : SmbLease → SmbLease) (hf : ∀ x, (f x).leaseKey = x.leaseKey) (l : List SmbLease) (e : SmbLease) (h : findLease k l = some e) : findLease k (updLease k f l) = some (f e) := by
  induction l with
  | nil => simp [findLease] at h
  | cons a t ih => simp only [findLease] at h; simp only [updLease]; split at h
                   · rename_i c; rw [if_pos c]; have h := Option.some.inj h; subst h; simp only [findLease, hf, if_pos c]
                   · rename_i c; rw [if_neg c]; simp only [findLease, if_neg c]; exact ih h
--nohint foz
--nohint fqz

theorem fmz (k : Nat) (l : List SmbLease) (v : SmbLease) (h : findLease k l = some v) : v ∈ l ∧ v.leaseKey = k := by
  induction l with
  | nil => simp [findLease] at h
  | cons a t ih => simp only [findLease] at h; split at h
                   · rename_i c; cases h; exact ⟨by simp, by simpa using c⟩
                   · have := ih h; exact ⟨by simp [this.1], this.2⟩
--nohint fmz

def Rz (v w : SmbLease) : Prop := v.epoch ≤ w.epoch
theorem evz (s : Smb2State) (op : Smb2Op) (k : Nat) (v : SmbLease) (hv : ValidSmb2 s) (h : findLease k s.leases = some v) : ∃ w, findLease k (stepSmb2 s op).leases = some w ∧ Rz v w := by
  have hm := fmz _ _ _ h
  have rf : Rz v v := by simp [Rz]
  have U : ∀ (j : Nat) (f : SmbLease → SmbLease), (∀ x, (f x).leaseKey = x.leaseKey) → (j = k → Rz v (f v)) → ∃ w, findLease k (updLease j f s.leases) = some w ∧ Rz v w := by
    intro j f hf hr; by_cases e : j = k
    · subst e; exact ⟨_, fqz _ f hf _ _ h, hr rfl⟩
    · exact ⟨v, (foz _ _ _ hf _ (fun z => e z.symm)).trans h, rf⟩
  have hw := hv
  simp only [ValidSmb2] at hw
  cases op <;> simp only [stepSmb2] <;> (repeat' split) <;> first | exact ⟨v, h, rf⟩ | (refine U _ _ (by intro _; rfl) ?_; intro e; subst e; simp only [Rz]; first | omega | (simp_all; done) | (simp_all; omega) | grind) | (refine ⟨v, ?_, rf⟩; grind [findLease])
--nohint Rz
--nohint evz

theorem step_ok (s : Smb2State) (op : Smb2Op) (h : ValidSmb2 s) : ValidSmb2 (stepSmb2 s op) := by
  have hv0 := h
  simp only [ValidSmb2] at h
  cases op <;> (try simp only [stepSmb2]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSmb2]); (repeat' apply And.intro) <;> first | omega | grind [ValidSmb2, leaseSubB, findReq, removeReq, sumInFlight, findLease, updLease, NoDupReqs, NoDupLeases, leaseRWH, leaseR, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, sumInFlight_findReq_le, sumInFlight_removeReq, removeReq_len, findLease_mem, findLease_none, findLease_isNone, findLease_uniq, updLease_mem, updLease_same, updLease_other, updLease_memk, updLease_length, NoDupLeases_updLease, removeReq_mem, NoDupReqs_removeReq, removeReq_ne, sumInFlight_append, NoDupReqs_append, NoDupLeases_append, NoDupReqs_cat_mid, NoDupLeases_cat_leaseKey, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, findLease_gs, findLease_gn, sumInFlight_app_add, removeReq_idn, removeReq_findReq_l, NoDupReqs_ap_id, NoDupReqs_removeReq_id, NoDupLeases_ap_id, NoDupLeases_updLease_id, sumInFlight_findReq_fle, sumInFlight_removeReq_frm] | ((try have q0 := sumInFlight_findReq_fle (h := by assumption) ..); first | omega | grind [ValidSmb2, leaseSubB, findReq, removeReq, sumInFlight, findLease, updLease, NoDupReqs, NoDupLeases, leaseRWH, leaseR, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, sumInFlight_findReq_le, sumInFlight_removeReq, removeReq_len, findLease_mem, findLease_none, findLease_isNone, findLease_uniq, updLease_mem, updLease_same, updLease_other, updLease_memk, updLease_length, NoDupLeases_updLease, removeReq_mem, NoDupReqs_removeReq, removeReq_ne, sumInFlight_append, NoDupReqs_append, NoDupLeases_append, NoDupReqs_cat_mid, NoDupLeases_cat_leaseKey, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, findLease_gs, findLease_gn, sumInFlight_app_add, removeReq_idn, removeReq_findReq_l, NoDupReqs_ap_id, NoDupReqs_removeReq_id, NoDupLeases_ap_id, NoDupLeases_updLease_id, sumInFlight_findReq_fle, sumInFlight_removeReq_frm]) | grind (splits := 20) [ValidSmb2, Option.isSome, leaseSubB, findReq, removeReq, sumInFlight, findLease, updLease, NoDupReqs, NoDupLeases, leaseRWH, leaseR, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, sumInFlight_findReq_le, sumInFlight_removeReq, removeReq_len, findLease_mem, findLease_none, findLease_isNone, findLease_uniq, updLease_mem, updLease_same, updLease_other, updLease_memk, updLease_length, NoDupLeases_updLease, removeReq_mem, NoDupReqs_removeReq, removeReq_ne, sumInFlight_append, NoDupReqs_append, NoDupLeases_append, NoDupReqs_cat_mid, NoDupLeases_cat_leaseKey, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, findLease_gs, findLease_gn, sumInFlight_app_add, removeReq_idn, removeReq_findReq_l, NoDupReqs_ap_id, NoDupReqs_removeReq_id, NoDupLeases_ap_id, NoDupLeases_updLease_id, sumInFlight_findReq_fle, sumInFlight_removeReq_frm] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidSmb2, leaseSubB, findReq, removeReq, sumInFlight, findLease, updLease, NoDupReqs, NoDupLeases, leaseRWH, leaseR, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, sumInFlight_findReq_le, sumInFlight_removeReq, removeReq_len, findLease_mem, findLease_none, findLease_isNone, findLease_uniq, updLease_mem, updLease_same, updLease_other, updLease_memk, updLease_length, NoDupLeases_updLease, removeReq_mem, NoDupReqs_removeReq, removeReq_ne, sumInFlight_append, NoDupReqs_append, NoDupLeases_append, NoDupReqs_cat_mid, NoDupLeases_cat_leaseKey, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, findLease_gs, findLease_gn, sumInFlight_app_add, removeReq_idn, removeReq_findReq_l, NoDupReqs_ap_id, NoDupReqs_removeReq_id, NoDupLeases_ap_id, NoDupLeases_updLease_id, sumInFlight_findReq_fle, sumInFlight_removeReq_frm]) | ((skip) <;> grind [ValidSmb2, Option.isSome, leaseSubB, findReq, removeReq, sumInFlight, findLease, updLease, NoDupReqs, NoDupLeases, leaseRWH, leaseR, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, sumInFlight_findReq_le, sumInFlight_removeReq, removeReq_len, findLease_mem, findLease_none, findLease_isNone, findLease_uniq, updLease_mem, updLease_same, updLease_other, updLease_memk, updLease_length, NoDupLeases_updLease, removeReq_mem, NoDupReqs_removeReq, removeReq_ne, sumInFlight_append, NoDupReqs_append, NoDupLeases_append, NoDupReqs_cat_mid, NoDupLeases_cat_leaseKey, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, findLease_gs, findLease_gn, sumInFlight_app_add, removeReq_idn, removeReq_findReq_l, NoDupReqs_ap_id, NoDupReqs_removeReq_id, NoDupLeases_ap_id, NoDupLeases_updLease_id, sumInFlight_findReq_fle, sumInFlight_removeReq_frm]) | (simp_all [Option.isSome]; grind [leaseSubB, findReq, removeReq, sumInFlight, findLease, updLease, NoDupReqs, NoDupLeases, leaseRWH, leaseR, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, sumInFlight_findReq_le, sumInFlight_removeReq, removeReq_len, findLease_mem, findLease_none, findLease_isNone, findLease_uniq, updLease_mem, updLease_same, updLease_other, updLease_memk, updLease_length, NoDupLeases_updLease, removeReq_mem, NoDupReqs_removeReq, removeReq_ne, sumInFlight_append, NoDupReqs_append, NoDupLeases_append, NoDupReqs_cat_mid, NoDupLeases_cat_leaseKey, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, findLease_gs, findLease_gn, sumInFlight_app_add, removeReq_idn, removeReq_findReq_l, NoDupReqs_ap_id, NoDupReqs_removeReq_id, NoDupLeases_ap_id, NoDupLeases_updLease_id, sumInFlight_findReq_fle, sumInFlight_removeReq_frm]) | grind (splits := 25) (ematch := 10) [ValidSmb2, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, leaseSubB, findReq, removeReq, sumInFlight, findLease, updLease, NoDupReqs, NoDupLeases, leaseRWH, leaseR, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, sumInFlight_findReq_le, sumInFlight_removeReq, removeReq_len, findLease_mem, findLease_none, findLease_isNone, findLease_uniq, updLease_mem, updLease_same, updLease_other, updLease_memk, updLease_length, NoDupLeases_updLease, removeReq_mem, NoDupReqs_removeReq, removeReq_ne, sumInFlight_append, NoDupReqs_append, NoDupLeases_append, NoDupReqs_cat_mid, NoDupLeases_cat_leaseKey, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, findLease_gs, findLease_gn, sumInFlight_app_add, removeReq_idn, removeReq_findReq_l, NoDupReqs_ap_id, NoDupReqs_removeReq_id, NoDupLeases_ap_id, NoDupLeases_updLease_id, sumInFlight_findReq_fle, sumInFlight_removeReq_frm]))
theorem run_ok (ops : List Smb2Op) : ∀ s, ValidSmb2 s → ValidSmb2 (runSmb2 s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

theorem evr (k : Nat) (ops : List Smb2Op) : ∀ (s : Smb2State) (v : SmbLease), ValidSmb2 s → findLease k s.leases = some v → ∃ w, findLease k (runSmb2 s ops).leases = some w ∧ Rz v w := by
  induction ops with
  | nil => intro s v _ h; exact ⟨v, h, by simp [Rz]⟩
  | cons o r ih => intro s v hv h; obtain ⟨w, a, b⟩ := evz s o k v hv h; obtain ⟨x, c, d⟩ := ih _ w (step_ok s o hv) a
                   refine ⟨x, c, ?_⟩; unfold Rz at b d ⊢; first | omega | (simp_all; done) | grind

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSmb2, initSmb2, leaseSubB, findReq, removeReq, sumInFlight, findLease, updLease, NoDupReqs, NoDupLeases, leaseRWH, leaseR, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, sumInFlight_findReq_le, sumInFlight_removeReq, removeReq_len, findLease_mem, findLease_none, findLease_isNone, findLease_uniq, updLease_mem, updLease_same, updLease_other, updLease_memk, updLease_length, NoDupLeases_updLease, removeReq_mem, NoDupReqs_removeReq, removeReq_ne, sumInFlight_append, NoDupReqs_append, NoDupLeases_append, NoDupReqs_cat_mid, NoDupLeases_cat_leaseKey, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, findLease_gs, findLease_gn, sumInFlight_app_add, removeReq_idn, removeReq_findReq_l, NoDupReqs_ap_id, NoDupReqs_removeReq_id, NoDupLeases_ap_id, NoDupLeases_updLease_id, sumInFlight_findReq_fle, sumInFlight_removeReq_frm]; done) | grind [ValidSmb2, initSmb2, leaseSubB, findReq, removeReq, sumInFlight, findLease, updLease, NoDupReqs, NoDupLeases, leaseRWH, leaseR, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, sumInFlight_findReq_le, sumInFlight_removeReq, removeReq_len, findLease_mem, findLease_none, findLease_isNone, findLease_uniq, updLease_mem, updLease_same, updLease_other, updLease_memk, updLease_length, NoDupLeases_updLease, removeReq_mem, NoDupReqs_removeReq, removeReq_ne, sumInFlight_append, NoDupReqs_append, NoDupLeases_append, NoDupReqs_cat_mid, NoDupLeases_cat_leaseKey, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, findLease_gs, findLease_gn, sumInFlight_app_add, removeReq_idn, removeReq_findReq_l, NoDupReqs_ap_id, NoDupReqs_removeReq_id, NoDupLeases_ap_id, NoDupLeases_updLease_id, sumInFlight_findReq_fle, sumInFlight_removeReq_frm] | (simp [ValidSmb2, initSmb2, leaseSubB, findReq, removeReq, sumInFlight, findLease, updLease, NoDupReqs, NoDupLeases, leaseRWH, leaseR, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, sumInFlight_findReq_le, sumInFlight_removeReq, removeReq_len, findLease_mem, findLease_none, findLease_isNone, findLease_uniq, updLease_mem, updLease_same, updLease_other, updLease_memk, updLease_length, NoDupLeases_updLease, removeReq_mem, NoDupReqs_removeReq, removeReq_ne, sumInFlight_append, NoDupReqs_append, NoDupLeases_append, NoDupReqs_cat_mid, NoDupLeases_cat_leaseKey, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, findLease_gs, findLease_gn, sumInFlight_app_add, removeReq_idn, removeReq_findReq_l, NoDupReqs_ap_id, NoDupReqs_removeReq_id, NoDupLeases_ap_id, NoDupLeases_updLease_id, sumInFlight_findReq_fle, sumInFlight_removeReq_frm]; omega))
  · grind [ValidSmb2, stepSmb2, leaseSubB, findReq, removeReq, sumInFlight, findLease, updLease, NoDupReqs, NoDupLeases, leaseRWH, leaseR, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, sumInFlight_findReq_le, sumInFlight_removeReq, removeReq_len, findLease_mem, findLease_none, findLease_isNone, findLease_uniq, updLease_mem, updLease_same, updLease_other, updLease_memk, updLease_length, NoDupLeases_updLease, removeReq_mem, NoDupReqs_removeReq, removeReq_ne, sumInFlight_append, NoDupReqs_append, NoDupLeases_append, NoDupReqs_cat_mid, NoDupLeases_cat_leaseKey, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, findLease_gs, findLease_gn, sumInFlight_app_add, removeReq_idn, removeReq_findReq_l, NoDupReqs_ap_id, NoDupReqs_removeReq_id, NoDupLeases_ap_id, NoDupLeases_updLease_id, sumInFlight_findReq_fle, sumInFlight_removeReq_frm]
  · grind [ValidSmb2, stepSmb2, leaseSubB, findReq, removeReq, sumInFlight, findLease, updLease, NoDupReqs, NoDupLeases, leaseRWH, leaseR, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, sumInFlight_findReq_le, sumInFlight_removeReq, removeReq_len, findLease_mem, findLease_none, findLease_isNone, findLease_uniq, updLease_mem, updLease_same, updLease_other, updLease_memk, updLease_length, NoDupLeases_updLease, removeReq_mem, NoDupReqs_removeReq, removeReq_ne, sumInFlight_append, NoDupReqs_append, NoDupLeases_append, NoDupReqs_cat_mid, NoDupLeases_cat_leaseKey, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, findLease_gs, findLease_gn, sumInFlight_app_add, removeReq_idn, removeReq_findReq_l, NoDupReqs_ap_id, NoDupReqs_removeReq_id, NoDupLeases_ap_id, NoDupLeases_updLease_id, sumInFlight_findReq_fle, sumInFlight_removeReq_frm]
  · grind [ValidSmb2, stepSmb2, leaseSubB, findReq, removeReq, sumInFlight, findLease, updLease, NoDupReqs, NoDupLeases, leaseRWH, leaseR, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, sumInFlight_findReq_le, sumInFlight_removeReq, removeReq_len, findLease_mem, findLease_none, findLease_isNone, findLease_uniq, updLease_mem, updLease_same, updLease_other, updLease_memk, updLease_length, NoDupLeases_updLease, removeReq_mem, NoDupReqs_removeReq, removeReq_ne, sumInFlight_append, NoDupReqs_append, NoDupLeases_append, NoDupReqs_cat_mid, NoDupLeases_cat_leaseKey, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, findLease_gs, findLease_gn, sumInFlight_app_add, removeReq_idn, removeReq_findReq_l, NoDupReqs_ap_id, NoDupReqs_removeReq_id, NoDupLeases_ap_id, NoDupLeases_updLease_id, sumInFlight_findReq_fle, sumInFlight_removeReq_frm]
  · rename_i s ops k v w h h1 h2
    obtain ⟨x, a, b⟩ := evr k ops s v h h1
    rw [h2] at a; cases a; exact b
  · (simp_all [leaseSubB, findReq, removeReq, sumInFlight, findLease, updLease, initSmb2, stepSmb2, runSmb2, NoDupReqs, NoDupLeases, ValidSmb2, leaseRWH, leaseR, smb2WitnessTrace, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, sumInFlight_findReq_le, sumInFlight_removeReq, removeReq_len, findLease_mem, findLease_none, findLease_isNone, findLease_uniq, updLease_mem, updLease_same, updLease_other, updLease_memk, updLease_length, NoDupLeases_updLease, removeReq_mem, NoDupReqs_removeReq, removeReq_ne, sumInFlight_append, NoDupReqs_append, NoDupLeases_append, NoDupReqs_cat_mid, NoDupLeases_cat_leaseKey, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, findLease_gs, findLease_gn, sumInFlight_app_add, removeReq_idn, removeReq_findReq_l, NoDupReqs_ap_id, NoDupReqs_removeReq_id, NoDupLeases_ap_id, NoDupLeases_updLease_id, sumInFlight_findReq_fle, sumInFlight_removeReq_frm]; done)
  · (simp_all [leaseSubB, findReq, removeReq, sumInFlight, findLease, updLease, initSmb2, stepSmb2, runSmb2, NoDupReqs, NoDupLeases, ValidSmb2, leaseRWH, leaseR, smb2WitnessTrace, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, sumInFlight_findReq_le, sumInFlight_removeReq, removeReq_len, findLease_mem, findLease_none, findLease_isNone, findLease_uniq, updLease_mem, updLease_same, updLease_other, updLease_memk, updLease_length, NoDupLeases_updLease, removeReq_mem, NoDupReqs_removeReq, removeReq_ne, sumInFlight_append, NoDupReqs_append, NoDupLeases_append, NoDupReqs_cat_mid, NoDupLeases_cat_leaseKey, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, findLease_gs, findLease_gn, sumInFlight_app_add, removeReq_idn, removeReq_findReq_l, NoDupReqs_ap_id, NoDupReqs_removeReq_id, NoDupLeases_ap_id, NoDupLeases_updLease_id, sumInFlight_findReq_fle, sumInFlight_removeReq_frm]; done)
  · grind [ValidSmb2, stepSmb2, leaseSubB, findReq, removeReq, sumInFlight, findLease, updLease, NoDupReqs, NoDupLeases, leaseRWH, leaseR, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, sumInFlight_findReq_le, sumInFlight_removeReq, removeReq_len, findLease_mem, findLease_none, findLease_isNone, findLease_uniq, updLease_mem, updLease_same, updLease_other, updLease_memk, updLease_length, NoDupLeases_updLease, removeReq_mem, NoDupReqs_removeReq, removeReq_ne, sumInFlight_append, NoDupReqs_append, NoDupLeases_append, NoDupReqs_cat_mid, NoDupLeases_cat_leaseKey, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, findLease_gs, findLease_gn, sumInFlight_app_add, removeReq_idn, removeReq_findReq_l, NoDupReqs_ap_id, NoDupReqs_removeReq_id, NoDupLeases_ap_id, NoDupLeases_updLease_id, sumInFlight_findReq_fle, sumInFlight_removeReq_frm]
  · grind [ValidSmb2, stepSmb2, leaseSubB, findReq, removeReq, sumInFlight, findLease, updLease, NoDupReqs, NoDupLeases, leaseRWH, leaseR, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, sumInFlight_findReq_le, sumInFlight_removeReq, removeReq_len, findLease_mem, findLease_none, findLease_isNone, findLease_uniq, updLease_mem, updLease_same, updLease_other, updLease_memk, updLease_length, NoDupLeases_updLease, removeReq_mem, NoDupReqs_removeReq, removeReq_ne, sumInFlight_append, NoDupReqs_append, NoDupLeases_append, NoDupReqs_cat_mid, NoDupLeases_cat_leaseKey, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, findLease_gs, findLease_gn, sumInFlight_app_add, removeReq_idn, removeReq_findReq_l, NoDupReqs_ap_id, NoDupReqs_removeReq_id, NoDupLeases_ap_id, NoDupLeases_updLease_id, sumInFlight_findReq_fle, sumInFlight_removeReq_frm]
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
