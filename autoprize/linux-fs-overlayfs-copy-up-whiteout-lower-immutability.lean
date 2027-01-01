/-
  AutoPrize (autoprize.org), problem linux-fs-overlayfs-copy-up-whiteout-lower-immutability
  Accepted 2026-12-31, proof id 59990, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findOvl_mem (k : Nat) (l : List OvlEntry) (e : OvlEntry) (h : findOvl k l = some e) : e ∈ l ∧ e.entryId = k := by
  induction l <;> first | grind [findOvl] | grind (splits := 20) [findOvl, Option.isSome]
theorem findOvl_none (k : Nat) (l : List OvlEntry) (h : findOvl k l = none) : ∀ e ∈ l, e.entryId ≠ k := by
  induction l <;> first | grind [findOvl] | grind (splits := 20) [findOvl, Option.isSome]
theorem findOvl_isNone (k : Nat) (l : List OvlEntry) (h : (findOvl k l).isSome = false) : findOvl k l = none := by
  induction l <;> first | grind [findOvl, Option.isSome] | grind (splits := 20) [findOvl, Option.isSome, Option.isSome]
theorem findOvl_uniq (l : List OvlEntry) (e : OvlEntry) (hn : NoDupOvl l) (h : e ∈ l) : findOvl e.entryId l = some e := by
  induction l <;> first | grind [findOvl, NoDupOvl] | grind (splits := 20) [findOvl, NoDupOvl, Option.isSome]
theorem updOvl_mem (k : Nat) (fn : OvlEntry → OvlEntry) (l : List OvlEntry) (x : OvlEntry) (h : x ∈ updOvl k fn l) : x ∈ l ∨ ∃ e, findOvl k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findOvl, updOvl] | grind (splits := 20) [findOvl, updOvl, Option.isSome]
theorem updOvl_same (k : Nat) (fn : OvlEntry → OvlEntry) (l : List OvlEntry) (hf : ∀ e, (fn e).entryId = e.entryId) : findOvl k (updOvl k fn l) = (findOvl k l).map fn := by
  induction l <;> first | grind [findOvl, updOvl] | grind (splits := 20) [findOvl, updOvl, Option.isSome]
theorem updOvl_other (k j : Nat) (fn : OvlEntry → OvlEntry) (l : List OvlEntry) (hf : ∀ e, (fn e).entryId = e.entryId) (h : j ≠ k) : findOvl j (updOvl k fn l) = findOvl j l := by
  induction l <;> first | grind [findOvl, updOvl] | grind (splits := 20) [findOvl, updOvl, Option.isSome]
theorem updOvl_memk (k : Nat) (fn : OvlEntry → OvlEntry) (l : List OvlEntry) (x : OvlEntry) (hf : ∀ e, (fn e).entryId = e.entryId) (hn : NoDupOvl l) (h : x ∈ updOvl k fn l) : (x ∈ l ∧ x.entryId ≠ k) ∨ ∃ e, findOvl k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findOvl, updOvl, NoDupOvl, updOvl_mem, findOvl_mem] | grind (splits := 20) [findOvl, updOvl, NoDupOvl, updOvl_mem, findOvl_mem, Option.isSome]
theorem countUpperCopied_updOvl (k : Nat) (fn : OvlEntry → OvlEntry) (l : List OvlEntry) (e : OvlEntry) (h : findOvl k l = some e) : countUpperCopied (updOvl k fn l) + ((if isCopiedUp e.upper then 1 else 0)) = countUpperCopied l + ((if isCopiedUp (fn e).upper then 1 else 0)) := by
  induction l <;> first | grind [findOvl, updOvl, countUpperCopied] | grind (splits := 20) [findOvl, updOvl, countUpperCopied, Option.isSome]
theorem countWhiteouts_updOvl (k : Nat) (fn : OvlEntry → OvlEntry) (l : List OvlEntry) (e : OvlEntry) (h : findOvl k l = some e) : countWhiteouts (updOvl k fn l) + ((if e.upper == .whiteout then 1 else 0)) = countWhiteouts l + ((if (fn e).upper == .whiteout then 1 else 0)) := by
  induction l <;> first | grind [findOvl, updOvl, countWhiteouts] | grind (splits := 20) [findOvl, updOvl, countWhiteouts, Option.isSome]
theorem sumRwHandles_updOvl (k : Nat) (fn : OvlEntry → OvlEntry) (l : List OvlEntry) (e : OvlEntry) (h : findOvl k l = some e) : sumRwHandles (updOvl k fn l) + (e.rwHandles) = sumRwHandles l + ((fn e).rwHandles) := by
  induction l <;> first | grind [findOvl, updOvl, sumRwHandles] | grind (splits := 20) [findOvl, updOvl, sumRwHandles, Option.isSome]
theorem countUpperCopied_findOvl_le (k : Nat) (l : List OvlEntry) (e : OvlEntry) (h : findOvl k l = some e) : ((if isCopiedUp e.upper then 1 else 0)) ≤ countUpperCopied l := by
  induction l <;> first | grind [findOvl, countUpperCopied] | grind (splits := 20) [findOvl, countUpperCopied, Option.isSome]
theorem countWhiteouts_findOvl_le (k : Nat) (l : List OvlEntry) (e : OvlEntry) (h : findOvl k l = some e) : ((if e.upper == .whiteout then 1 else 0)) ≤ countWhiteouts l := by
  induction l <;> first | grind [findOvl, countWhiteouts] | grind (splits := 20) [findOvl, countWhiteouts, Option.isSome]
theorem sumRwHandles_findOvl_le (k : Nat) (l : List OvlEntry) (e : OvlEntry) (h : findOvl k l = some e) : (e.rwHandles) ≤ sumRwHandles l := by
  induction l <;> first | grind [findOvl, sumRwHandles] | grind (splits := 20) [findOvl, sumRwHandles, Option.isSome]
theorem updOvl_length (k : Nat) (fn : OvlEntry → OvlEntry) (l : List OvlEntry) : (updOvl k fn l).length = l.length := by
  induction l <;> first | grind [updOvl] | grind (splits := 20) [updOvl, Option.isSome]
theorem NoDupOvl_updOvl (k : Nat) (fn : OvlEntry → OvlEntry) (l : List OvlEntry) (hf : ∀ e, (fn e).entryId = e.entryId) (h : NoDupOvl l) : NoDupOvl (updOvl k fn l) := by
  induction l <;> first | grind [updOvl, NoDupOvl, findOvl_mem, updOvl_mem] | grind (splits := 20) [updOvl, NoDupOvl, findOvl_mem, updOvl_mem, Option.isSome]
theorem countUpperCopied_append (l m : List OvlEntry) : countUpperCopied (l ++ m) = countUpperCopied l + countUpperCopied m := by
  induction l <;> first | grind [countUpperCopied] | grind (splits := 20) [countUpperCopied, Option.isSome]
theorem countWhiteouts_append (l m : List OvlEntry) : countWhiteouts (l ++ m) = countWhiteouts l + countWhiteouts m := by
  induction l <;> first | grind [countWhiteouts] | grind (splits := 20) [countWhiteouts, Option.isSome]
theorem sumRwHandles_append (l m : List OvlEntry) : sumRwHandles (l ++ m) = sumRwHandles l + sumRwHandles m := by
  induction l <;> first | grind [sumRwHandles] | grind (splits := 20) [sumRwHandles, Option.isSome]
theorem NoDupOvl_append (l : List OvlEntry) (a : OvlEntry) (h : NoDupOvl l) (h2 : ∀ x ∈ l, x.entryId ≠ a.entryId) : NoDupOvl (l ++ [a]) := by
  induction l <;> first | grind [NoDupOvl] | grind (splits := 20) [NoDupOvl, Option.isSome]
theorem NoDupOvl_cat_entryId (l m : List OvlEntry) : NoDupOvl (l ++ m) ↔ NoDupOvl l ∧ NoDupOvl m ∧ ∀ x ∈ l, ∀ y ∈ m, x.entryId ≠ y.entryId := by
  induction l <;> first | grind [NoDupOvl] | grind (splits := 20) [NoDupOvl, Option.isSome]
theorem findOvl_gs (eid : Nat) (l : List OvlEntry) (x : OvlEntry) (h : findOvl eid l = some x) : x ∈ l ∧ (x.entryId == eid) := by
  induction l <;> first | grind [findOvl] | grind (splits := 20) [findOvl, Option.isSome]
theorem findOvl_gn (eid : Nat) (l : List OvlEntry) (h : findOvl eid l = none) : ∀ x ∈ l, ¬(x.entryId == eid) := by
  induction l <;> first | grind [findOvl] | grind (splits := 20) [findOvl, Option.isSome]
theorem countUpperCopied_app_add  (l m : List OvlEntry) : countUpperCopied  (l ++ m) = countUpperCopied  l + countUpperCopied  m := by
  induction l <;> first | grind [countUpperCopied] | grind (splits := 20) [countUpperCopied, Option.isSome]
theorem countWhiteouts_app_add  (l m : List OvlEntry) : countWhiteouts  (l ++ m) = countWhiteouts  l + countWhiteouts  m := by
  induction l <;> first | grind [countWhiteouts] | grind (splits := 20) [countWhiteouts, Option.isSome]
theorem sumRwHandles_app_add  (l m : List OvlEntry) : sumRwHandles  (l ++ m) = sumRwHandles  l + sumRwHandles  m := by
  induction l <;> first | grind [sumRwHandles] | grind (splits := 20) [sumRwHandles, Option.isSome]
theorem NoDupOvl_n_hh (l : List OvlEntry) : (NoDupOvl l) ↔ (l.map (·.entryId)).Nodup := by
  induction l with
  | nil => simp [NoDupOvl]
  | cons a0 t ih => simp only [NoDupOvl, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupOvl_ap_id (a : OvlEntry) (l : List OvlEntry) (h : NoDupOvl l) (h2 : ∀ x ∈ l, x.entryId ≠ a.entryId) : NoDupOvl (l ++ [a]) := by
  rw [NoDupOvl_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updOvl_entryId_s_hh (eid : Nat) (fn : OvlEntry → OvlEntry) (l : List OvlEntry) (hf_fn : ∀ x, (fn x).entryId = x.entryId) : ((updOvl eid fn l).map (·.entryId)).Sublist (l.map (·.entryId)) := by
  induction l with
  | nil => simp [updOvl]
  | cons a0 t ih =>
    simp only [updOvl, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupOvl_updOvl_id (eid : Nat) (fn : OvlEntry → OvlEntry) (l : List OvlEntry) (hf_fn : ∀ x, (fn x).entryId = x.entryId) (h : NoDupOvl l) : NoDupOvl (updOvl eid fn l) := by
  rw [NoDupOvl_n_hh] at h ⊢; exact h.sublist (updOvl_entryId_s_hh eid fn l hf_fn)
theorem countUpperCopied_findOvl_fle  (k0 : Nat) (l0 : List OvlEntry) (e0 : OvlEntry) (h : findOvl k0 l0 = some e0) : (if isCopiedUp e0.upper then 1 else 0) ≤ countUpperCopied l0 := by
  induction l0 with
  | nil => simp [findOvl] at h
  | cons a0 t0 ih =>
    simp only [findOvl] at h; split at h
    · cases h; simp only [countUpperCopied]; omega
    · have := ih h; simp only [countUpperCopied]; omega
theorem countWhiteouts_findOvl_fle  (k0 : Nat) (l0 : List OvlEntry) (e0 : OvlEntry) (h : findOvl k0 l0 = some e0) : (if e0.upper == .whiteout then 1 else 0) ≤ countWhiteouts l0 := by
  induction l0 with
  | nil => simp [findOvl] at h
  | cons a0 t0 ih =>
    simp only [findOvl] at h; split at h
    · cases h; simp only [countWhiteouts]; omega
    · have := ih h; simp only [countWhiteouts]; omega
theorem sumRwHandles_findOvl_fle  (k0 : Nat) (l0 : List OvlEntry) (e0 : OvlEntry) (h : findOvl k0 l0 = some e0) : e0.rwHandles ≤ sumRwHandles l0 := by
  induction l0 with
  | nil => simp [findOvl] at h
  | cons a0 t0 ih =>
    simp only [findOvl] at h; split at h
    · cases h; simp only [sumRwHandles]; omega
    · have := ih h; simp only [sumRwHandles]; omega
--auto
theorem foz (j k : Nat) (f : OvlEntry → OvlEntry) (hf : ∀ x, (f x).entryId = x.entryId) (l : List OvlEntry) (h : j ≠ k) : findOvl j (updOvl k f l) = findOvl j l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updOvl]; split
                   · rename_i c; simp only [beq_iff_eq] at c; have z : ¬ (a.entryId == j) = true := by simp only [beq_iff_eq]; exact fun z => h (z.symm.trans c)
                     simp only [findOvl, hf, if_neg z]
                   · simp only [findOvl, ih]
theorem fqz (k : Nat) (f : OvlEntry → OvlEntry) (hf : ∀ x, (f x).entryId = x.entryId) (l : List OvlEntry) (e : OvlEntry) (h : findOvl k l = some e) : findOvl k (updOvl k f l) = some (f e) := by
  induction l with
  | nil => simp [findOvl] at h
  | cons a t ih => simp only [findOvl] at h; simp only [updOvl]; split at h
                   · rename_i c; rw [if_pos c]; have h := Option.some.inj h; subst h; simp only [findOvl, hf, if_pos c]
                   · rename_i c; rw [if_neg c]; simp only [findOvl, if_neg c]; exact ih h
--nohint foz
--nohint fqz

theorem fmz (k : Nat) (l : List OvlEntry) (v : OvlEntry) (h : findOvl k l = some v) : v ∈ l ∧ v.entryId = k := by
  induction l with
  | nil => simp [findOvl] at h
  | cons a t ih => simp only [findOvl] at h; split at h
                   · rename_i c; cases h; exact ⟨by simp, by simpa using c⟩
                   · have := ih h; exact ⟨by simp [this.1], this.2⟩
--nohint fmz

def Rz (v w : OvlEntry) : Prop := w.lowerExists = v.lowerExists ∧ w.lowerData = v.lowerData
theorem evz (s : OvlState) (op : OvlOp) (k : Nat) (v : OvlEntry) (hv : ValidOvl s) (h : findOvl k s.entries = some v) : ∃ w, findOvl k (stepOvl s op).entries = some w ∧ Rz v w := by
  have hm := fmz _ _ _ h
  have rf : Rz v v := by simp [Rz]
  have U : ∀ (j : Nat) (f : OvlEntry → OvlEntry), (∀ x, (f x).entryId = x.entryId) → (j = k → Rz v (f v)) → ∃ w, findOvl k (updOvl j f s.entries) = some w ∧ Rz v w := by
    intro j f hf hr; by_cases e : j = k
    · subst e; exact ⟨_, fqz _ f hf _ _ h, hr rfl⟩
    · exact ⟨v, (foz _ _ _ hf _ (fun z => e z.symm)).trans h, rf⟩
  have hw := hv
  simp only [ValidOvl] at hw
  cases op <;> simp only [stepOvl] <;> (repeat' split) <;> first | exact ⟨v, h, rf⟩ | (refine U _ _ (by intro _; rfl) ?_; intro e; subst e; simp only [Rz]; first | omega | (simp_all; done) | (simp_all; omega) | grind) | (refine ⟨v, ?_, rf⟩; grind [findOvl])
--nohint Rz
--nohint evz

theorem step_ok (s : OvlState) (op : OvlOp) (h : ValidOvl s) : ValidOvl (stepOvl s op) := by
  have hv0 := h
  simp only [ValidOvl] at h
  cases op <;> (try simp only [stepOvl]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidOvl]); (repeat' apply And.intro) <;> first | omega | grind [ValidOvl, findOvl, updOvl, isCopiedUp, countUpperCopied, countWhiteouts, sumRwHandles, NoDupOvl, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, countUpperCopied_updOvl, countWhiteouts_updOvl, sumRwHandles_updOvl, countUpperCopied_findOvl_le, countWhiteouts_findOvl_le, sumRwHandles_findOvl_le, updOvl_length, NoDupOvl_updOvl, countUpperCopied_append, countWhiteouts_append, sumRwHandles_append, NoDupOvl_append, NoDupOvl_cat_entryId, findOvl_gs, findOvl_gn, countUpperCopied_app_add, countWhiteouts_app_add, sumRwHandles_app_add, NoDupOvl_ap_id, NoDupOvl_updOvl_id, countUpperCopied_findOvl_fle, countWhiteouts_findOvl_fle, sumRwHandles_findOvl_fle] | ((try have q0 := countUpperCopied_findOvl_fle (h := by assumption) ..); (try have q1 := countWhiteouts_findOvl_fle (h := by assumption) ..); (try have q2 := sumRwHandles_findOvl_fle (h := by assumption) ..); first | omega | grind [ValidOvl, findOvl, updOvl, isCopiedUp, countUpperCopied, countWhiteouts, sumRwHandles, NoDupOvl, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, countUpperCopied_updOvl, countWhiteouts_updOvl, sumRwHandles_updOvl, countUpperCopied_findOvl_le, countWhiteouts_findOvl_le, sumRwHandles_findOvl_le, updOvl_length, NoDupOvl_updOvl, countUpperCopied_append, countWhiteouts_append, sumRwHandles_append, NoDupOvl_append, NoDupOvl_cat_entryId, findOvl_gs, findOvl_gn, countUpperCopied_app_add, countWhiteouts_app_add, sumRwHandles_app_add, NoDupOvl_ap_id, NoDupOvl_updOvl_id, countUpperCopied_findOvl_fle, countWhiteouts_findOvl_fle, sumRwHandles_findOvl_fle]) | grind (splits := 20) [ValidOvl, Option.isSome, findOvl, updOvl, isCopiedUp, countUpperCopied, countWhiteouts, sumRwHandles, NoDupOvl, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, countUpperCopied_updOvl, countWhiteouts_updOvl, sumRwHandles_updOvl, countUpperCopied_findOvl_le, countWhiteouts_findOvl_le, sumRwHandles_findOvl_le, updOvl_length, NoDupOvl_updOvl, countUpperCopied_append, countWhiteouts_append, sumRwHandles_append, NoDupOvl_append, NoDupOvl_cat_entryId, findOvl_gs, findOvl_gn, countUpperCopied_app_add, countWhiteouts_app_add, sumRwHandles_app_add, NoDupOvl_ap_id, NoDupOvl_updOvl_id, countUpperCopied_findOvl_fle, countWhiteouts_findOvl_fle, sumRwHandles_findOvl_fle, cases UpperState] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidOvl, findOvl, updOvl, isCopiedUp, countUpperCopied, countWhiteouts, sumRwHandles, NoDupOvl, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, countUpperCopied_updOvl, countWhiteouts_updOvl, sumRwHandles_updOvl, countUpperCopied_findOvl_le, countWhiteouts_findOvl_le, sumRwHandles_findOvl_le, updOvl_length, NoDupOvl_updOvl, countUpperCopied_append, countWhiteouts_append, sumRwHandles_append, NoDupOvl_append, NoDupOvl_cat_entryId, findOvl_gs, findOvl_gn, countUpperCopied_app_add, countWhiteouts_app_add, sumRwHandles_app_add, NoDupOvl_ap_id, NoDupOvl_updOvl_id, countUpperCopied_findOvl_fle, countWhiteouts_findOvl_fle, sumRwHandles_findOvl_fle, cases UpperState]) | ((skip) <;> grind [ValidOvl, Option.isSome, findOvl, updOvl, isCopiedUp, countUpperCopied, countWhiteouts, sumRwHandles, NoDupOvl, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, countUpperCopied_updOvl, countWhiteouts_updOvl, sumRwHandles_updOvl, countUpperCopied_findOvl_le, countWhiteouts_findOvl_le, sumRwHandles_findOvl_le, updOvl_length, NoDupOvl_updOvl, countUpperCopied_append, countWhiteouts_append, sumRwHandles_append, NoDupOvl_append, NoDupOvl_cat_entryId, findOvl_gs, findOvl_gn, countUpperCopied_app_add, countWhiteouts_app_add, sumRwHandles_app_add, NoDupOvl_ap_id, NoDupOvl_updOvl_id, countUpperCopied_findOvl_fle, countWhiteouts_findOvl_fle, sumRwHandles_findOvl_fle, cases UpperState]) | (simp_all [Option.isSome]; grind [findOvl, updOvl, isCopiedUp, countUpperCopied, countWhiteouts, sumRwHandles, NoDupOvl, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, countUpperCopied_updOvl, countWhiteouts_updOvl, sumRwHandles_updOvl, countUpperCopied_findOvl_le, countWhiteouts_findOvl_le, sumRwHandles_findOvl_le, updOvl_length, NoDupOvl_updOvl, countUpperCopied_append, countWhiteouts_append, sumRwHandles_append, NoDupOvl_append, NoDupOvl_cat_entryId, findOvl_gs, findOvl_gn, countUpperCopied_app_add, countWhiteouts_app_add, sumRwHandles_app_add, NoDupOvl_ap_id, NoDupOvl_updOvl_id, countUpperCopied_findOvl_fle, countWhiteouts_findOvl_fle, sumRwHandles_findOvl_fle]) | grind (splits := 25) (ematch := 10) [ValidOvl, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findOvl, updOvl, isCopiedUp, countUpperCopied, countWhiteouts, sumRwHandles, NoDupOvl, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, countUpperCopied_updOvl, countWhiteouts_updOvl, sumRwHandles_updOvl, countUpperCopied_findOvl_le, countWhiteouts_findOvl_le, sumRwHandles_findOvl_le, updOvl_length, NoDupOvl_updOvl, countUpperCopied_append, countWhiteouts_append, sumRwHandles_append, NoDupOvl_append, NoDupOvl_cat_entryId, findOvl_gs, findOvl_gn, countUpperCopied_app_add, countWhiteouts_app_add, sumRwHandles_app_add, NoDupOvl_ap_id, NoDupOvl_updOvl_id, countUpperCopied_findOvl_fle, countWhiteouts_findOvl_fle, sumRwHandles_findOvl_fle, cases UpperState]))
theorem run_ok (ops : List OvlOp) : ∀ s, ValidOvl s → ValidOvl (runOvl s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidOvl (initOvl ) := by
  first | (simp [ValidOvl, initOvl, findOvl, updOvl, isCopiedUp, countUpperCopied, countWhiteouts, sumRwHandles, NoDupOvl, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, countUpperCopied_updOvl, countWhiteouts_updOvl, sumRwHandles_updOvl, countUpperCopied_findOvl_le, countWhiteouts_findOvl_le, sumRwHandles_findOvl_le, updOvl_length, NoDupOvl_updOvl, countUpperCopied_append, countWhiteouts_append, sumRwHandles_append, NoDupOvl_append, NoDupOvl_cat_entryId, findOvl_gs, findOvl_gn, countUpperCopied_app_add, countWhiteouts_app_add, sumRwHandles_app_add, NoDupOvl_ap_id, NoDupOvl_updOvl_id, countUpperCopied_findOvl_fle, countWhiteouts_findOvl_fle, sumRwHandles_findOvl_fle]; done) | grind [ValidOvl, initOvl, findOvl, updOvl, isCopiedUp, countUpperCopied, countWhiteouts, sumRwHandles, NoDupOvl, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, countUpperCopied_updOvl, countWhiteouts_updOvl, sumRwHandles_updOvl, countUpperCopied_findOvl_le, countWhiteouts_findOvl_le, sumRwHandles_findOvl_le, updOvl_length, NoDupOvl_updOvl, countUpperCopied_append, countWhiteouts_append, sumRwHandles_append, NoDupOvl_append, NoDupOvl_cat_entryId, findOvl_gs, findOvl_gn, countUpperCopied_app_add, countWhiteouts_app_add, sumRwHandles_app_add, NoDupOvl_ap_id, NoDupOvl_updOvl_id, countUpperCopied_findOvl_fle, countWhiteouts_findOvl_fle, sumRwHandles_findOvl_fle] | (simp [ValidOvl, initOvl, findOvl, updOvl, isCopiedUp, countUpperCopied, countWhiteouts, sumRwHandles, NoDupOvl, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, countUpperCopied_updOvl, countWhiteouts_updOvl, sumRwHandles_updOvl, countUpperCopied_findOvl_le, countWhiteouts_findOvl_le, sumRwHandles_findOvl_le, updOvl_length, NoDupOvl_updOvl, countUpperCopied_append, countWhiteouts_append, sumRwHandles_append, NoDupOvl_append, NoDupOvl_cat_entryId, findOvl_gs, findOvl_gn, countUpperCopied_app_add, countWhiteouts_app_add, sumRwHandles_app_add, NoDupOvl_ap_id, NoDupOvl_updOvl_id, countUpperCopied_findOvl_fle, countWhiteouts_findOvl_fle, sumRwHandles_findOvl_fle]; omega)
theorem reach_ok  (ops : List OvlOp) : ValidOvl (runOvl (initOvl ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runOvl (initOvl ) ops

theorem evr (k : Nat) (ops : List OvlOp) : ∀ (s : OvlState) (v : OvlEntry), ValidOvl s → findOvl k s.entries = some v → ∃ w, findOvl k (runOvl s ops).entries = some w ∧ Rz v w := by
  induction ops with
  | nil => intro s v _ h; exact ⟨v, h, by simp [Rz]⟩
  | cons o r ih => intro s v hv h; obtain ⟨w, a, b⟩ := evz s o k v hv h; obtain ⟨x, c, d⟩ := ih _ w (step_ok s o hv) a
                   refine ⟨x, c, ?_⟩; unfold Rz at b d ⊢; first | omega | (simp_all; done) | grind

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidOvl, initOvl, findOvl, updOvl, isCopiedUp, countUpperCopied, countWhiteouts, sumRwHandles, NoDupOvl, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, countUpperCopied_updOvl, countWhiteouts_updOvl, sumRwHandles_updOvl, countUpperCopied_findOvl_le, countWhiteouts_findOvl_le, sumRwHandles_findOvl_le, updOvl_length, NoDupOvl_updOvl, countUpperCopied_append, countWhiteouts_append, sumRwHandles_append, NoDupOvl_append, NoDupOvl_cat_entryId, findOvl_gs, findOvl_gn, countUpperCopied_app_add, countWhiteouts_app_add, sumRwHandles_app_add, NoDupOvl_ap_id, NoDupOvl_updOvl_id, countUpperCopied_findOvl_fle, countWhiteouts_findOvl_fle, sumRwHandles_findOvl_fle]; done) | grind [ValidOvl, initOvl, findOvl, updOvl, isCopiedUp, countUpperCopied, countWhiteouts, sumRwHandles, NoDupOvl, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, countUpperCopied_updOvl, countWhiteouts_updOvl, sumRwHandles_updOvl, countUpperCopied_findOvl_le, countWhiteouts_findOvl_le, sumRwHandles_findOvl_le, updOvl_length, NoDupOvl_updOvl, countUpperCopied_append, countWhiteouts_append, sumRwHandles_append, NoDupOvl_append, NoDupOvl_cat_entryId, findOvl_gs, findOvl_gn, countUpperCopied_app_add, countWhiteouts_app_add, sumRwHandles_app_add, NoDupOvl_ap_id, NoDupOvl_updOvl_id, countUpperCopied_findOvl_fle, countWhiteouts_findOvl_fle, sumRwHandles_findOvl_fle] | (simp [ValidOvl, initOvl, findOvl, updOvl, isCopiedUp, countUpperCopied, countWhiteouts, sumRwHandles, NoDupOvl, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, countUpperCopied_updOvl, countWhiteouts_updOvl, sumRwHandles_updOvl, countUpperCopied_findOvl_le, countWhiteouts_findOvl_le, sumRwHandles_findOvl_le, updOvl_length, NoDupOvl_updOvl, countUpperCopied_append, countWhiteouts_append, sumRwHandles_append, NoDupOvl_append, NoDupOvl_cat_entryId, findOvl_gs, findOvl_gn, countUpperCopied_app_add, countWhiteouts_app_add, sumRwHandles_app_add, NoDupOvl_ap_id, NoDupOvl_updOvl_id, countUpperCopied_findOvl_fle, countWhiteouts_findOvl_fle, sumRwHandles_findOvl_fle]; omega))
  · rename_i s ops k v h h1
    exact evr k ops s v h h1
  · (simp_all [findOvl, updOvl, isCopiedUp, countUpperCopied, countWhiteouts, sumRwHandles, initOvl, stepOvl, runOvl, NoDupOvl, ValidOvl, ovlWitnessTrace, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, countUpperCopied_updOvl, countWhiteouts_updOvl, sumRwHandles_updOvl, countUpperCopied_findOvl_le, countWhiteouts_findOvl_le, sumRwHandles_findOvl_le, updOvl_length, NoDupOvl_updOvl, countUpperCopied_append, countWhiteouts_append, sumRwHandles_append, NoDupOvl_append, NoDupOvl_cat_entryId, findOvl_gs, findOvl_gn, countUpperCopied_app_add, countWhiteouts_app_add, sumRwHandles_app_add, NoDupOvl_ap_id, NoDupOvl_updOvl_id, countUpperCopied_findOvl_fle, countWhiteouts_findOvl_fle, sumRwHandles_findOvl_fle]; done)
  · (simp_all [findOvl, updOvl, isCopiedUp, countUpperCopied, countWhiteouts, sumRwHandles, initOvl, stepOvl, runOvl, NoDupOvl, ValidOvl, ovlWitnessTrace, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, countUpperCopied_updOvl, countWhiteouts_updOvl, sumRwHandles_updOvl, countUpperCopied_findOvl_le, countWhiteouts_findOvl_le, sumRwHandles_findOvl_le, updOvl_length, NoDupOvl_updOvl, countUpperCopied_append, countWhiteouts_append, sumRwHandles_append, NoDupOvl_append, NoDupOvl_cat_entryId, findOvl_gs, findOvl_gn, countUpperCopied_app_add, countWhiteouts_app_add, sumRwHandles_app_add, NoDupOvl_ap_id, NoDupOvl_updOvl_id, countUpperCopied_findOvl_fle, countWhiteouts_findOvl_fle, sumRwHandles_findOvl_fle]; done)
  · (simp_all [findOvl, updOvl, isCopiedUp, countUpperCopied, countWhiteouts, sumRwHandles, initOvl, stepOvl, runOvl, NoDupOvl, ValidOvl, ovlWitnessTrace, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, countUpperCopied_updOvl, countWhiteouts_updOvl, sumRwHandles_updOvl, countUpperCopied_findOvl_le, countWhiteouts_findOvl_le, sumRwHandles_findOvl_le, updOvl_length, NoDupOvl_updOvl, countUpperCopied_append, countWhiteouts_append, sumRwHandles_append, NoDupOvl_append, NoDupOvl_cat_entryId, findOvl_gs, findOvl_gn, countUpperCopied_app_add, countWhiteouts_app_add, sumRwHandles_app_add, NoDupOvl_ap_id, NoDupOvl_updOvl_id, countUpperCopied_findOvl_fle, countWhiteouts_findOvl_fle, sumRwHandles_findOvl_fle]; done)
  · (simp_all [findOvl, updOvl, isCopiedUp, countUpperCopied, countWhiteouts, sumRwHandles, initOvl, stepOvl, runOvl, NoDupOvl, ValidOvl, ovlWitnessTrace, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, countUpperCopied_updOvl, countWhiteouts_updOvl, sumRwHandles_updOvl, countUpperCopied_findOvl_le, countWhiteouts_findOvl_le, sumRwHandles_findOvl_le, updOvl_length, NoDupOvl_updOvl, countUpperCopied_append, countWhiteouts_append, sumRwHandles_append, NoDupOvl_append, NoDupOvl_cat_entryId, findOvl_gs, findOvl_gn, countUpperCopied_app_add, countWhiteouts_app_add, sumRwHandles_app_add, NoDupOvl_ap_id, NoDupOvl_updOvl_id, countUpperCopied_findOvl_fle, countWhiteouts_findOvl_fle, sumRwHandles_findOvl_fle]; done)
  · (simp_all [findOvl, updOvl, isCopiedUp, countUpperCopied, countWhiteouts, sumRwHandles, initOvl, stepOvl, runOvl, NoDupOvl, ValidOvl, ovlWitnessTrace, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, countUpperCopied_updOvl, countWhiteouts_updOvl, sumRwHandles_updOvl, countUpperCopied_findOvl_le, countWhiteouts_findOvl_le, sumRwHandles_findOvl_le, updOvl_length, NoDupOvl_updOvl, countUpperCopied_append, countWhiteouts_append, sumRwHandles_append, NoDupOvl_append, NoDupOvl_cat_entryId, findOvl_gs, findOvl_gn, countUpperCopied_app_add, countWhiteouts_app_add, sumRwHandles_app_add, NoDupOvl_ap_id, NoDupOvl_updOvl_id, countUpperCopied_findOvl_fle, countWhiteouts_findOvl_fle, sumRwHandles_findOvl_fle]; done)
  · (simp_all [findOvl, updOvl, isCopiedUp, countUpperCopied, countWhiteouts, sumRwHandles, initOvl, stepOvl, runOvl, NoDupOvl, ValidOvl, ovlWitnessTrace, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, countUpperCopied_updOvl, countWhiteouts_updOvl, sumRwHandles_updOvl, countUpperCopied_findOvl_le, countWhiteouts_findOvl_le, sumRwHandles_findOvl_le, updOvl_length, NoDupOvl_updOvl, countUpperCopied_append, countWhiteouts_append, sumRwHandles_append, NoDupOvl_append, NoDupOvl_cat_entryId, findOvl_gs, findOvl_gn, countUpperCopied_app_add, countWhiteouts_app_add, sumRwHandles_app_add, NoDupOvl_ap_id, NoDupOvl_updOvl_id, countUpperCopied_findOvl_fle, countWhiteouts_findOvl_fle, sumRwHandles_findOvl_fle]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepOvl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findOvl, updOvl, isCopiedUp, countUpperCopied, countWhiteouts, sumRwHandles, NoDupOvl, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, countUpperCopied_updOvl, countWhiteouts_updOvl, sumRwHandles_updOvl, countUpperCopied_findOvl_le, countWhiteouts_findOvl_le, sumRwHandles_findOvl_le, updOvl_length, NoDupOvl_updOvl, countUpperCopied_append, countWhiteouts_append, sumRwHandles_append, NoDupOvl_append, NoDupOvl_cat_entryId, findOvl_gs, findOvl_gn, countUpperCopied_app_add, countWhiteouts_app_add, sumRwHandles_app_add, NoDupOvl_ap_id, NoDupOvl_updOvl_id, countUpperCopied_findOvl_fle, countWhiteouts_findOvl_fle, sumRwHandles_findOvl_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepOvl]) <;> (repeat' split) <;> first | rfl | grind [findOvl, updOvl, isCopiedUp, countUpperCopied, countWhiteouts, sumRwHandles, NoDupOvl, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, countUpperCopied_updOvl, countWhiteouts_updOvl, sumRwHandles_updOvl, countUpperCopied_findOvl_le, countWhiteouts_findOvl_le, sumRwHandles_findOvl_le, updOvl_length, NoDupOvl_updOvl, countUpperCopied_append, countWhiteouts_append, sumRwHandles_append, NoDupOvl_append, NoDupOvl_cat_entryId, findOvl_gs, findOvl_gn, countUpperCopied_app_add, countWhiteouts_app_add, sumRwHandles_app_add, NoDupOvl_ap_id, NoDupOvl_updOvl_id, countUpperCopied_findOvl_fle, countWhiteouts_findOvl_fle, sumRwHandles_findOvl_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepOvl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findOvl, updOvl, isCopiedUp, countUpperCopied, countWhiteouts, sumRwHandles, NoDupOvl, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, countUpperCopied_updOvl, countWhiteouts_updOvl, sumRwHandles_updOvl, countUpperCopied_findOvl_le, countWhiteouts_findOvl_le, sumRwHandles_findOvl_le, updOvl_length, NoDupOvl_updOvl, countUpperCopied_append, countWhiteouts_append, sumRwHandles_append, NoDupOvl_append, NoDupOvl_cat_entryId, findOvl_gs, findOvl_gn, countUpperCopied_app_add, countWhiteouts_app_add, sumRwHandles_app_add, NoDupOvl_ap_id, NoDupOvl_updOvl_id, countUpperCopied_findOvl_fle, countWhiteouts_findOvl_fle, sumRwHandles_findOvl_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepOvl]) <;> (repeat' split) <;> first | rfl | grind [findOvl, updOvl, isCopiedUp, countUpperCopied, countWhiteouts, sumRwHandles, NoDupOvl, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, countUpperCopied_updOvl, countWhiteouts_updOvl, sumRwHandles_updOvl, countUpperCopied_findOvl_le, countWhiteouts_findOvl_le, sumRwHandles_findOvl_le, updOvl_length, NoDupOvl_updOvl, countUpperCopied_append, countWhiteouts_append, sumRwHandles_append, NoDupOvl_append, NoDupOvl_cat_entryId, findOvl_gs, findOvl_gn, countUpperCopied_app_add, countWhiteouts_app_add, sumRwHandles_app_add, NoDupOvl_ap_id, NoDupOvl_updOvl_id, countUpperCopied_findOvl_fle, countWhiteouts_findOvl_fle, sumRwHandles_findOvl_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepOvl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findOvl, updOvl, isCopiedUp, countUpperCopied, countWhiteouts, sumRwHandles, NoDupOvl, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, countUpperCopied_updOvl, countWhiteouts_updOvl, sumRwHandles_updOvl, countUpperCopied_findOvl_le, countWhiteouts_findOvl_le, sumRwHandles_findOvl_le, updOvl_length, NoDupOvl_updOvl, countUpperCopied_append, countWhiteouts_append, sumRwHandles_append, NoDupOvl_append, NoDupOvl_cat_entryId, findOvl_gs, findOvl_gn, countUpperCopied_app_add, countWhiteouts_app_add, sumRwHandles_app_add, NoDupOvl_ap_id, NoDupOvl_updOvl_id, countUpperCopied_findOvl_fle, countWhiteouts_findOvl_fle, sumRwHandles_findOvl_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepOvl]) <;> (repeat' split) <;> first | rfl | grind [findOvl, updOvl, isCopiedUp, countUpperCopied, countWhiteouts, sumRwHandles, NoDupOvl, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, countUpperCopied_updOvl, countWhiteouts_updOvl, sumRwHandles_updOvl, countUpperCopied_findOvl_le, countWhiteouts_findOvl_le, sumRwHandles_findOvl_le, updOvl_length, NoDupOvl_updOvl, countUpperCopied_append, countWhiteouts_append, sumRwHandles_append, NoDupOvl_append, NoDupOvl_cat_entryId, findOvl_gs, findOvl_gn, countUpperCopied_app_add, countWhiteouts_app_add, sumRwHandles_app_add, NoDupOvl_ap_id, NoDupOvl_updOvl_id, countUpperCopied_findOvl_fle, countWhiteouts_findOvl_fle, sumRwHandles_findOvl_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepOvl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findOvl, updOvl, isCopiedUp, countUpperCopied, countWhiteouts, sumRwHandles, NoDupOvl, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, countUpperCopied_updOvl, countWhiteouts_updOvl, sumRwHandles_updOvl, countUpperCopied_findOvl_le, countWhiteouts_findOvl_le, sumRwHandles_findOvl_le, updOvl_length, NoDupOvl_updOvl, countUpperCopied_append, countWhiteouts_append, sumRwHandles_append, NoDupOvl_append, NoDupOvl_cat_entryId, findOvl_gs, findOvl_gn, countUpperCopied_app_add, countWhiteouts_app_add, sumRwHandles_app_add, NoDupOvl_ap_id, NoDupOvl_updOvl_id, countUpperCopied_findOvl_fle, countWhiteouts_findOvl_fle, sumRwHandles_findOvl_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepOvl]) <;> (repeat' split) <;> first | rfl | grind [findOvl, updOvl, isCopiedUp, countUpperCopied, countWhiteouts, sumRwHandles, NoDupOvl, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, countUpperCopied_updOvl, countWhiteouts_updOvl, sumRwHandles_updOvl, countUpperCopied_findOvl_le, countWhiteouts_findOvl_le, sumRwHandles_findOvl_le, updOvl_length, NoDupOvl_updOvl, countUpperCopied_append, countWhiteouts_append, sumRwHandles_append, NoDupOvl_append, NoDupOvl_cat_entryId, findOvl_gs, findOvl_gn, countUpperCopied_app_add, countWhiteouts_app_add, sumRwHandles_app_add, NoDupOvl_ap_id, NoDupOvl_updOvl_id, countUpperCopied_findOvl_fle, countWhiteouts_findOvl_fle, sumRwHandles_findOvl_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepOvl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findOvl, updOvl, isCopiedUp, countUpperCopied, countWhiteouts, sumRwHandles, NoDupOvl, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, countUpperCopied_updOvl, countWhiteouts_updOvl, sumRwHandles_updOvl, countUpperCopied_findOvl_le, countWhiteouts_findOvl_le, sumRwHandles_findOvl_le, updOvl_length, NoDupOvl_updOvl, countUpperCopied_append, countWhiteouts_append, sumRwHandles_append, NoDupOvl_append, NoDupOvl_cat_entryId, findOvl_gs, findOvl_gn, countUpperCopied_app_add, countWhiteouts_app_add, sumRwHandles_app_add, NoDupOvl_ap_id, NoDupOvl_updOvl_id, countUpperCopied_findOvl_fle, countWhiteouts_findOvl_fle, sumRwHandles_findOvl_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepOvl]) <;> (repeat' split) <;> first | rfl | grind [findOvl, updOvl, isCopiedUp, countUpperCopied, countWhiteouts, sumRwHandles, NoDupOvl, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, countUpperCopied_updOvl, countWhiteouts_updOvl, sumRwHandles_updOvl, countUpperCopied_findOvl_le, countWhiteouts_findOvl_le, sumRwHandles_findOvl_le, updOvl_length, NoDupOvl_updOvl, countUpperCopied_append, countWhiteouts_append, sumRwHandles_append, NoDupOvl_append, NoDupOvl_cat_entryId, findOvl_gs, findOvl_gn, countUpperCopied_app_add, countWhiteouts_app_add, sumRwHandles_app_add, NoDupOvl_ap_id, NoDupOvl_updOvl_id, countUpperCopied_findOvl_fle, countWhiteouts_findOvl_fle, sumRwHandles_findOvl_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepOvl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findOvl, updOvl, isCopiedUp, countUpperCopied, countWhiteouts, sumRwHandles, NoDupOvl, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, countUpperCopied_updOvl, countWhiteouts_updOvl, sumRwHandles_updOvl, countUpperCopied_findOvl_le, countWhiteouts_findOvl_le, sumRwHandles_findOvl_le, updOvl_length, NoDupOvl_updOvl, countUpperCopied_append, countWhiteouts_append, sumRwHandles_append, NoDupOvl_append, NoDupOvl_cat_entryId, findOvl_gs, findOvl_gn, countUpperCopied_app_add, countWhiteouts_app_add, sumRwHandles_app_add, NoDupOvl_ap_id, NoDupOvl_updOvl_id, countUpperCopied_findOvl_fle, countWhiteouts_findOvl_fle, sumRwHandles_findOvl_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepOvl]) <;> (repeat' split) <;> first | rfl | grind [findOvl, updOvl, isCopiedUp, countUpperCopied, countWhiteouts, sumRwHandles, NoDupOvl, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, countUpperCopied_updOvl, countWhiteouts_updOvl, sumRwHandles_updOvl, countUpperCopied_findOvl_le, countWhiteouts_findOvl_le, sumRwHandles_findOvl_le, updOvl_length, NoDupOvl_updOvl, countUpperCopied_append, countWhiteouts_append, sumRwHandles_append, NoDupOvl_append, NoDupOvl_cat_entryId, findOvl_gs, findOvl_gn, countUpperCopied_app_add, countWhiteouts_app_add, sumRwHandles_app_add, NoDupOvl_ap_id, NoDupOvl_updOvl_id, countUpperCopied_findOvl_fle, countWhiteouts_findOvl_fle, sumRwHandles_findOvl_fle]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
