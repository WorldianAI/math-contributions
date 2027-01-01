/-
  AutoPrize (autoprize.org), problem linux-mm-kfence-guard-alternation-oob-uaf-freelist-uniq
  Accepted 2026-12-31, proof id 59841, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findKObj_mem (k : Nat) (l : List KfenceObj) (e : KfenceObj) (h : findKObj k l = some e) : e ∈ l ∧ e.idx = k := by
  induction l <;> first | grind [findKObj] | grind (splits := 20) [findKObj, Option.isSome]
theorem findKObj_none (k : Nat) (l : List KfenceObj) (h : findKObj k l = none) : ∀ e ∈ l, e.idx ≠ k := by
  induction l <;> first | grind [findKObj] | grind (splits := 20) [findKObj, Option.isSome]
theorem findKObj_isNone (k : Nat) (l : List KfenceObj) (h : (findKObj k l).isSome = false) : findKObj k l = none := by
  induction l <;> first | grind [findKObj, Option.isSome] | grind (splits := 20) [findKObj, Option.isSome, Option.isSome]
theorem findKObj_uniq (l : List KfenceObj) (e : KfenceObj) (hn : NoDupKObjs l) (h : e ∈ l) : findKObj e.idx l = some e := by
  induction l <;> first | grind [findKObj, NoDupKObjs] | grind (splits := 20) [findKObj, NoDupKObjs, Option.isSome]
theorem updKObj_mem (k : Nat) (fn : KfenceObj → KfenceObj) (l : List KfenceObj) (x : KfenceObj) (h : x ∈ updKObj k fn l) : x ∈ l ∨ ∃ e, findKObj k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findKObj, updKObj] | grind (splits := 20) [findKObj, updKObj, Option.isSome]
theorem updKObj_same (k : Nat) (fn : KfenceObj → KfenceObj) (l : List KfenceObj) (hf : ∀ e, (fn e).idx = e.idx) : findKObj k (updKObj k fn l) = (findKObj k l).map fn := by
  induction l <;> first | grind [findKObj, updKObj] | grind (splits := 20) [findKObj, updKObj, Option.isSome]
theorem updKObj_other (k j : Nat) (fn : KfenceObj → KfenceObj) (l : List KfenceObj) (hf : ∀ e, (fn e).idx = e.idx) (h : j ≠ k) : findKObj j (updKObj k fn l) = findKObj j l := by
  induction l <;> first | grind [findKObj, updKObj] | grind (splits := 20) [findKObj, updKObj, Option.isSome]
theorem updKObj_memk (k : Nat) (fn : KfenceObj → KfenceObj) (l : List KfenceObj) (x : KfenceObj) (hf : ∀ e, (fn e).idx = e.idx) (hn : NoDupKObjs l) (h : x ∈ updKObj k fn l) : (x ∈ l ∧ x.idx ≠ k) ∨ ∃ e, findKObj k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findKObj, updKObj, NoDupKObjs, updKObj_mem, findKObj_mem] | grind (splits := 20) [findKObj, updKObj, NoDupKObjs, updKObj_mem, findKObj_mem, Option.isSome]
theorem countAllocated_updKObj (k : Nat) (fn : KfenceObj → KfenceObj) (l : List KfenceObj) (e : KfenceObj) (h : findKObj k l = some e) : countAllocated (updKObj k fn l) + ((if e.state == .allocated then 1 else 0)) = countAllocated l + ((if (fn e).state == .allocated then 1 else 0)) := by
  induction l <;> first | grind [findKObj, updKObj, countAllocated] | grind (splits := 20) [findKObj, updKObj, countAllocated, Option.isSome]
theorem countAllocated_findKObj_le (k : Nat) (l : List KfenceObj) (e : KfenceObj) (h : findKObj k l = some e) : ((if e.state == .allocated then 1 else 0)) ≤ countAllocated l := by
  induction l <;> first | grind [findKObj, countAllocated] | grind (splits := 20) [findKObj, countAllocated, Option.isSome]
theorem updKObj_length (k : Nat) (fn : KfenceObj → KfenceObj) (l : List KfenceObj) : (updKObj k fn l).length = l.length := by
  induction l <;> first | grind [updKObj] | grind (splits := 20) [updKObj, Option.isSome]
theorem NoDupKObjs_updKObj (k : Nat) (fn : KfenceObj → KfenceObj) (l : List KfenceObj) (hf : ∀ e, (fn e).idx = e.idx) (h : NoDupKObjs l) : NoDupKObjs (updKObj k fn l) := by
  induction l <;> first | grind [updKObj, NoDupKObjs, findKObj_mem, updKObj_mem] | grind (splits := 20) [updKObj, NoDupKObjs, findKObj_mem, updKObj_mem, Option.isSome]
theorem countAllocated_append (l m : List KfenceObj) : countAllocated (l ++ m) = countAllocated l + countAllocated m := by
  induction l <;> first | grind [countAllocated] | grind (splits := 20) [countAllocated, Option.isSome]
theorem NoDupKObjs_append (l : List KfenceObj) (a : KfenceObj) (h : NoDupKObjs l) (h2 : ∀ x ∈ l, x.idx ≠ a.idx) : NoDupKObjs (l ++ [a]) := by
  induction l <;> first | grind [NoDupKObjs] | grind (splits := 20) [NoDupKObjs, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupKObjs_cat_idx (l m : List KfenceObj) : NoDupKObjs (l ++ m) ↔ NoDupKObjs l ∧ NoDupKObjs m ∧ ∀ x ∈ l, ∀ y ∈ m, x.idx ≠ y.idx := by
  induction l <;> first | grind [NoDupKObjs] | grind (splits := 20) [NoDupKObjs, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findKObj_gs (idx : Nat) (l : List KfenceObj) (x : KfenceObj) (h : findKObj idx l = some x) : x ∈ l ∧ (x.idx == idx) := by
  induction l <;> first | grind [findKObj] | grind (splits := 20) [findKObj, Option.isSome]
theorem findKObj_gn (idx : Nat) (l : List KfenceObj) (h : findKObj idx l = none) : ∀ x ∈ l, ¬(x.idx == idx) := by
  induction l <;> first | grind [findKObj] | grind (splits := 20) [findKObj, Option.isSome]
theorem countAllocated_app_add  (l m : List KfenceObj) : countAllocated  (l ++ m) = countAllocated  l + countAllocated  m := by
  induction l <;> first | grind [countAllocated] | grind (splits := 20) [countAllocated, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupKObjs_n_hh (l : List KfenceObj) : (NoDupKObjs l) ↔ (l.map (·.idx)).Nodup := by
  induction l with
  | nil => simp [NoDupKObjs]
  | cons a0 t ih => simp only [NoDupKObjs, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupKObjs_ap_id (a : KfenceObj) (l : List KfenceObj) (h : NoDupKObjs l) (h2 : ∀ x ∈ l, x.idx ≠ a.idx) : NoDupKObjs (l ++ [a]) := by
  rw [NoDupKObjs_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updKObj_idx_s_hh (idx : Nat) (fn : KfenceObj → KfenceObj) (l : List KfenceObj) (hf_fn : ∀ x, (fn x).idx = x.idx) : ((updKObj idx fn l).map (·.idx)).Sublist (l.map (·.idx)) := by
  induction l with
  | nil => simp [updKObj]
  | cons a0 t ih =>
    simp only [updKObj, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupKObjs_updKObj_id (idx : Nat) (fn : KfenceObj → KfenceObj) (l : List KfenceObj) (hf_fn : ∀ x, (fn x).idx = x.idx) (h : NoDupKObjs l) : NoDupKObjs (updKObj idx fn l) := by
  rw [NoDupKObjs_n_hh] at h ⊢; exact h.sublist (updKObj_idx_s_hh idx fn l hf_fn)
theorem countAllocated_findKObj_fle  (k0 : Nat) (l0 : List KfenceObj) (e0 : KfenceObj) (h : findKObj k0 l0 = some e0) : (if e0.state == .allocated then 1 else 0) ≤ countAllocated l0 := by
  induction l0 with
  | nil => simp [findKObj] at h
  | cons a0 t0 ih =>
    simp only [findKObj] at h; split at h
    · cases h; simp only [countAllocated]; omega
    · have := ih h; simp only [countAllocated]; omega
--w87
theorem ph (n : Nat) : ∀ l : List Nat, l.Nodup → (∀ x ∈ l, x < n) → l.length ≤ n := by
  induction n with
  | zero => intro l _ h; cases l with | nil => simp | cons a t => have := h a (by simp); omega
  | succ n ih =>
    intro l hu h
    have := ih (l.erase n) (hu.erase n) (fun x hx => by
      have q := (List.Nodup.mem_erase_iff hu).1 hx
      have := h x q.2; have := q.1; omega)
    rw [List.length_erase] at this; split at this <;> omega
theorem nd (l : List KfenceObj) (h : NoDupKObjs l) : (l.map (·.idx)).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons]; refine ⟨fun m => ?_, ih h.2⟩
    obtain ⟨y, h1, h2⟩ := List.mem_map.1 m; exact h.1 y h1 h2.symm
theorem fn (k : Nat) (l : List KfenceObj) (h : findKObj k l = none) : k ∉ l.map (·.idx) := by
  induction l with
  | nil => simp
  | cons b t ih =>
    simp only [findKObj] at h; split at h
    · simp at h
    · rename_i c; simp at c; rw [List.map_cons, List.mem_cons]; rintro (e | e)
      · exact c e.symm
      · exact ih h e
theorem fm (k : Nat) (l : List KfenceObj) (e : KfenceObj) (h : findKObj k l = some e) : e ∈ l ∧ e.idx = k := by
  induction l with
  | nil => simp [findKObj] at h
  | cons a t ih => simp only [findKObj] at h; split at h <;> grind
theorem ex (s : KfenceState) (k : Nat) (hv : ValidKfence s) (hk : k ∈ s.freelist) : ∃ e, findKObj k s.objs = some e ∧ e.state ≠ .allocated := by
  cases q : findKObj k s.objs with
  | some e => obtain ⟨a, b⟩ := fm _ _ _ q; exact ⟨e, rfl, ((hv.2.2.2.1 e a).2).2 (by rw [b]; exact hk)⟩
  | none =>
    have a := ph s.numObjects (k :: s.objs.map (·.idx)) (List.nodup_cons.2 ⟨fn _ _ q, nd _ hv.2.1⟩) (by
      intro x hx; rcases List.mem_cons.1 hx with h | h
      · rw [h]; exact hv.2.2.2.2.1 k hk
      · obtain ⟨y, h1, h2⟩ := List.mem_map.1 h; rw [← h2]; exact (hv.2.2.2.1 y h1).1)
    simp only [List.length_cons, List.length_map, hv.1] at a; omega
theorem cu (k : Nat) (l : List KfenceObj) (e : KfenceObj) (h : findKObj k l = some e) (he : e.state ≠ .allocated) : countAllocated (updKObj k (fun o => { o with state := .allocated, allocGen := o.allocGen + 1 }) l) = countAllocated l + 1 := by
  induction l with
  | nil => simp [findKObj] at h
  | cons a t ih =>
    simp only [findKObj] at h; simp only [updKObj]; split at h
    · rename_i c; cases h; simp only [c, if_true, countAllocated]; simp [he]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, countAllocated]; omega
theorem cz (s : KfenceState) (k : Nat) (r : List Nat) (hv : ValidKfence s) (h : s.freelist = k :: r) : r.length + countAllocated (updKObj k (fun o => { o with state := .allocated, allocGen := o.allocGen + 1 }) s.objs) = s.numObjects := by
  obtain ⟨e, h1, h2⟩ := ex s k hv (by rw [h]; simp)
  have a := cu _ _ _ h1 h2; have b := hv.2.2.2.2.2; rw [h, List.length_cons] at b; omega
--nohint ph
--nohint nd
--nohint fn
--nohint fm
--nohint ex
--nohint cu
--nohint cz
--stepalt exact cz _ _ _ hv0 (by assumption)
theorem sq (n : Nat) : ∀ b, (∀ y, y ∈ mkSeq b n ↔ b ≤ y ∧ y < b + n) ∧ NoDupNat (mkSeq b n) ∧ (mkSeq b n).length = n := by
  induction n with
  | zero => intro b; exact ⟨fun y => ⟨fun h => by simp [mkSeq] at h, fun h => by omega⟩, trivial, rfl⟩
  | succ n ih => intro b; obtain ⟨p, q, r⟩ := ih (b + 1); refine ⟨fun y => ?_, ⟨fun y hy => ?_, q⟩, by simp [mkSeq, r]⟩
                 · simp only [mkSeq, List.mem_cons, p]; omega
                 · have := (p y).1 hy; omega
theorem oq (n : Nat) : ∀ b, (∀ o ∈ mkInitObjs b n, b ≤ o.idx ∧ o.idx < b + n ∧ o.state = .unused) ∧ NoDupKObjs (mkInitObjs b n) ∧ (mkInitObjs b n).length = n ∧ countAllocated (mkInitObjs b n) = 0 := by
  induction n with
  | zero => intro b; exact ⟨by simp [mkInitObjs], trivial, rfl, rfl⟩
  | succ n ih => intro b; obtain ⟨p, q, r, t⟩ := ih (b + 1); refine ⟨fun y hy => ?_, ⟨fun y hy => ?_, q⟩, by simp [mkInitObjs, r], by simp [mkInitObjs, countAllocated, t]⟩
                 · rcases List.mem_cons.1 hy with g | g
                   · rw [g]; exact ⟨Nat.le_refl _, by dsimp only; omega, rfl⟩
                   · have := p y g; exact ⟨by omega, by omega, this.2.2⟩
                 · have := (p y hy).1; dsimp only; omega
theorem iz (n : Nat) : ValidKfence (initKfence n) := by
  obtain ⟨p, q, r, t⟩ := oq n 0; obtain ⟨u, v, w⟩ := sq n 0
  refine ⟨r, q, v, fun o ho => ?_, fun i hi => ?_, by simp only [initKfence]; omega⟩
  · have := p o ho; refine ⟨by simp only [initKfence]; omega, fun _ => (u _).2 (by omega), fun _ => by rw [this.2.2]; simp⟩
  · have := (u i).1 hi; simp only [initKfence]; omega
--nohint sq
--nohint oq
--nohint iz

theorem step_ok (s : KfenceState) (op : KfenceOp) (h : ValidKfence s) : ValidKfence (stepKfence s op) := by
  have hv0 := h
  simp only [ValidKfence] at h
  cases op <;> (try simp only [stepKfence]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidKfence]); (repeat' apply And.intro) <;> first | omega | (exact cz _ _ _ hv0 (by assumption)) | grind [ValidKfence, poolPages, objPage, isGuardPage, mkSeq, mkInitObjs, findKObj, updKObj, countAllocated, NoDupNat, NoDupKObjs, findKObj_mem, findKObj_none, findKObj_isNone, findKObj_uniq, updKObj_mem, updKObj_same, updKObj_other, updKObj_memk, countAllocated_updKObj, countAllocated_findKObj_le, updKObj_length, NoDupKObjs_updKObj, countAllocated_append, NoDupKObjs_append, NoDupNat_append, NoDupNat_app, NoDupKObjs_cat_idx, NoDupNat_cat, findKObj_gs, findKObj_gn, countAllocated_app_add, NoDupKObjs_ap_id, NoDupKObjs_updKObj_id, countAllocated_findKObj_fle] | ((try have q0 := countAllocated_findKObj_fle (h := by assumption) ..); first | omega | grind [ValidKfence, poolPages, objPage, isGuardPage, mkSeq, mkInitObjs, findKObj, updKObj, countAllocated, NoDupNat, NoDupKObjs, findKObj_mem, findKObj_none, findKObj_isNone, findKObj_uniq, updKObj_mem, updKObj_same, updKObj_other, updKObj_memk, countAllocated_updKObj, countAllocated_findKObj_le, updKObj_length, NoDupKObjs_updKObj, countAllocated_append, NoDupKObjs_append, NoDupNat_append, NoDupNat_app, NoDupKObjs_cat_idx, NoDupNat_cat, findKObj_gs, findKObj_gn, countAllocated_app_add, NoDupKObjs_ap_id, NoDupKObjs_updKObj_id, countAllocated_findKObj_fle]) | grind (splits := 20) [ValidKfence, Option.isSome, poolPages, objPage, isGuardPage, mkSeq, mkInitObjs, findKObj, updKObj, countAllocated, NoDupNat, NoDupKObjs, findKObj_mem, findKObj_none, findKObj_isNone, findKObj_uniq, updKObj_mem, updKObj_same, updKObj_other, updKObj_memk, countAllocated_updKObj, countAllocated_findKObj_le, updKObj_length, NoDupKObjs_updKObj, countAllocated_append, NoDupKObjs_append, NoDupNat_append, NoDupNat_app, NoDupKObjs_cat_idx, NoDupNat_cat, findKObj_gs, findKObj_gn, countAllocated_app_add, NoDupKObjs_ap_id, NoDupKObjs_updKObj_id, countAllocated_findKObj_fle, cases SlotState, cases FaultKind] | (simp_all; done) | ((cases hq0 : s.lastFault) <;> simp_all [Option.isSome] <;> grind [ValidKfence, poolPages, objPage, isGuardPage, mkSeq, mkInitObjs, findKObj, updKObj, countAllocated, NoDupNat, NoDupKObjs, findKObj_mem, findKObj_none, findKObj_isNone, findKObj_uniq, updKObj_mem, updKObj_same, updKObj_other, updKObj_memk, countAllocated_updKObj, countAllocated_findKObj_le, updKObj_length, NoDupKObjs_updKObj, countAllocated_append, NoDupKObjs_append, NoDupNat_append, NoDupNat_app, NoDupKObjs_cat_idx, NoDupNat_cat, findKObj_gs, findKObj_gn, countAllocated_app_add, NoDupKObjs_ap_id, NoDupKObjs_updKObj_id, countAllocated_findKObj_fle, cases SlotState, cases FaultKind]) | ((cases hq0 : s.lastFault) <;> grind [ValidKfence, Option.isSome, poolPages, objPage, isGuardPage, mkSeq, mkInitObjs, findKObj, updKObj, countAllocated, NoDupNat, NoDupKObjs, findKObj_mem, findKObj_none, findKObj_isNone, findKObj_uniq, updKObj_mem, updKObj_same, updKObj_other, updKObj_memk, countAllocated_updKObj, countAllocated_findKObj_le, updKObj_length, NoDupKObjs_updKObj, countAllocated_append, NoDupKObjs_append, NoDupNat_append, NoDupNat_app, NoDupKObjs_cat_idx, NoDupNat_cat, findKObj_gs, findKObj_gn, countAllocated_app_add, NoDupKObjs_ap_id, NoDupKObjs_updKObj_id, countAllocated_findKObj_fle, cases SlotState, cases FaultKind]) | (simp_all [Option.isSome]; grind [poolPages, objPage, isGuardPage, mkSeq, mkInitObjs, findKObj, updKObj, countAllocated, NoDupNat, NoDupKObjs, findKObj_mem, findKObj_none, findKObj_isNone, findKObj_uniq, updKObj_mem, updKObj_same, updKObj_other, updKObj_memk, countAllocated_updKObj, countAllocated_findKObj_le, updKObj_length, NoDupKObjs_updKObj, countAllocated_append, NoDupKObjs_append, NoDupNat_append, NoDupNat_app, NoDupKObjs_cat_idx, NoDupNat_cat, findKObj_gs, findKObj_gn, countAllocated_app_add, NoDupKObjs_ap_id, NoDupKObjs_updKObj_id, countAllocated_findKObj_fle]) | grind (splits := 25) (ematch := 10) [ValidKfence, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, poolPages, objPage, isGuardPage, mkSeq, mkInitObjs, findKObj, updKObj, countAllocated, NoDupNat, NoDupKObjs, findKObj_mem, findKObj_none, findKObj_isNone, findKObj_uniq, updKObj_mem, updKObj_same, updKObj_other, updKObj_memk, countAllocated_updKObj, countAllocated_findKObj_le, updKObj_length, NoDupKObjs_updKObj, countAllocated_append, NoDupKObjs_append, NoDupNat_append, NoDupNat_app, NoDupKObjs_cat_idx, NoDupNat_cat, findKObj_gs, findKObj_gn, countAllocated_app_add, NoDupKObjs_ap_id, NoDupKObjs_updKObj_id, countAllocated_findKObj_fle, cases SlotState, cases FaultKind]))
theorem run_ok (ops : List KfenceOp) : ∀ s, ValidKfence s → ValidKfence (runKfence s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

theorem rz (ops : List KfenceOp) : ∀ s, ValidKfence s → ValidKfence (runKfence s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons o r ih => intro s h; exact ih _ (step_ok s o h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i n ops
    exact rz ops _ (iz n)
  · (simp_all [poolPages, objPage, isGuardPage, mkSeq, mkInitObjs, findKObj, updKObj, countAllocated, initKfence, stepKfence, runKfence, NoDupNat, NoDupKObjs, ValidKfence, kfenceWitnessTrace, findKObj_mem, findKObj_none, findKObj_isNone, findKObj_uniq, updKObj_mem, updKObj_same, updKObj_other, updKObj_memk, countAllocated_updKObj, countAllocated_findKObj_le, updKObj_length, NoDupKObjs_updKObj, countAllocated_append, NoDupKObjs_append, NoDupNat_append, NoDupNat_app, NoDupKObjs_cat_idx, NoDupNat_cat, findKObj_gs, findKObj_gn, countAllocated_app_add, NoDupKObjs_ap_id, NoDupKObjs_updKObj_id, countAllocated_findKObj_fle]; done)
  · (simp_all [poolPages, objPage, isGuardPage, mkSeq, mkInitObjs, findKObj, updKObj, countAllocated, initKfence, stepKfence, runKfence, NoDupNat, NoDupKObjs, ValidKfence, kfenceWitnessTrace, findKObj_mem, findKObj_none, findKObj_isNone, findKObj_uniq, updKObj_mem, updKObj_same, updKObj_other, updKObj_memk, countAllocated_updKObj, countAllocated_findKObj_le, updKObj_length, NoDupKObjs_updKObj, countAllocated_append, NoDupKObjs_append, NoDupNat_append, NoDupNat_app, NoDupKObjs_cat_idx, NoDupNat_cat, findKObj_gs, findKObj_gn, countAllocated_app_add, NoDupKObjs_ap_id, NoDupKObjs_updKObj_id, countAllocated_findKObj_fle]; done)
  · grind [ValidKfence, stepKfence, poolPages, objPage, isGuardPage, mkSeq, mkInitObjs, findKObj, updKObj, countAllocated, NoDupNat, NoDupKObjs, findKObj_mem, findKObj_none, findKObj_isNone, findKObj_uniq, updKObj_mem, updKObj_same, updKObj_other, updKObj_memk, countAllocated_updKObj, countAllocated_findKObj_le, updKObj_length, NoDupKObjs_updKObj, countAllocated_append, NoDupKObjs_append, NoDupNat_append, NoDupNat_app, NoDupKObjs_cat_idx, NoDupNat_cat, findKObj_gs, findKObj_gn, countAllocated_app_add, NoDupKObjs_ap_id, NoDupKObjs_updKObj_id, countAllocated_findKObj_fle]
  · grind [ValidKfence, stepKfence, poolPages, objPage, isGuardPage, mkSeq, mkInitObjs, findKObj, updKObj, countAllocated, NoDupNat, NoDupKObjs, findKObj_mem, findKObj_none, findKObj_isNone, findKObj_uniq, updKObj_mem, updKObj_same, updKObj_other, updKObj_memk, countAllocated_updKObj, countAllocated_findKObj_le, updKObj_length, NoDupKObjs_updKObj, countAllocated_append, NoDupKObjs_append, NoDupNat_append, NoDupNat_app, NoDupKObjs_cat_idx, NoDupNat_cat, findKObj_gs, findKObj_gn, countAllocated_app_add, NoDupKObjs_ap_id, NoDupKObjs_updKObj_id, countAllocated_findKObj_fle]
  · grind [ValidKfence, stepKfence, poolPages, objPage, isGuardPage, mkSeq, mkInitObjs, findKObj, updKObj, countAllocated, NoDupNat, NoDupKObjs, findKObj_mem, findKObj_none, findKObj_isNone, findKObj_uniq, updKObj_mem, updKObj_same, updKObj_other, updKObj_memk, countAllocated_updKObj, countAllocated_findKObj_le, updKObj_length, NoDupKObjs_updKObj, countAllocated_append, NoDupKObjs_append, NoDupNat_append, NoDupNat_app, NoDupKObjs_cat_idx, NoDupNat_cat, findKObj_gs, findKObj_gn, countAllocated_app_add, NoDupKObjs_ap_id, NoDupKObjs_updKObj_id, countAllocated_findKObj_fle]
  · grind [ValidKfence, stepKfence, poolPages, objPage, isGuardPage, mkSeq, mkInitObjs, findKObj, updKObj, countAllocated, NoDupNat, NoDupKObjs, findKObj_mem, findKObj_none, findKObj_isNone, findKObj_uniq, updKObj_mem, updKObj_same, updKObj_other, updKObj_memk, countAllocated_updKObj, countAllocated_findKObj_le, updKObj_length, NoDupKObjs_updKObj, countAllocated_append, NoDupKObjs_append, NoDupNat_append, NoDupNat_app, NoDupKObjs_cat_idx, NoDupNat_cat, findKObj_gs, findKObj_gn, countAllocated_app_add, NoDupKObjs_ap_id, NoDupKObjs_updKObj_id, countAllocated_findKObj_fle]
  · grind [ValidKfence, stepKfence, poolPages, objPage, isGuardPage, mkSeq, mkInitObjs, findKObj, updKObj, countAllocated, NoDupNat, NoDupKObjs, findKObj_mem, findKObj_none, findKObj_isNone, findKObj_uniq, updKObj_mem, updKObj_same, updKObj_other, updKObj_memk, countAllocated_updKObj, countAllocated_findKObj_le, updKObj_length, NoDupKObjs_updKObj, countAllocated_append, NoDupKObjs_append, NoDupNat_append, NoDupNat_app, NoDupKObjs_cat_idx, NoDupNat_cat, findKObj_gs, findKObj_gn, countAllocated_app_add, NoDupKObjs_ap_id, NoDupKObjs_updKObj_id, countAllocated_findKObj_fle]
  · grind [ValidKfence, stepKfence, poolPages, objPage, isGuardPage, mkSeq, mkInitObjs, findKObj, updKObj, countAllocated, NoDupNat, NoDupKObjs, findKObj_mem, findKObj_none, findKObj_isNone, findKObj_uniq, updKObj_mem, updKObj_same, updKObj_other, updKObj_memk, countAllocated_updKObj, countAllocated_findKObj_le, updKObj_length, NoDupKObjs_updKObj, countAllocated_append, NoDupKObjs_append, NoDupNat_append, NoDupNat_app, NoDupKObjs_cat_idx, NoDupNat_cat, findKObj_gs, findKObj_gn, countAllocated_app_add, NoDupKObjs_ap_id, NoDupKObjs_updKObj_id, countAllocated_findKObj_fle]
  · (simp_all [poolPages, objPage, isGuardPage, mkSeq, mkInitObjs, findKObj, updKObj, countAllocated, initKfence, stepKfence, runKfence, NoDupNat, NoDupKObjs, ValidKfence, kfenceWitnessTrace, findKObj_mem, findKObj_none, findKObj_isNone, findKObj_uniq, updKObj_mem, updKObj_same, updKObj_other, updKObj_memk, countAllocated_updKObj, countAllocated_findKObj_le, updKObj_length, NoDupKObjs_updKObj, countAllocated_append, NoDupKObjs_append, NoDupNat_append, NoDupNat_app, NoDupKObjs_cat_idx, NoDupNat_cat, findKObj_gs, findKObj_gn, countAllocated_app_add, NoDupKObjs_ap_id, NoDupKObjs_updKObj_id, countAllocated_findKObj_fle]; done)
  · grind [ValidKfence, stepKfence, poolPages, objPage, isGuardPage, mkSeq, mkInitObjs, findKObj, updKObj, countAllocated, NoDupNat, NoDupKObjs, findKObj_mem, findKObj_none, findKObj_isNone, findKObj_uniq, updKObj_mem, updKObj_same, updKObj_other, updKObj_memk, countAllocated_updKObj, countAllocated_findKObj_le, updKObj_length, NoDupKObjs_updKObj, countAllocated_append, NoDupKObjs_append, NoDupNat_append, NoDupNat_app, NoDupKObjs_cat_idx, NoDupNat_cat, findKObj_gs, findKObj_gn, countAllocated_app_add, NoDupKObjs_ap_id, NoDupKObjs_updKObj_id, countAllocated_findKObj_fle]
  · grind [ValidKfence, stepKfence, poolPages, objPage, isGuardPage, mkSeq, mkInitObjs, findKObj, updKObj, countAllocated, NoDupNat, NoDupKObjs, findKObj_mem, findKObj_none, findKObj_isNone, findKObj_uniq, updKObj_mem, updKObj_same, updKObj_other, updKObj_memk, countAllocated_updKObj, countAllocated_findKObj_le, updKObj_length, NoDupKObjs_updKObj, countAllocated_append, NoDupKObjs_append, NoDupNat_append, NoDupNat_app, NoDupKObjs_cat_idx, NoDupNat_cat, findKObj_gs, findKObj_gn, countAllocated_app_add, NoDupKObjs_ap_id, NoDupKObjs_updKObj_id, countAllocated_findKObj_fle]
  · (simp_all [poolPages, objPage, isGuardPage, mkSeq, mkInitObjs, findKObj, updKObj, countAllocated, initKfence, stepKfence, runKfence, NoDupNat, NoDupKObjs, ValidKfence, kfenceWitnessTrace, findKObj_mem, findKObj_none, findKObj_isNone, findKObj_uniq, updKObj_mem, updKObj_same, updKObj_other, updKObj_memk, countAllocated_updKObj, countAllocated_findKObj_le, updKObj_length, NoDupKObjs_updKObj, countAllocated_append, NoDupKObjs_append, NoDupNat_append, NoDupNat_app, NoDupKObjs_cat_idx, NoDupNat_cat, findKObj_gs, findKObj_gn, countAllocated_app_add, NoDupKObjs_ap_id, NoDupKObjs_updKObj_id, countAllocated_findKObj_fle]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
