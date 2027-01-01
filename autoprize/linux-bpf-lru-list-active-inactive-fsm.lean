/-
  AutoPrize (autoprize.org), problem linux-bpf-lru-list-active-inactive-fsm
  Accepted 2026-12-31, proof id 59645, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasNat_iff (k : Nat) (l : List Nat) : hasNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_f (k : Nat) (l : List Nat) (h : hasNat k l = false) : k ∉ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_app (k : Nat) (l m : List Nat) : hasNat k (l ++ m) = (hasNat k l || hasNat k m) := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem allUnref_mem (l : List LruNode) (e : LruNode) (h : allUnref l) (hm : e ∈ l) : e.ref = false := by
  induction l <;> first | grind [allUnref] | grind (splits := 20) [allUnref, Option.isSome]
theorem allUnref_append (l m : List LruNode) : allUnref (l ++ m) ↔ allUnref l ∧ allUnref m := by
  induction l <;> first | grind [allUnref] | grind (splits := 20) [allUnref, Option.isSome]
theorem setRefNode_len_le (nid : Nat) (l : List LruNode) : (setRefNode nid l).length ≤ l.length := by
  induction l <;> first | grind [setRefNode] | grind (splits := 20) [setRefNode, Option.isSome]
theorem setRefNode_len_eq (nid : Nat) (l : List LruNode) : (setRefNode nid l).length = l.length := by
  induction l <;> first | grind [setRefNode] | grind (splits := 20) [setRefNode, Option.isSome]
theorem allUnref_cat (l m : List LruNode) : allUnref (l ++ m) ↔ allUnref l ∧ allUnref m := by
  induction l <;> first | grind [allUnref] | grind (splits := 20) [allUnref, Option.isSome]
theorem noDupNat_cat (l m : List Nat) : noDupNat (l ++ m) ↔ noDupNat l ∧ noDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDupNat, hasNat_iff] | grind (splits := 20) [noDupNat, hasNat_iff, Option.isSome]
theorem allUnref_gp  (l : List LruNode) (x : LruNode) (h : allUnref l) (hm : x ∈ l) : (x.ref = false) := by
  induction l <;> first | grind [allUnref] | grind (splits := 20) [allUnref, Option.isSome]
theorem hasNat_mt (k : Nat) (l : List Nat) : hasNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_app_or (x : Nat) (l m : List Nat) : hasNat x (l ++ m) = (hasNat x l || hasNat x m) := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hm (x : Nat) (l : List Nat) : hasNat x l = false ↔ x ∉ l := by
  induction l with
  | nil => simp [hasNat]
  | cons a t ih => simp only [hasNat, List.mem_cons, not_or]; split
                   · rename_i c; simp at c; simp [c]
                   · rename_i c; simp at c; rw [ih]; exact ⟨fun h => ⟨fun e => c e.symm, h⟩, fun h => h.2⟩
theorem nd (l : List Nat) : noDupNat l ↔ ∀ a, l.count a ≤ 1 := by
  rw [← List.nodup_iff_count]
  induction l with
  | nil => simp [noDupNat]
  | cons a t ih => simp only [noDupNat, List.nodup_cons, ih, hm]
theorem pc (l : List LruNode) : ∀ x r, popLast l = some (x, r) → l.length = r.length + 1 ∧ ∀ a, (nodeIds l).count a = (nodeIds r).count a + if x.nid == a then 1 else 0 := by
  induction l with
  | nil => intro x r h; simp [popLast] at h
  | cons b t ih =>
    intro x r h
    cases t with
    | nil => simp [popLast] at h; obtain ⟨rfl, rfl⟩ := h; simp [nodeIds, List.count_cons]
    | cons c t =>
      simp only [popLast] at h ih
      split at h
      · simp at h
      · rename_i l' r' e
        simp at h; obtain ⟨rfl, rfl⟩ := h
        have := ih _ _ e
        refine ⟨by simp only [List.length_cons] at this ⊢; omega, ?_⟩
        intro a; have := this.2 a
        simp only [nodeIds, List.count_cons] at this ⊢; omega
theorem pn (l : List LruNode) (h : popLast l = none) : l = [] := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    cases t with
    | nil => simp [popLast] at h
    | cons c t =>
      simp only [popLast] at h ih; split at h
      · rename_i e; exact absurd (ih e) (by simp)
      · simp at h
theorem rc (n : Nat) (l : List LruNode) : ∀ x r, removeNode n l = some (x, r) → l.length = r.length + 1 ∧ ∀ a, (nodeIds l).count a = (nodeIds r).count a + if x.nid == a then 1 else 0 := by
  induction l with
  | nil => intro x r h; simp [removeNode] at h
  | cons b t ih =>
    intro x r h
    simp only [removeNode] at h; split at h
    · simp at h; obtain ⟨rfl, rfl⟩ := h; simp [nodeIds, List.count_cons]
    · split at h
      · simp at h
      · rename_i l' r' e
        simp at h; obtain ⟨rfl, rfl⟩ := h
        have := ih _ _ e
        refine ⟨by simp only [List.length_cons]; omega, ?_⟩
        intro a; have := this.2 a
        simp only [nodeIds, List.count_cons]; omega
theorem si (n : Nat) (l : List LruNode) : nodeIds (setRefNode n l) = nodeIds l ∧ (setRefNode n l).length = l.length := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a t ih => simp only [setRefNode, nodeIds, ih.1, List.length_cons, ih.2, and_true]; split <;> rfl
theorem vl (s : LruState) : ValidLru s ↔ (∀ a, (nodeIds s.free).count a + (nodeIds s.inactive).count a + (nodeIds s.active).count a ≤ 1) ∧ s.free.length + s.inactive.length + s.active.length = s.totalNodes ∧ allUnref s.free := by
  simp only [ValidLru, nd, List.count_append]
theorem step_ok (s : LruState) (op : LruOp) (h : ValidLru s) : ValidLru (stepLru s op) := by
  have h0 := h
  rw [vl] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  cases op with
  | alloc =>
    simp only [stepLru]; split
    · rename_i x r e; rw [e] at h1 h2 h3
      refine ⟨fun a => ?_, ?_, h3.2⟩
      · have := h1 a; simp only [nodeIds, List.count_cons] at this ⊢; omega
      · simp only [List.length_cons] at h2 ⊢; omega
    · rename_i e; split
      · rename_i x r q; have p := pc _ _ _ q
        refine ⟨fun a => ?_, ?_, h3⟩
        · have := h1 a; have := p.2 a; simp only [nodeIds, List.count_cons]; omega
        · simp only [List.length_cons]; omega
      · rename_i q; have z := pn _ q; split
        · rename_i x r q2; have p := pc _ _ _ q2
          refine ⟨fun a => ?_, ?_, h3⟩
          · have h9 := h1 a; have := p.2 a; rw [z] at h9; simp only [nodeIds, List.count_cons, List.count_nil] at h9 ⊢; omega
          · rw [z] at h2; simp only [List.length_cons, List.length_nil] at h2 ⊢; omega
        · exact ⟨h1, h2, h3⟩
  | touch n =>
    simp only [stepLru]; split
    · refine ⟨fun a => ?_, ?_, h3⟩
      · dsimp only; rw [(si n _).1]; exact h1 a
      · dsimp only; rw [(si n _).2]; exact h2
    · split
      · refine ⟨fun a => ?_, ?_, h3⟩
        · dsimp only; rw [(si n _).1]; exact h1 a
        · dsimp only; rw [(si n _).2]; exact h2
      · exact ⟨h1, h2, h3⟩
  | rotateInactive =>
    simp only [stepLru]; split
    · exact ⟨h1, h2, h3⟩
    · rename_i x r q; have p := pc _ _ _ q
      split
      · refine ⟨fun a => ?_, ?_, h3⟩
        · have := h1 a; have := p.2 a; simp only [nodeIds, List.count_cons]; omega
        · simp only [List.length_cons]; omega
      · refine ⟨fun a => ?_, ?_, ⟨rfl, h3⟩⟩
        · have := h1 a; have := p.2 a; simp only [nodeIds, List.count_cons]; omega
        · simp only [List.length_cons]; omega
  | demoteActive =>
    simp only [stepLru]; split
    · exact ⟨h1, h2, h3⟩
    · rename_i x r q; have p := pc _ _ _ q
      refine ⟨fun a => ?_, ?_, h3⟩
      · have := h1 a; have := p.2 a; simp only [nodeIds, List.count_cons]; omega
      · simp only [List.length_cons]; omega
  | freeNode n =>
    simp only [stepLru]; split
    · rename_i x r q; have p := rc _ _ _ _ q
      refine ⟨fun a => ?_, ?_, ⟨rfl, h3⟩⟩
      · have := h1 a; have := p.2 a; simp only [nodeIds, List.count_cons]; omega
      · simp only [List.length_cons]; omega
    · split
      · rename_i x r q; have p := rc _ _ _ _ q
        refine ⟨fun a => ?_, ?_, ⟨rfl, h3⟩⟩
        · have := h1 a; have := p.2 a; simp only [nodeIds, List.count_cons]; omega
        · simp only [List.length_cons]; omega
      · exact ⟨h1, h2, h3⟩
theorem ini (n : Nat) : ∀ i, (∀ a, (nodeIds (mkFreeNodes i n)).count a ≤ (if i ≤ a then 1 else 0)) ∧ (mkFreeNodes i n).length = n ∧ allUnref (mkFreeNodes i n) := by
  induction n with
  | zero => intro i; exact ⟨fun a => by simp [mkFreeNodes, nodeIds], rfl, trivial⟩
  | succ n ih =>
    intro i; have := ih (i + 1)
    refine ⟨fun a => ?_, by simp [mkFreeNodes, this.2.1], rfl, this.2.2⟩
    have := this.1 a
    simp only [mkFreeNodes, nodeIds, List.count_cons]
    by_cases c : i = a
    · subst c; have z : ¬ (i + 1 ≤ i) := by omega
      rw [if_neg z] at this; simp; omega
    · have : (i == a) = false := by simpa using c
      rw [this]; by_cases z : i ≤ a
      · rw [if_pos z]; have : i + 1 ≤ a := by omega
        simp_all
      · have : ¬ (i + 1 ≤ a) := by omega
        simp_all
theorem inv (n : Nat) : ValidLru (initLru n) := by
  rw [vl]; have := ini n 0
  refine ⟨fun a => ?_, ?_, this.2.2⟩
  · have := this.1 a; simp [initLru, nodeIds] at this ⊢; exact this
  · simp [initLru, this.2.1]
theorem al (s : LruState) (h : ValidLru s) (h1 : 1 ≤ s.totalNodes) : (stepLru s .alloc).allocs = s.allocs + 1 ∧ (stepLru s .alloc).allocFails = s.allocFails := by
  simp only [stepLru]; split
  · exact ⟨rfl, rfl⟩
  · rename_i e; split
    · exact ⟨rfl, rfl⟩
    · rename_i q; have z := pn _ q; split
      · exact ⟨rfl, rfl⟩
      · rename_i q2; have z2 := pn _ q2
        have := h.2.1; rw [e, z, z2] at this; simp at this; omega
--nohint hm
--nohint nd
--nohint pc
--nohint pn
--nohint rc
--nohint vl
--nohint ini


theorem run_ok (ops : List LruOp) : ∀ s, ValidLru s → ValidLru (runLru s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (n : Nat) : ValidLru (initLru n) := by
  first | (simp [ValidLru, initLru, hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al]; done) | grind [ValidLru, initLru, hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al] | (simp [ValidLru, initLru, hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al]; omega)
theorem reach_ok (n : Nat) (ops : List LruOp) : ValidLru (runLru (initLru n) ops) := run_ok ops _ (init_ok n)
grind_pattern reach_ok => runLru (initLru n) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidLru, initLru, hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al]; done) | grind [ValidLru, initLru, hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al] | (simp [ValidLru, initLru, hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al]; omega))
  · (simp_all [hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, initLru, stepLru, runLru, ValidLru, lruWitnessOps, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al]; done)
  · (simp_all [hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, initLru, stepLru, runLru, ValidLru, lruWitnessOps, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al]; done)
  · (simp_all [hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, initLru, stepLru, runLru, ValidLru, lruWitnessOps, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al]; done)
  · (simp_all [hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, initLru, stepLru, runLru, ValidLru, lruWitnessOps, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al]; done)
  · (simp_all [hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, initLru, stepLru, runLru, ValidLru, lruWitnessOps, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al]; done)
  · (simp_all [hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, initLru, stepLru, runLru, ValidLru, lruWitnessOps, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al]; done)
  · (simp_all [hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, initLru, stepLru, runLru, ValidLru, lruWitnessOps, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al]; done)
  · (simp_all [hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, initLru, stepLru, runLru, ValidLru, lruWitnessOps, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al]; done)
  · grind [ValidLru, stepLru, hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al]
  · grind [ValidLru, stepLru, hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al]
  · grind [ValidLru, stepLru, hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al]
  · grind [ValidLru, stepLru, hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al]
  · grind [ValidLru, stepLru, hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLru]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLru]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLru]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLru]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLru]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLru]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLru]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLru]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLru]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLru]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLru]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLru]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLru]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLru]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLru]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLru]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al]))
  · (with_reducible apply run_ok; first | (simp [ValidLru, initLru, hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al]; done) | grind [ValidLru, initLru, hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al] | (simp [ValidLru, initLru, hasNat, noDupNat, nodeIds, allUnref, mkFreeNodes, popLast, setRefNode, removeNode, hasNat_iff, hasNat_f, hasNat_app, allUnref_mem, allUnref_append, setRefNode_len_le, setRefNode_len_eq, allUnref_cat, noDupNat_cat, allUnref_gp, hasNat_mt, hasNat_app_or, si, inv, al]; omega))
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
  · decide +kernel
