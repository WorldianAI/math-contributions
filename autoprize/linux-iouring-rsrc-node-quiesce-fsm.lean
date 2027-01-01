/-
  AutoPrize (autoprize.org), problem linux-iouring-rsrc-node-quiesce-fsm
  Accepted 2026-12-31, proof id 59716, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findNode_mem (k : Nat) (l : List QuiesceNode) (e : QuiesceNode) (h : findNode k l = some e) : e ∈ l ∧ e.nodeId = k := by
  induction l <;> first | grind [findNode] | grind (splits := 20) [findNode, Option.isSome]
theorem findNode_none (k : Nat) (l : List QuiesceNode) (h : findNode k l = none) : ∀ e ∈ l, e.nodeId ≠ k := by
  induction l <;> first | grind [findNode] | grind (splits := 20) [findNode, Option.isSome]
theorem findNode_isNone (k : Nat) (l : List QuiesceNode) (h : (findNode k l).isSome = false) : findNode k l = none := by
  induction l <;> first | grind [findNode, Option.isSome] | grind (splits := 20) [findNode, Option.isSome, Option.isSome]
theorem findNode_uniq (l : List QuiesceNode) (e : QuiesceNode) (hn : NoDupNodeId l) (h : e ∈ l) : findNode e.nodeId l = some e := by
  induction l <;> first | grind [findNode, NoDupNodeId] | grind (splits := 20) [findNode, NoDupNodeId, Option.isSome]
theorem sumRetired_findNode_le (k : Nat) (l : List QuiesceNode) (e : QuiesceNode) (h : findNode k l = some e) : (e.retiredRsrcs) ≤ sumRetired l := by
  induction l <;> first | grind [findNode, sumRetired] | grind (splits := 20) [findNode, sumRetired, Option.isSome]
theorem sumRefs_findNode_le (k : Nat) (l : List QuiesceNode) (e : QuiesceNode) (h : findNode k l = some e) : (e.refs) ≤ sumRefs l := by
  induction l <;> first | grind [findNode, sumRefs] | grind (splits := 20) [findNode, sumRefs, Option.isSome]
theorem sumRetired_append (l m : List QuiesceNode) : sumRetired (l ++ m) = sumRetired l + sumRetired m := by
  induction l <;> first | grind [sumRetired] | grind (splits := 20) [sumRetired, Option.isSome]
theorem sumRefs_append (l m : List QuiesceNode) : sumRefs (l ++ m) = sumRefs l + sumRefs m := by
  induction l <;> first | grind [sumRefs] | grind (splits := 20) [sumRefs, Option.isSome]
theorem NoDupNodeId_append (l : List QuiesceNode) (a : QuiesceNode) (h : NoDupNodeId l) (h2 : ∀ x ∈ l, x.nodeId ≠ a.nodeId) : NoDupNodeId (l ++ [a]) := by
  induction l <;> first | grind [NoDupNodeId] | grind (splits := 20) [NoDupNodeId, Option.isSome]
theorem decOrRemoveNode_len_le (nid : Nat) (l : List QuiesceNode) : (decOrRemoveNode nid l).length ≤ l.length := by
  induction l <;> first | grind [decOrRemoveNode] | grind (splits := 20) [decOrRemoveNode, Option.isSome]
theorem sumRetired_decOrRemoveNode_le (nid : Nat) (l : List QuiesceNode) : sumRetired (decOrRemoveNode nid l) ≤ sumRetired l := by
  induction l <;> first | grind [decOrRemoveNode, sumRetired] | grind (splits := 20) [decOrRemoveNode, sumRetired, Option.isSome]
theorem sumRefs_decOrRemoveNode_le (nid : Nat) (l : List QuiesceNode) : sumRefs (decOrRemoveNode nid l) ≤ sumRefs l := by
  induction l <;> first | grind [decOrRemoveNode, sumRefs] | grind (splits := 20) [decOrRemoveNode, sumRefs, Option.isSome]
theorem decOrRemoveNode_key (nid : Nat) (l : List QuiesceNode) (x : QuiesceNode) (h : x ∈ decOrRemoveNode nid l) : ∃ y ∈ l, y.nodeId = x.nodeId := by
  induction l <;> first | grind [decOrRemoveNode] | grind (splits := 20) [decOrRemoveNode, Option.isSome]
theorem NoDupNodeId_decOrRemoveNode_p (nid : Nat) (l : List QuiesceNode) (h : NoDupNodeId l) : NoDupNodeId (decOrRemoveNode nid l) := by
  induction l <;> first | grind [decOrRemoveNode, NoDupNodeId, decOrRemoveNode_key] | grind (splits := 20) [decOrRemoveNode, NoDupNodeId, decOrRemoveNode_key, Option.isSome]
theorem NoDupNodeId_cat_nodeId (l m : List QuiesceNode) : NoDupNodeId (l ++ m) ↔ NoDupNodeId l ∧ NoDupNodeId m ∧ ∀ x ∈ l, ∀ y ∈ m, x.nodeId ≠ y.nodeId := by
  induction l <;> first | grind [NoDupNodeId] | grind (splits := 20) [NoDupNodeId, Option.isSome]
theorem findNode_gs (nid : Nat) (l : List QuiesceNode) (x : QuiesceNode) (h : findNode nid l = some x) : x ∈ l ∧ (x.nodeId == nid) := by
  induction l <;> first | grind [findNode] | grind (splits := 20) [findNode, Option.isSome]
theorem findNode_gn (nid : Nat) (l : List QuiesceNode) (h : findNode nid l = none) : ∀ x ∈ l, ¬(x.nodeId == nid) := by
  induction l <;> first | grind [findNode] | grind (splits := 20) [findNode, Option.isSome]
theorem sumRetired_app_add  (l m : List QuiesceNode) : sumRetired  (l ++ m) = sumRetired  l + sumRetired  m := by
  induction l <;> first | grind [sumRetired] | grind (splits := 20) [sumRetired, Option.isSome]
theorem sumRefs_app_add  (l m : List QuiesceNode) : sumRefs  (l ++ m) = sumRefs  l + sumRefs  m := by
  induction l <;> first | grind [sumRefs] | grind (splits := 20) [sumRefs, Option.isSome]
theorem decOrRemoveNode_idn (k : Nat) (l : List QuiesceNode) (h : ∀ e ∈ l, e.nodeId ≠ k) : decOrRemoveNode k l = l := by
  induction l <;> first | grind [decOrRemoveNode] | grind (splits := 20) [decOrRemoveNode, Option.isSome]
theorem NoDupNodeId_n_hh (l : List QuiesceNode) : (NoDupNodeId l) ↔ (l.map (·.nodeId)).Nodup := by
  induction l with
  | nil => simp [NoDupNodeId]
  | cons a0 t ih => simp only [NoDupNodeId, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupNodeId_ap_id (a : QuiesceNode) (l : List QuiesceNode) (h : NoDupNodeId l) (h2 : ∀ x ∈ l, x.nodeId ≠ a.nodeId) : NoDupNodeId (l ++ [a]) := by
  rw [NoDupNodeId_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem decOrRemoveNode_nodeId_s_hh (nid : Nat) (l : List QuiesceNode) : ((decOrRemoveNode nid l).map (·.nodeId)).Sublist (l.map (·.nodeId)) := by
  induction l with
  | nil => simp [decOrRemoveNode]
  | cons a0 t ih =>
    simp only [decOrRemoveNode, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNodeId_decOrRemoveNode_id (nid : Nat) (l : List QuiesceNode) (h : NoDupNodeId l) : NoDupNodeId (decOrRemoveNode nid l) := by
  rw [NoDupNodeId_n_hh] at h ⊢; exact h.sublist (decOrRemoveNode_nodeId_s_hh nid l)
theorem sumRetired_findNode_fle  (k0 : Nat) (l0 : List QuiesceNode) (e0 : QuiesceNode) (h : findNode k0 l0 = some e0) : e0.retiredRsrcs ≤ sumRetired l0 := by
  induction l0 with
  | nil => simp [findNode] at h
  | cons a0 t0 ih =>
    simp only [findNode] at h; split at h
    · cases h; simp only [sumRetired]; omega
    · have := ih h; simp only [sumRetired]; omega
theorem sumRefs_findNode_fle  (k0 : Nat) (l0 : List QuiesceNode) (e0 : QuiesceNode) (h : findNode k0 l0 = some e0) : e0.refs ≤ sumRefs l0 := by
  induction l0 with
  | nil => simp [findNode] at h
  | cons a0 t0 ih =>
    simp only [findNode] at h; split at h
    · cases h; simp only [sumRefs]; omega
    · have := ih h; simp only [sumRefs]; omega
theorem sl (i : Nat) (v : Option Nat) (l : List (Option Nat)) : (setSlot i v l).length = l.length := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons a t ih => cases i <;> simp [setSlot, ih]
theorem cl (l : List (Option Nat)) : countSome l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a t ih => cases a <;> simp only [countSome, List.length_cons] <;> omega
theorem s1 (i r : Nat) (l : List (Option Nat)) (h : getSlot i l = some none) : countSome (setSlot i (some r) l) = countSome l + 1 ∧ countSome l + 1 ≤ l.length := by
  induction l generalizing i with
  | nil => cases i <;> simp [getSlot] at h
  | cons a t ih =>
    cases i with
    | zero => simp only [getSlot, Option.some.injEq] at h; subst h; have := cl t; simp only [setSlot, countSome, List.length_cons]; omega
    | succ i => simp only [getSlot] at h; have := ih i h; cases a <;> simp only [setSlot, countSome, List.length_cons] <;> omega
theorem s1b (i : Nat) (l : List (Option Nat)) (h : getSlot i l = some none) : countSome l + 1 ≤ l.length := (s1 i 0 l h).2
theorem s2 (i r v : Nat) (l : List (Option Nat)) (h : getSlot i l = some (some v)) : countSome (setSlot i (some r) l) = countSome l := by
  induction l generalizing i with
  | nil => cases i <;> simp [getSlot] at h
  | cons a t ih =>
    cases i with
    | zero => simp only [getSlot, Option.some.injEq] at h; subst h; simp only [setSlot, countSome]
    | succ i => simp only [getSlot] at h; have := ih i h; cases a <;> simp only [setSlot, countSome] <;> omega
theorem s3 (i v : Nat) (l : List (Option Nat)) (h : getSlot i l = some (some v)) : countSome (setSlot i none l) + 1 = countSome l := by
  induction l generalizing i with
  | nil => cases i <;> simp [getSlot] at h
  | cons a t ih =>
    cases i with
    | zero => simp only [getSlot, Option.some.injEq] at h; subst h; simp only [setSlot, countSome]; omega
    | succ i => simp only [getSlot] at h; have := ih i h; cases a <;> simp only [setSlot, countSome] <;> omega
theorem dm (k : Nat) (l : List QuiesceNode) (x : QuiesceNode) (h : x ∈ decOrRemoveNode k l) : (∃ y ∈ l, y.nodeId = x.nodeId ∧ y.retiredRsrcs = x.retiredRsrcs ∧ (0 < y.refs → 0 < x.refs)) := by
  induction l with
  | nil => simp [decOrRemoveNode] at h
  | cons a t ih =>
    simp only [decOrRemoveNode] at h; split at h
    · split at h
      · exact ⟨x, by simp [h], rfl, rfl, id⟩
      · rcases List.mem_cons.1 h with h | h
        · subst h; exact ⟨a, by simp, rfl, rfl, fun _ => by dsimp only; omega⟩
        · exact ⟨x, by simp [h], rfl, rfl, id⟩
    · rcases List.mem_cons.1 h with h | h
      · subst h; exact ⟨x, by simp, rfl, rfl, id⟩
      · obtain ⟨y, h1, h2⟩ := ih h; exact ⟨y, by simp [h1], h2⟩
theorem dn (k : Nat) (l : List QuiesceNode) (h : NoDupNodeId l) : NoDupNodeId (decOrRemoveNode k l) := by
  induction l with
  | nil => exact h
  | cons a t ih =>
    simp only [decOrRemoveNode]; split
    · split
      · exact h.2
      · exact h
    · refine ⟨fun x hx => ?_, ih h.2⟩; obtain ⟨y, h1, h2, _⟩ := dm _ _ _ hx; rw [← h2]; exact h.1 y h1
theorem d1 (k : Nat) (l : List QuiesceNode) (n : QuiesceNode) (h : findNode k l = some n) (hn : n.refs ≤ 1) : sumRetired (decOrRemoveNode k l) + n.retiredRsrcs = sumRetired l ∧ sumRefs (decOrRemoveNode k l) + n.refs = sumRefs l ∧ (decOrRemoveNode k l).length + 1 = l.length := by
  induction l with
  | nil => simp [findNode] at h
  | cons a t ih =>
    simp only [findNode] at h; simp only [decOrRemoveNode]; split at h
    · rename_i c; cases h; simp only [c, hn, if_true, true_and, and_true, sumRetired, sumRefs, List.length_cons]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, sumRetired, sumRefs, List.length_cons]; omega
theorem d2 (k : Nat) (l : List QuiesceNode) (n : QuiesceNode) (h : findNode k l = some n) (hn : ¬ n.refs ≤ 1) : sumRetired (decOrRemoveNode k l) = sumRetired l ∧ sumRefs (decOrRemoveNode k l) + 1 = sumRefs l ∧ (decOrRemoveNode k l).length = l.length := by
  induction l with
  | nil => simp [findNode] at h
  | cons a t ih =>
    simp only [findNode] at h; simp only [decOrRemoveNode]; split at h
    · rename_i c; cases h; simp only [c, hn, if_true, if_false, true_and, and_true, sumRetired, sumRefs, List.length_cons]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, sumRetired, sumRefs, List.length_cons]; omega
theorem fm (k : Nat) (l : List QuiesceNode) (n : QuiesceNode) (h : findNode k l = some n) : n ∈ l ∧ n.nodeId = k := by
  induction l with
  | nil => simp [findNode] at h
  | cons a t ih => simp only [findNode] at h; split at h <;> grind
theorem c00 (n : Nat) : countSome (List.replicate n none) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, countSome, ih]
--nohint cl

theorem step_ok (s : RsrcState) (op : RsrcOp) (h : ValidRsrc s) : ValidRsrc (stepRsrc s op) := by
  simp only [ValidRsrc] at h
  cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRsrc]); (repeat' apply And.intro) <;> first | omega | grind [ValidRsrc, getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, NoDupNodeId, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00] | grind (splits := 20) [ValidRsrc, Option.isSome, getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, NoDupNodeId, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidRsrc, getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, NoDupNodeId, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00]) | ((skip) <;> grind [ValidRsrc, Option.isSome, getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, NoDupNodeId, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00]) | (simp_all [Option.isSome]; grind [getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, NoDupNodeId, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00]) | grind (splits := 25) (ematch := 10) [ValidRsrc, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, NoDupNodeId, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00]))
theorem run_ok (ops : List RsrcOp) : ∀ s, ValidRsrc s → ValidRsrc (runRsrc s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (tSz : Nat) : ValidRsrc (initRsrc tSz) := by
  first | (simp [ValidRsrc, initRsrc, getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, NoDupNodeId, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00]; done) | grind [ValidRsrc, initRsrc, getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, NoDupNodeId, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00] | (simp [ValidRsrc, initRsrc, getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, NoDupNodeId, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00]; omega)
theorem reach_ok (tSz : Nat) (ops : List RsrcOp) : ValidRsrc (runRsrc (initRsrc tSz) ops) := run_ok ops _ (init_ok tSz)
grind_pattern reach_ok => runRsrc (initRsrc tSz) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRsrc, initRsrc, getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, NoDupNodeId, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00]; done) | grind [ValidRsrc, initRsrc, getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, NoDupNodeId, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00] | (simp [ValidRsrc, initRsrc, getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, NoDupNodeId, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, NoDupNodeId, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | rfl | grind [getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, NoDupNodeId, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, NoDupNodeId, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | rfl | grind [getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, NoDupNodeId, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, NoDupNodeId, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | rfl | grind [getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, NoDupNodeId, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, NoDupNodeId, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | rfl | grind [getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, NoDupNodeId, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, NoDupNodeId, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | rfl | grind [getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, NoDupNodeId, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, NoDupNodeId, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | rfl | grind [getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, NoDupNodeId, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, NoDupNodeId, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | rfl | grind [getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, NoDupNodeId, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00]))
  · (simp_all [getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, initRsrc, stepRsrc, runRsrc, NoDupNodeId, ValidRsrc, rsrcWitnessTrace, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00]; done)
  · (simp_all [getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, initRsrc, stepRsrc, runRsrc, NoDupNodeId, ValidRsrc, rsrcWitnessTrace, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00]; done)
  · (simp_all [getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, initRsrc, stepRsrc, runRsrc, NoDupNodeId, ValidRsrc, rsrcWitnessTrace, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00]; done)
  · ((try simp only [stepRsrc]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidRsrc, stepRsrc, getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, NoDupNodeId, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00])
  · ((try simp only [stepRsrc]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidRsrc, stepRsrc, getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, NoDupNodeId, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00])
  · ((try simp only [stepRsrc]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidRsrc, stepRsrc, getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, NoDupNodeId, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00])
  · ((try simp only [stepRsrc]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidRsrc, stepRsrc, getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, NoDupNodeId, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00])
  · (simp_all [getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, initRsrc, stepRsrc, runRsrc, NoDupNodeId, ValidRsrc, rsrcWitnessTrace, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00]; done)
  · (simp_all [getSlot, setSlot, countSome, findNode, decOrRemoveNode, sumRetired, sumRefs, initRsrc, stepRsrc, runRsrc, NoDupNodeId, ValidRsrc, rsrcWitnessTrace, findNode_mem, findNode_none, findNode_isNone, findNode_uniq, sumRetired_findNode_le, sumRefs_findNode_le, sumRetired_append, sumRefs_append, NoDupNodeId_append, decOrRemoveNode_len_le, sumRetired_decOrRemoveNode_le, sumRefs_decOrRemoveNode_le, decOrRemoveNode_key, NoDupNodeId_decOrRemoveNode_p, NoDupNodeId_cat_nodeId, findNode_gs, findNode_gn, sumRetired_app_add, sumRefs_app_add, decOrRemoveNode_idn, NoDupNodeId_ap_id, NoDupNodeId_decOrRemoveNode_id, sumRetired_findNode_fle, sumRefs_findNode_fle, sl, s1, s1b, s2, s3, dm, dn, d1, d2, fm, c00]; done)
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
