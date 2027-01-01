/-
  AutoPrize (autoprize.org), problem linux-mm-ksm-merge-cow-break-sharing-cap-safety
  Accepted 2026-12-31, proof id 59718, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findKsmNode_mem (k : Nat) (l : List KsmNode) (e : KsmNode) (h : findKsmNode k l = some e) : e ∈ l ∧ e.nodeId = k := by
  induction l <;> first | grind [findKsmNode] | grind (splits := 20) [findKsmNode, Option.isSome]
theorem findKsmNode_none (k : Nat) (l : List KsmNode) (h : findKsmNode k l = none) : ∀ e ∈ l, e.nodeId ≠ k := by
  induction l <;> first | grind [findKsmNode] | grind (splits := 20) [findKsmNode, Option.isSome]
theorem findKsmNode_isNone (k : Nat) (l : List KsmNode) (h : (findKsmNode k l).isSome = false) : findKsmNode k l = none := by
  induction l <;> first | grind [findKsmNode, Option.isSome] | grind (splits := 20) [findKsmNode, Option.isSome, Option.isSome]
theorem findKsmNode_uniq (l : List KsmNode) (e : KsmNode) (hn : NoDupKsmNodes l) (h : e ∈ l) : findKsmNode e.nodeId l = some e := by
  induction l <;> first | grind [findKsmNode, NoDupKsmNodes] | grind (splits := 20) [findKsmNode, NoDupKsmNodes, Option.isSome]
theorem updKsmNode_mem (k : Nat) (fn : KsmNode → KsmNode) (l : List KsmNode) (x : KsmNode) (h : x ∈ updKsmNode k fn l) : x ∈ l ∨ ∃ e, findKsmNode k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findKsmNode, updKsmNode] | grind (splits := 20) [findKsmNode, updKsmNode, Option.isSome]
theorem updKsmNode_same (k : Nat) (fn : KsmNode → KsmNode) (l : List KsmNode) (hf : ∀ e, (fn e).nodeId = e.nodeId) : findKsmNode k (updKsmNode k fn l) = (findKsmNode k l).map fn := by
  induction l <;> first | grind [findKsmNode, updKsmNode] | grind (splits := 20) [findKsmNode, updKsmNode, Option.isSome]
theorem updKsmNode_other (k j : Nat) (fn : KsmNode → KsmNode) (l : List KsmNode) (hf : ∀ e, (fn e).nodeId = e.nodeId) (h : j ≠ k) : findKsmNode j (updKsmNode k fn l) = findKsmNode j l := by
  induction l <;> first | grind [findKsmNode, updKsmNode] | grind (splits := 20) [findKsmNode, updKsmNode, Option.isSome]
theorem updKsmNode_memk (k : Nat) (fn : KsmNode → KsmNode) (l : List KsmNode) (x : KsmNode) (hf : ∀ e, (fn e).nodeId = e.nodeId) (hn : NoDupKsmNodes l) (h : x ∈ updKsmNode k fn l) : (x ∈ l ∧ x.nodeId ≠ k) ∨ ∃ e, findKsmNode k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findKsmNode, updKsmNode, NoDupKsmNodes, updKsmNode_mem, findKsmNode_mem] | grind (splits := 20) [findKsmNode, updKsmNode, NoDupKsmNodes, updKsmNode_mem, findKsmNode_mem, Option.isSome]
theorem countAliveKsmNodes_updKsmNode (k : Nat) (fn : KsmNode → KsmNode) (l : List KsmNode) (e : KsmNode) (h : findKsmNode k l = some e) : countAliveKsmNodes (updKsmNode k fn l) + ((if e.alive then 1 else 0)) = countAliveKsmNodes l + ((if (fn e).alive then 1 else 0)) := by
  induction l <;> first | grind [findKsmNode, updKsmNode, countAliveKsmNodes] | grind (splits := 20) [findKsmNode, updKsmNode, countAliveKsmNodes, Option.isSome]
theorem sumKsmSharing_updKsmNode (k : Nat) (fn : KsmNode → KsmNode) (l : List KsmNode) (e : KsmNode) (h : findKsmNode k l = some e) : sumKsmSharing (updKsmNode k fn l) + (e.sharing) = sumKsmSharing l + ((fn e).sharing) := by
  induction l <;> first | grind [findKsmNode, updKsmNode, sumKsmSharing] | grind (splits := 20) [findKsmNode, updKsmNode, sumKsmSharing, Option.isSome]
theorem countAliveKsmNodes_findKsmNode_le (k : Nat) (l : List KsmNode) (e : KsmNode) (h : findKsmNode k l = some e) : ((if e.alive then 1 else 0)) ≤ countAliveKsmNodes l := by
  induction l <;> first | grind [findKsmNode, countAliveKsmNodes] | grind (splits := 20) [findKsmNode, countAliveKsmNodes, Option.isSome]
theorem sumKsmSharing_findKsmNode_le (k : Nat) (l : List KsmNode) (e : KsmNode) (h : findKsmNode k l = some e) : (e.sharing) ≤ sumKsmSharing l := by
  induction l <;> first | grind [findKsmNode, sumKsmSharing] | grind (splits := 20) [findKsmNode, sumKsmSharing, Option.isSome]
theorem updKsmNode_length (k : Nat) (fn : KsmNode → KsmNode) (l : List KsmNode) : (updKsmNode k fn l).length = l.length := by
  induction l <;> first | grind [updKsmNode] | grind (splits := 20) [updKsmNode, Option.isSome]
theorem NoDupKsmNodes_updKsmNode (k : Nat) (fn : KsmNode → KsmNode) (l : List KsmNode) (hf : ∀ e, (fn e).nodeId = e.nodeId) (h : NoDupKsmNodes l) : NoDupKsmNodes (updKsmNode k fn l) := by
  induction l <;> first | grind [updKsmNode, NoDupKsmNodes, findKsmNode_mem, updKsmNode_mem] | grind (splits := 20) [updKsmNode, NoDupKsmNodes, findKsmNode_mem, updKsmNode_mem, Option.isSome]
theorem countAliveKsmNodes_append (l m : List KsmNode) : countAliveKsmNodes (l ++ m) = countAliveKsmNodes l + countAliveKsmNodes m := by
  induction l <;> first | grind [countAliveKsmNodes] | grind (splits := 20) [countAliveKsmNodes, Option.isSome]
theorem sumKsmSharing_append (l m : List KsmNode) : sumKsmSharing (l ++ m) = sumKsmSharing l + sumKsmSharing m := by
  induction l <;> first | grind [sumKsmSharing] | grind (splits := 20) [sumKsmSharing, Option.isSome]
theorem NoDupKsmNodes_append (l : List KsmNode) (a : KsmNode) (h : NoDupKsmNodes l) (h2 : ∀ x ∈ l, x.nodeId ≠ a.nodeId) : NoDupKsmNodes (l ++ [a]) := by
  induction l <;> first | grind [NoDupKsmNodes] | grind (splits := 20) [NoDupKsmNodes, Option.isSome]
theorem NoDupKsmNodes_cat_nodeId (l m : List KsmNode) : NoDupKsmNodes (l ++ m) ↔ NoDupKsmNodes l ∧ NoDupKsmNodes m ∧ ∀ x ∈ l, ∀ y ∈ m, x.nodeId ≠ y.nodeId := by
  induction l <;> first | grind [NoDupKsmNodes] | grind (splits := 20) [NoDupKsmNodes, Option.isSome]
theorem findKsmNode_gs (nid : Nat) (l : List KsmNode) (x : KsmNode) (h : findKsmNode nid l = some x) : x ∈ l ∧ (x.nodeId == nid) := by
  induction l <;> first | grind [findKsmNode] | grind (splits := 20) [findKsmNode, Option.isSome]
theorem findKsmNode_gn (nid : Nat) (l : List KsmNode) (h : findKsmNode nid l = none) : ∀ x ∈ l, ¬(x.nodeId == nid) := by
  induction l <;> first | grind [findKsmNode] | grind (splits := 20) [findKsmNode, Option.isSome]
theorem countAliveKsmNodes_app_add  (l m : List KsmNode) : countAliveKsmNodes  (l ++ m) = countAliveKsmNodes  l + countAliveKsmNodes  m := by
  induction l <;> first | grind [countAliveKsmNodes] | grind (splits := 20) [countAliveKsmNodes, Option.isSome]
theorem sumKsmSharing_app_add  (l m : List KsmNode) : sumKsmSharing  (l ++ m) = sumKsmSharing  l + sumKsmSharing  m := by
  induction l <;> first | grind [sumKsmSharing] | grind (splits := 20) [sumKsmSharing, Option.isSome]
theorem NoDupKsmNodes_n_hh (l : List KsmNode) : (NoDupKsmNodes l) ↔ (l.map (·.nodeId)).Nodup := by
  induction l with
  | nil => simp [NoDupKsmNodes]
  | cons a0 t ih => simp only [NoDupKsmNodes, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupKsmNodes_ap_id (a : KsmNode) (l : List KsmNode) (h : NoDupKsmNodes l) (h2 : ∀ x ∈ l, x.nodeId ≠ a.nodeId) : NoDupKsmNodes (l ++ [a]) := by
  rw [NoDupKsmNodes_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updKsmNode_nodeId_s_hh (nid : Nat) (fn : KsmNode → KsmNode) (l : List KsmNode) (hf_fn : ∀ x, (fn x).nodeId = x.nodeId) : ((updKsmNode nid fn l).map (·.nodeId)).Sublist (l.map (·.nodeId)) := by
  induction l with
  | nil => simp [updKsmNode]
  | cons a0 t ih =>
    simp only [updKsmNode, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupKsmNodes_updKsmNode_id (nid : Nat) (fn : KsmNode → KsmNode) (l : List KsmNode) (hf_fn : ∀ x, (fn x).nodeId = x.nodeId) (h : NoDupKsmNodes l) : NoDupKsmNodes (updKsmNode nid fn l) := by
  rw [NoDupKsmNodes_n_hh] at h ⊢; exact h.sublist (updKsmNode_nodeId_s_hh nid fn l hf_fn)
theorem countAliveKsmNodes_findKsmNode_fle  (k0 : Nat) (l0 : List KsmNode) (e0 : KsmNode) (h : findKsmNode k0 l0 = some e0) : (if e0.alive then 1 else 0) ≤ countAliveKsmNodes l0 := by
  induction l0 with
  | nil => simp [findKsmNode] at h
  | cons a0 t0 ih =>
    simp only [findKsmNode] at h; split at h
    · cases h; simp only [countAliveKsmNodes]; omega
    · have := ih h; simp only [countAliveKsmNodes]; omega
theorem sumKsmSharing_findKsmNode_fle  (k0 : Nat) (l0 : List KsmNode) (e0 : KsmNode) (h : findKsmNode k0 l0 = some e0) : e0.sharing ≤ sumKsmSharing l0 := by
  induction l0 with
  | nil => simp [findKsmNode] at h
  | cons a0 t0 ih =>
    simp only [findKsmNode] at h; split at h
    · cases h; simp only [sumKsmSharing]; omega
    · have := ih h; simp only [sumKsmSharing]; omega
theorem cl (l : List KsmNode) (h : ∀ n ∈ l, n.alive = true → 2 ≤ n.sharing) : countAliveKsmNodes l ≤ sumKsmSharing l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a t ih =>
    have := ih (fun x hx => h x (by simp [hx])); have q := h a (by simp)
    simp only [countAliveKsmNodes, sumKsmSharing]
    cases e : a.alive <;> simp [e] at q ⊢ <;> omega
theorem ce (k : Nat) (l : List KsmNode) (p : KsmNode) (h : ∀ n ∈ l, n.alive = true → 2 ≤ n.sharing) (hf : findKsmNode k l = some p) (ha : p.alive = true) : countAliveKsmNodes l + p.sharing ≤ sumKsmSharing l + 1 ∧ p.sharing ≤ sumKsmSharing l ∧ 1 ≤ countAliveKsmNodes l ∧ 2 ≤ p.sharing := by
  induction l with
  | nil => simp [findKsmNode] at hf
  | cons a t ih =>
    have q := h a (by simp); have r : ∀ n ∈ t, n.alive = true → 2 ≤ n.sharing := fun x hx => h x (by simp [hx])
    simp only [findKsmNode] at hf; simp only [countAliveKsmNodes, sumKsmSharing]; split at hf
    · cases hf; have := cl t r; have := q ha; simp [ha]; omega
    · have := ih r hf
      cases e : a.alive <;> simp [e] at q ⊢ <;> omega
theorem cs (k : Nat) (s : KsmState) (p : KsmNode) (hv : ValidKsm s) (hf : findKsmNode k s.nodes = some p) (ha : p.alive = true) : p.sharing ≤ s.pagesSharing + 1 ∧ p.sharing ≤ s.totalMergedMappings ∧ 1 ≤ s.pagesShared ∧ 2 ≤ p.sharing := by
  have := ce k _ p (fun x hx q => ((hv.2.2.1 x hx).2.1 q).1) hf ha
  have a := hv.2.2.2.1; have b := hv.2.2.2.2.1; have c := hv.2.2.2.2.2.1; omega
theorem cs1 (k : Nat) (s : KsmState) (p : KsmNode) (hv : ValidKsm s) (hf : findKsmNode k s.nodes = some p) (ha : p.alive = true) : s.pagesShared - 1 + (s.pagesSharing - (p.sharing - 1)) = s.totalMergedMappings - p.sharing ∧ s.pagesShared + (s.pagesSharing - 1) = s.totalMergedMappings - 1 ∧ p.sharing ≤ s.totalMergedMappings := by
  have := cs k s p hv hf ha; have c := hv.2.2.2.2.2.1; omega
--nohint cl
--nohint ce

theorem step_ok (s : KsmState) (op : KsmOp) (h : ValidKsm s) : ValidKsm (stepKsm s op) := by
  have hv0 := h
  simp only [ValidKsm] at h
  cases op <;> (try simp only [stepKsm]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidKsm]); (repeat' apply And.intro) <;> first | omega | grind [ValidKsm, findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, NoDupKsmNodes, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1] | grind (splits := 20) [ValidKsm, Option.isSome, findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, NoDupKsmNodes, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidKsm, findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, NoDupKsmNodes, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1]) | ((skip) <;> grind [ValidKsm, Option.isSome, findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, NoDupKsmNodes, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1]) | (simp_all [Option.isSome]; grind [findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, NoDupKsmNodes, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1]) | grind (splits := 25) (ematch := 10) [ValidKsm, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, NoDupKsmNodes, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1]))
theorem run_ok (ops : List KsmOp) : ∀ s, ValidKsm s → ValidKsm (runKsm s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidKsm (initKsm ) := by
  first | (simp [ValidKsm, initKsm, findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, NoDupKsmNodes, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1]; done) | grind [ValidKsm, initKsm, findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, NoDupKsmNodes, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1] | (simp [ValidKsm, initKsm, findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, NoDupKsmNodes, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1]; omega)
theorem reach_ok  (ops : List KsmOp) : ValidKsm (runKsm (initKsm ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runKsm (initKsm ) ops

theorem kfo (i j : Nat) (f : KsmNode → KsmNode) (hf : ∀ x, (f x).nodeId = x.nodeId) (l : List KsmNode) (h : i ≠ j) : findKsmNode i (updKsmNode j f l) = findKsmNode i l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [updKsmNode]; split
    · rename_i c; simp at c; simp only [findKsmNode, hf]; rw [if_neg (by simp; omega), if_neg (by simp; omega)]
    · simp only [findKsmNode, ih]
theorem kfm (k : Nat) (l : List KsmNode) (e : KsmNode) (h : findKsmNode k l = some e) : e ∈ l ∧ e.nodeId = k := by
  induction l with
  | nil => simp [findKsmNode] at h
  | cons a t ih => simp only [findKsmNode] at h; split at h <;> grind
theorem kst (s : KsmState) (op : KsmOp) (k : Nat) (e : KsmNode) (hv : ValidKsm s) (h : findKsmNode k s.nodes = some e) (hd : e.alive = false) : findKsmNode k (stepKsm s op).nodes = some e := by
  cases op with
  | registerPages n => simp only [stepKsm]; split <;> exact h
  | unmapUnshared n => exact h
  | mergePair =>
    simp only [stepKsm]; split
    · exact h
    · have m := kfm _ _ _ h; have := (hv.2.2.1 e m.1).1
      simp only [findKsmNode]; rw [if_neg (by simp; omega)]; exact h
  | mergeIntoNode j =>
    simp only [stepKsm]; split
    · exact h
    · split
      · exact h
      · rename_i nd hn; split
        · exact h
        · rename_i c; have q : k ≠ j := by intro q; subst q; rw [h] at hn; cases hn; simp [hd] at c
          split
          · exact h
          · exact (kfo k j (fun x => { x with sharing := x.sharing + 1 }) (fun _ => rfl) _ q).trans h
  | cowBreak j =>
    simp only [stepKsm]; split
    · exact h
    · rename_i nd hn; split
      · exact h
      · rename_i c; have q : k ≠ j := by intro q; subst q; rw [h] at hn; cases hn; simp [hd] at c
        split
        · exact (kfo k j (fun x => { x with alive := false, sharing := 0 }) (fun _ => rfl) _ q).trans h
        · exact (kfo k j (fun x => { x with sharing := x.sharing - 1 }) (fun _ => rfl) _ q).trans h
theorem krn (ops : List KsmOp) (k : Nat) (e : KsmNode) (hd : e.alive = false) : ∀ s, ValidKsm s → findKsmNode k s.nodes = some e → findKsmNode k (runKsm s ops).nodes = some e := by
  induction ops with
  | nil => intro s _ h; exact h
  | cons o t ih => intro s hv h; exact ih _ (step_ok _ _ hv) (kst _ _ _ _ hv h hd)
--nohint kfo
--nohint kfm
--nohint kst
--nohint krn

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidKsm, initKsm, findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, NoDupKsmNodes, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1]; done) | grind [ValidKsm, initKsm, findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, NoDupKsmNodes, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1] | (simp [ValidKsm, initKsm, findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, NoDupKsmNodes, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1]; omega))
  · grind [ValidKsm, stepKsm, findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, NoDupKsmNodes, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1]
  · grind [ValidKsm, stepKsm, findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, NoDupKsmNodes, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1]
  · grind [ValidKsm, stepKsm, findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, NoDupKsmNodes, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1]
  · (simp_all [findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, initKsm, stepKsm, runKsm, NoDupKsmNodes, ValidKsm, ksmWitnessTrace, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1]; done)
  · (simp_all [findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, initKsm, stepKsm, runKsm, NoDupKsmNodes, ValidKsm, ksmWitnessTrace, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1]; done)
  · (simp_all [findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, initKsm, stepKsm, runKsm, NoDupKsmNodes, ValidKsm, ksmWitnessTrace, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1]; done)
  · (simp_all [findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, initKsm, stepKsm, runKsm, NoDupKsmNodes, ValidKsm, ksmWitnessTrace, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1]; done)
  · rename_i s ops k e hv h hd
    exact krn ops k e hd s hv h
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKsm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, NoDupKsmNodes, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKsm]) <;> (repeat' split) <;> first | rfl | grind [findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, NoDupKsmNodes, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKsm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, NoDupKsmNodes, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKsm]) <;> (repeat' split) <;> first | rfl | grind [findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, NoDupKsmNodes, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKsm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, NoDupKsmNodes, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKsm]) <;> (repeat' split) <;> first | rfl | grind [findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, NoDupKsmNodes, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKsm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, NoDupKsmNodes, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKsm]) <;> (repeat' split) <;> first | rfl | grind [findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, NoDupKsmNodes, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKsm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, NoDupKsmNodes, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKsm]) <;> (repeat' split) <;> first | rfl | grind [findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, NoDupKsmNodes, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKsm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, NoDupKsmNodes, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKsm]) <;> (repeat' split) <;> first | rfl | grind [findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, NoDupKsmNodes, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKsm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, NoDupKsmNodes, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKsm]) <;> (repeat' split) <;> first | rfl | grind [findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, NoDupKsmNodes, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKsm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, NoDupKsmNodes, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKsm]) <;> (repeat' split) <;> first | rfl | grind [findKsmNode, updKsmNode, countAliveKsmNodes, sumKsmSharing, NoDupKsmNodes, findKsmNode_mem, findKsmNode_none, findKsmNode_isNone, findKsmNode_uniq, updKsmNode_mem, updKsmNode_same, updKsmNode_other, updKsmNode_memk, countAliveKsmNodes_updKsmNode, sumKsmSharing_updKsmNode, countAliveKsmNodes_findKsmNode_le, sumKsmSharing_findKsmNode_le, updKsmNode_length, NoDupKsmNodes_updKsmNode, countAliveKsmNodes_append, sumKsmSharing_append, NoDupKsmNodes_append, NoDupKsmNodes_cat_nodeId, findKsmNode_gs, findKsmNode_gn, countAliveKsmNodes_app_add, sumKsmSharing_app_add, NoDupKsmNodes_ap_id, NoDupKsmNodes_updKsmNode_id, countAliveKsmNodes_findKsmNode_fle, sumKsmSharing_findKsmNode_fle, cs, cs1]))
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
