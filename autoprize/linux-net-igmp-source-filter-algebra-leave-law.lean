/-
  AutoPrize (autoprize.org), problem linux-net-igmp-source-filter-algebra-leave-law
  Accepted 2026-12-31, proof id 60070, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem removeSid_mem (k : Nat) (l : List SockMember) (x : SockMember) (h : x ∈ removeSid k l) : x ∈ l := by
  induction l <;> first | grind [removeSid] | grind (splits := 20) [removeSid, Option.isSome]
theorem updateFilter_len_le (sid : Nat) (f : SourceFilter) (l : List SockMember) : (updateFilter sid f l).length ≤ l.length := by
  induction l <;> first | grind [updateFilter] | grind (splits := 20) [updateFilter, Option.isSome]
theorem updateFilter_len_eq (sid : Nat) (f : SourceFilter) (l : List SockMember) : (updateFilter sid f l).length = l.length := by
  induction l <;> first | grind [updateFilter] | grind (splits := 20) [updateFilter, Option.isSome]
theorem hasSid_ex_sid (k : Nat) (l : List SockMember) : hasSid k l = true ↔ ∃ e ∈ l, e.sid = k := by
  induction l <;> first | grind [hasSid] | grind (splits := 20) [hasSid, Option.isSome]
theorem hasSid_gx (sid : Nat) (l : List SockMember) : hasSid sid l = true ↔ ∃ x ∈ l, (x.sid == sid) := by
  induction l <;> first | grind [hasSid] | grind (splits := 20) [hasSid, Option.isSome]
theorem removeSid_gm (sid : Nat) (l : List SockMember) (x : SockMember) (h : x ∈ removeSid sid l) : x ∈ l := by
  induction l <;> first | grind [removeSid] | grind (splits := 20) [removeSid, Option.isSome]
theorem removeSid_gi (sid : Nat) (l : List SockMember) (x : SockMember) : x ∈ removeSid sid l ↔ x ∈ l ∧ ¬(x.sid == sid) := by
  induction l <;> first | grind [removeSid] | grind (splits := 20) [removeSid, Option.isSome]
theorem hasSid_app_or (sid : Nat) (l m : List SockMember) : hasSid sid (l ++ m) = (hasSid sid l || hasSid sid m) := by
  induction l <;> first | grind [hasSid] | grind (splits := 20) [hasSid, Option.isSome]
theorem hasSid_m_hh (k : Nat) (l : List SockMember) : hasSid k l = false ↔ ∀ e ∈ l, e.sid ≠ k := by
  induction l with
  | nil => simp [hasSid]
  | cons a0 t ih => simp only [hasSid]; first | grind | (split <;> grind)
theorem noDupSids_n_hh (l : List SockMember) : (noDupSids l) ↔ (l.map (·.sid)).Nodup := by
  induction l with
  | nil => simp [noDupSids]
  | cons a0 t ih => simp only [noDupSids, List.map_cons, List.nodup_cons, List.mem_map, ih, hasSid_m_hh]; first | done | grind
theorem noDupSids_ap_id (a : SockMember) (l : List SockMember) (h : noDupSids l) (h2 : ∀ x ∈ l, x.sid ≠ a.sid) : noDupSids (l ++ [a]) := by
  rw [noDupSids_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateFilter_sid_s_hh (sid : Nat) (f : SourceFilter) (l : List SockMember) : ((updateFilter sid f l).map (·.sid)).Sublist (l.map (·.sid)) := by
  induction l with
  | nil => simp [updateFilter]
  | cons a0 t ih =>
    simp only [updateFilter, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupSids_updateFilter_id (sid : Nat) (f : SourceFilter) (l : List SockMember) (h : noDupSids l) : noDupSids (updateFilter sid f l) := by
  rw [noDupSids_n_hh] at h ⊢; exact h.sublist (updateFilter_sid_s_hh sid f l)
theorem removeSid_sid_s_hh (sid : Nat) (l : List SockMember) : ((removeSid sid l).map (·.sid)).Sublist (l.map (·.sid)) := by
  induction l with
  | nil => simp [removeSid]
  | cons a0 t ih =>
    simp only [removeSid, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupSids_removeSid_id (sid : Nat) (l : List SockMember) (h : noDupSids l) : noDupSids (removeSid sid l) := by
  rw [noDupSids_n_hh] at h ⊢; exact h.sublist (removeSid_sid_s_hh sid l)
theorem uf_has (k sid : Nat) (f : SourceFilter) (l : List SockMember) : hasSid k (updateFilter sid f l) = hasSid k l := by
  induction l <;> grind [hasSid, updateFilter]
theorem uf_nd (sid : Nat) (f : SourceFilter) (l : List SockMember) (h : noDupSids l) : noDupSids (updateFilter sid f l) := by
  induction l <;> grind [noDupSids, updateFilter, uf_has]
theorem rs_has (k sid : Nat) (l : List SockMember) (h : hasSid k l = false) : hasSid k (removeSid sid l) = false := by
  induction l <;> grind [hasSid, removeSid]
theorem rs_nd (sid : Nat) (l : List SockMember) (h : noDupSids l) : noDupSids (removeSid sid l) := by
  induction l <;> grind [noDupSids, removeSid, rs_has]
theorem uaz (x : Nat) (l : List (List Nat)) : x ∈ unionAll l ↔ ∃ s ∈ l, x ∈ s := by
  induction l with
  | nil => simp [unionAll]
  | cons a t ih => simp [unionAll, listUnion, List.mem_eraseDups, ih]
theorem iaz (x : Nat) (l : List (List Nat)) (h : l ≠ []) : x ∈ interAll l ↔ ∀ s ∈ l, x ∈ s := by
  induction l with
  | nil => exact absurd rfl h
  | cons a t ih => cases t with
                   | nil => simp [interAll, List.mem_eraseDups]
                   | cons b u => have := ih (by simp); simp only [interAll, listInter, List.mem_eraseDups, List.mem_filter, List.contains_iff_mem, this]; simp
theorem inz (s : List Nat) (l : List SockMember) : s ∈ inclLists l ↔ ∃ m ∈ l, m.filter = .include s := by
  induction l with
  | nil => simp [inclLists]
  | cons a t ih => simp only [inclLists]; split <;> rename_i e <;> simp [ih, e, eq_comm]
theorem exz (s : List Nat) (l : List SockMember) : s ∈ exclLists l ↔ ∃ m ∈ l, m.filter = .exclude s := by
  induction l with
  | nil => simp [exclLists]
  | cons a t ih => simp only [exclLists]; split <;> rename_i e <;> simp [ih, e, eq_comm]
theorem g0 (l : List SockMember) (x : Nat) : acceptsFilter (mergeGroup l) x = l.any (fun m => acceptsFilter m.filter x) := by
  rw [Bool.eq_iff_iff, List.any_eq_true]
  simp only [mergeGroup]; split
  · rename_i c; rw [List.isEmpty_iff] at c
    simp only [acceptsFilter, List.contains_iff_mem, uaz]; constructor
    · rintro ⟨s, s1, s2⟩; obtain ⟨m, m1, m2⟩ := (inz s l).1 s1; exact ⟨m, m1, by rw [m2]; simpa using s2⟩
    · rintro ⟨m, m1, m2⟩; cases e : m.filter with
      | «include» s => rw [e] at m2; exact ⟨s, (inz s l).2 ⟨m, m1, e⟩, by simpa using m2⟩
      | «exclude» s => have := (exz s l).2 ⟨m, m1, e⟩; rw [c] at this; cases this
  · rename_i c; rw [List.isEmpty_iff] at c
    simp only [acceptsFilter, listDiff, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem, List.mem_eraseDups, List.mem_filter, uaz, iaz x _ c]; constructor
    · intro h; by_cases g : ∃ s ∈ inclLists l, x ∈ s
      · obtain ⟨s, s1, s2⟩ := g; obtain ⟨m, m1, m2⟩ := (inz s l).1 s1; exact ⟨m, m1, by rw [m2]; simpa using s2⟩
      · have : ¬ ∀ s ∈ exclLists l, x ∈ s := fun q => h ⟨q, g⟩
        simp only [Classical.not_forall] at this; obtain ⟨s, s1, s2⟩ := this
        obtain ⟨m, m1, m2⟩ := (exz s l).1 s1; exact ⟨m, m1, by rw [m2]; simpa using s2⟩
    · rintro ⟨m, m1, m2⟩ ⟨h1, h2⟩; cases e : m.filter with
      | «include» s => rw [e] at m2; exact h2 ⟨s, (inz s l).2 ⟨m, m1, e⟩, by simpa using m2⟩
      | «exclude» s => rw [e] at m2; have := h1 s ((exz s l).2 ⟨m, m1, e⟩); simp [this] at m2
theorem g1 (l : List SockMember) (h : allInclude l) : ∃ u, mergeGroup l = .include u ∧ ∀ x, x ∈ u ↔ ∃ (m : SockMember) (s : List Nat), m ∈ l ∧ m.filter = .include s ∧ x ∈ s := by
  have c : exclLists l = [] := by
    apply List.eq_nil_iff_forall_not_mem.2; intro s hs; obtain ⟨m, m1, m2⟩ := (exz s l).1 hs; obtain ⟨t, ht⟩ := h m m1; rw [m2] at ht; cases ht
  refine ⟨unionAll (inclLists l), by simp [mergeGroup, c], fun x => ?_⟩
  rw [uaz]; constructor
  · rintro ⟨s, s1, s2⟩; obtain ⟨m, m1, m2⟩ := (inz s l).1 s1; exact ⟨m, s, m1, m2, s2⟩
  · rintro ⟨m, s, m1, m2, s2⟩; exact ⟨s, (inz s l).2 ⟨m, m1, m2⟩, s2⟩
theorem g2 (l : List SockMember) (hn : l ≠ []) (h : allExclude l) : ∃ u, mergeGroup l = .exclude u ∧ ∀ x, x ∈ u ↔ ∀ (m : SockMember) (s : List Nat), m ∈ l → m.filter = .exclude s → x ∈ s := by
  have c : inclLists l = [] := by
    apply List.eq_nil_iff_forall_not_mem.2; intro s hs; obtain ⟨m, m1, m2⟩ := (inz s l).1 hs; obtain ⟨t, ht⟩ := h m m1; rw [m2] at ht; cases ht
  have d : exclLists l ≠ [] := by
    obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil l hn; obtain ⟨t, ht⟩ := h m hm; exact List.ne_nil_of_mem ((exz t l).2 ⟨m, hm, ht⟩)
  refine ⟨listDiff (interAll (exclLists l)) (unionAll (inclLists l)), by simp [mergeGroup, d], fun x => ?_⟩
  rw [c]; simp only [listDiff, unionAll, List.mem_eraseDups, List.mem_filter, iaz x _ d]; constructor
  · intro q m s m1 m2; exact q.1 s ((exz s l).2 ⟨m, m1, m2⟩)
  · intro q; exact ⟨fun s hs => by obtain ⟨m, m1, m2⟩ := (exz s l).1 hs; exact q m s m1 m2, by simp⟩
--nohint uaz
--nohint iaz
--nohint inz
--nohint exz
--nohint g0
--nohint g1
--nohint g2

theorem step_ok (s : IgmpGroup) (op : IgmpOp) (h : ValidIgmp s) : ValidIgmp (stepIgmp s op) := by
  simp only [ValidIgmp] at h
  cases op <;> (try simp only [stepIgmp]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidIgmp]); (repeat' apply And.intro) <;> first | omega | grind [ValidIgmp, acceptsFilter, listUnion, listInter, listDiff, unionAll, interAll, inclLists, exclLists, mergeGroup, hasSid, noDupSids, updateFilter, removeSid, allInclude, allExclude, removeSid_mem, updateFilter_len_le, updateFilter_len_eq, hasSid_ex_sid, hasSid_gx, removeSid_gm, removeSid_gi, hasSid_app_or, noDupSids_ap_id, noDupSids_updateFilter_id, noDupSids_removeSid_id, uf_has, uf_nd, rs_has, rs_nd] | grind (splits := 20) [ValidIgmp, Option.isSome, acceptsFilter, listUnion, listInter, listDiff, unionAll, interAll, inclLists, exclLists, mergeGroup, hasSid, noDupSids, updateFilter, removeSid, allInclude, allExclude, removeSid_mem, updateFilter_len_le, updateFilter_len_eq, hasSid_ex_sid, hasSid_gx, removeSid_gm, removeSid_gi, hasSid_app_or, noDupSids_ap_id, noDupSids_updateFilter_id, noDupSids_removeSid_id, uf_has, uf_nd, rs_has, rs_nd, cases SourceFilter] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidIgmp, acceptsFilter, listUnion, listInter, listDiff, unionAll, interAll, inclLists, exclLists, mergeGroup, hasSid, noDupSids, updateFilter, removeSid, allInclude, allExclude, removeSid_mem, updateFilter_len_le, updateFilter_len_eq, hasSid_ex_sid, hasSid_gx, removeSid_gm, removeSid_gi, hasSid_app_or, noDupSids_ap_id, noDupSids_updateFilter_id, noDupSids_removeSid_id, uf_has, uf_nd, rs_has, rs_nd, cases SourceFilter]) | ((skip) <;> grind [ValidIgmp, Option.isSome, acceptsFilter, listUnion, listInter, listDiff, unionAll, interAll, inclLists, exclLists, mergeGroup, hasSid, noDupSids, updateFilter, removeSid, allInclude, allExclude, removeSid_mem, updateFilter_len_le, updateFilter_len_eq, hasSid_ex_sid, hasSid_gx, removeSid_gm, removeSid_gi, hasSid_app_or, noDupSids_ap_id, noDupSids_updateFilter_id, noDupSids_removeSid_id, uf_has, uf_nd, rs_has, rs_nd, cases SourceFilter]) | (simp_all [Option.isSome]; grind [acceptsFilter, listUnion, listInter, listDiff, unionAll, interAll, inclLists, exclLists, mergeGroup, hasSid, noDupSids, updateFilter, removeSid, allInclude, allExclude, removeSid_mem, updateFilter_len_le, updateFilter_len_eq, hasSid_ex_sid, hasSid_gx, removeSid_gm, removeSid_gi, hasSid_app_or, noDupSids_ap_id, noDupSids_updateFilter_id, noDupSids_removeSid_id, uf_has, uf_nd, rs_has, rs_nd]) | grind (splits := 25) (ematch := 10) [ValidIgmp, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, acceptsFilter, listUnion, listInter, listDiff, unionAll, interAll, inclLists, exclLists, mergeGroup, hasSid, noDupSids, updateFilter, removeSid, allInclude, allExclude, removeSid_mem, updateFilter_len_le, updateFilter_len_eq, hasSid_ex_sid, hasSid_gx, removeSid_gm, removeSid_gi, hasSid_app_or, noDupSids_ap_id, noDupSids_updateFilter_id, noDupSids_removeSid_id, uf_has, uf_nd, rs_has, rs_nd, cases SourceFilter]))
theorem run_ok (ops : List IgmpOp) : ∀ s, ValidIgmp s → ValidIgmp (runIgmp s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidIgmp (initIgmp ) := by
  first | (simp [ValidIgmp, initIgmp, acceptsFilter, listUnion, listInter, listDiff, unionAll, interAll, inclLists, exclLists, mergeGroup, hasSid, noDupSids, updateFilter, removeSid, allInclude, allExclude, removeSid_mem, updateFilter_len_le, updateFilter_len_eq, hasSid_ex_sid, hasSid_gx, removeSid_gm, removeSid_gi, hasSid_app_or, noDupSids_ap_id, noDupSids_updateFilter_id, noDupSids_removeSid_id, uf_has, uf_nd, rs_has, rs_nd]; done) | grind [ValidIgmp, initIgmp, acceptsFilter, listUnion, listInter, listDiff, unionAll, interAll, inclLists, exclLists, mergeGroup, hasSid, noDupSids, updateFilter, removeSid, allInclude, allExclude, removeSid_mem, updateFilter_len_le, updateFilter_len_eq, hasSid_ex_sid, hasSid_gx, removeSid_gm, removeSid_gi, hasSid_app_or, noDupSids_ap_id, noDupSids_updateFilter_id, noDupSids_removeSid_id, uf_has, uf_nd, rs_has, rs_nd] | (simp [ValidIgmp, initIgmp, acceptsFilter, listUnion, listInter, listDiff, unionAll, interAll, inclLists, exclLists, mergeGroup, hasSid, noDupSids, updateFilter, removeSid, allInclude, allExclude, removeSid_mem, updateFilter_len_le, updateFilter_len_eq, hasSid_ex_sid, hasSid_gx, removeSid_gm, removeSid_gi, hasSid_app_or, noDupSids_ap_id, noDupSids_updateFilter_id, noDupSids_removeSid_id, uf_has, uf_nd, rs_has, rs_nd]; omega)
theorem reach_ok  (ops : List IgmpOp) : ValidIgmp (runIgmp (initIgmp ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runIgmp (initIgmp ) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i l x
    exact g0 l x
  · rename_i l h
    exact g1 l h
  · rename_i l h h1
    exact g2 l h h1
  · (with_reducible apply run_ok; first | (simp [ValidIgmp, initIgmp, acceptsFilter, listUnion, listInter, listDiff, unionAll, interAll, inclLists, exclLists, mergeGroup, hasSid, noDupSids, updateFilter, removeSid, allInclude, allExclude, removeSid_mem, updateFilter_len_le, updateFilter_len_eq, hasSid_ex_sid, hasSid_gx, removeSid_gm, removeSid_gi, hasSid_app_or, noDupSids_ap_id, noDupSids_updateFilter_id, noDupSids_removeSid_id, uf_has, uf_nd, rs_has, rs_nd]; done) | grind [ValidIgmp, initIgmp, acceptsFilter, listUnion, listInter, listDiff, unionAll, interAll, inclLists, exclLists, mergeGroup, hasSid, noDupSids, updateFilter, removeSid, allInclude, allExclude, removeSid_mem, updateFilter_len_le, updateFilter_len_eq, hasSid_ex_sid, hasSid_gx, removeSid_gm, removeSid_gi, hasSid_app_or, noDupSids_ap_id, noDupSids_updateFilter_id, noDupSids_removeSid_id, uf_has, uf_nd, rs_has, rs_nd] | (simp [ValidIgmp, initIgmp, acceptsFilter, listUnion, listInter, listDiff, unionAll, interAll, inclLists, exclLists, mergeGroup, hasSid, noDupSids, updateFilter, removeSid, allInclude, allExclude, removeSid_mem, updateFilter_len_le, updateFilter_len_eq, hasSid_ex_sid, hasSid_gx, removeSid_gm, removeSid_gi, hasSid_app_or, noDupSids_ap_id, noDupSids_updateFilter_id, noDupSids_removeSid_id, uf_has, uf_nd, rs_has, rs_nd]; omega))
  · (simp_all [acceptsFilter, listUnion, listInter, listDiff, unionAll, interAll, inclLists, exclLists, mergeGroup, hasSid, noDupSids, updateFilter, removeSid, initIgmp, stepIgmp, runIgmp, ValidIgmp, allInclude, allExclude, wIgmpOps, removeSid_mem, updateFilter_len_le, updateFilter_len_eq, hasSid_ex_sid, hasSid_gx, removeSid_gm, removeSid_gi, hasSid_app_or, noDupSids_ap_id, noDupSids_updateFilter_id, noDupSids_removeSid_id, uf_has, uf_nd, rs_has, rs_nd]; done)
  · (simp_all [acceptsFilter, listUnion, listInter, listDiff, unionAll, interAll, inclLists, exclLists, mergeGroup, hasSid, noDupSids, updateFilter, removeSid, initIgmp, stepIgmp, runIgmp, ValidIgmp, allInclude, allExclude, wIgmpOps, removeSid_mem, updateFilter_len_le, updateFilter_len_eq, hasSid_ex_sid, hasSid_gx, removeSid_gm, removeSid_gi, hasSid_app_or, noDupSids_ap_id, noDupSids_updateFilter_id, noDupSids_removeSid_id, uf_has, uf_nd, rs_has, rs_nd]; done)
  · (simp_all [acceptsFilter, listUnion, listInter, listDiff, unionAll, interAll, inclLists, exclLists, mergeGroup, hasSid, noDupSids, updateFilter, removeSid, initIgmp, stepIgmp, runIgmp, ValidIgmp, allInclude, allExclude, wIgmpOps, removeSid_mem, updateFilter_len_le, updateFilter_len_eq, hasSid_ex_sid, hasSid_gx, removeSid_gm, removeSid_gi, hasSid_app_or, noDupSids_ap_id, noDupSids_updateFilter_id, noDupSids_removeSid_id, uf_has, uf_nd, rs_has, rs_nd]; done)
  · (simp_all [acceptsFilter, listUnion, listInter, listDiff, unionAll, interAll, inclLists, exclLists, mergeGroup, hasSid, noDupSids, updateFilter, removeSid, initIgmp, stepIgmp, runIgmp, ValidIgmp, allInclude, allExclude, wIgmpOps, removeSid_mem, updateFilter_len_le, updateFilter_len_eq, hasSid_ex_sid, hasSid_gx, removeSid_gm, removeSid_gi, hasSid_app_or, noDupSids_ap_id, noDupSids_updateFilter_id, noDupSids_removeSid_id, uf_has, uf_nd, rs_has, rs_nd]; done)
  · (with_reducible apply run_ok; first | (simp [ValidIgmp, initIgmp, acceptsFilter, listUnion, listInter, listDiff, unionAll, interAll, inclLists, exclLists, mergeGroup, hasSid, noDupSids, updateFilter, removeSid, allInclude, allExclude, removeSid_mem, updateFilter_len_le, updateFilter_len_eq, hasSid_ex_sid, hasSid_gx, removeSid_gm, removeSid_gi, hasSid_app_or, noDupSids_ap_id, noDupSids_updateFilter_id, noDupSids_removeSid_id, uf_has, uf_nd, rs_has, rs_nd]; done) | grind [ValidIgmp, initIgmp, acceptsFilter, listUnion, listInter, listDiff, unionAll, interAll, inclLists, exclLists, mergeGroup, hasSid, noDupSids, updateFilter, removeSid, allInclude, allExclude, removeSid_mem, updateFilter_len_le, updateFilter_len_eq, hasSid_ex_sid, hasSid_gx, removeSid_gm, removeSid_gi, hasSid_app_or, noDupSids_ap_id, noDupSids_updateFilter_id, noDupSids_removeSid_id, uf_has, uf_nd, rs_has, rs_nd] | (simp [ValidIgmp, initIgmp, acceptsFilter, listUnion, listInter, listDiff, unionAll, interAll, inclLists, exclLists, mergeGroup, hasSid, noDupSids, updateFilter, removeSid, allInclude, allExclude, removeSid_mem, updateFilter_len_le, updateFilter_len_eq, hasSid_ex_sid, hasSid_gx, removeSid_gm, removeSid_gi, hasSid_app_or, noDupSids_ap_id, noDupSids_updateFilter_id, noDupSids_removeSid_id, uf_has, uf_nd, rs_has, rs_nd]; omega))
  · (with_reducible apply run_ok; first | (simp [ValidIgmp, initIgmp, acceptsFilter, listUnion, listInter, listDiff, unionAll, interAll, inclLists, exclLists, mergeGroup, hasSid, noDupSids, updateFilter, removeSid, allInclude, allExclude, removeSid_mem, updateFilter_len_le, updateFilter_len_eq, hasSid_ex_sid, hasSid_gx, removeSid_gm, removeSid_gi, hasSid_app_or, noDupSids_ap_id, noDupSids_updateFilter_id, noDupSids_removeSid_id, uf_has, uf_nd, rs_has, rs_nd]; done) | grind [ValidIgmp, initIgmp, acceptsFilter, listUnion, listInter, listDiff, unionAll, interAll, inclLists, exclLists, mergeGroup, hasSid, noDupSids, updateFilter, removeSid, allInclude, allExclude, removeSid_mem, updateFilter_len_le, updateFilter_len_eq, hasSid_ex_sid, hasSid_gx, removeSid_gm, removeSid_gi, hasSid_app_or, noDupSids_ap_id, noDupSids_updateFilter_id, noDupSids_removeSid_id, uf_has, uf_nd, rs_has, rs_nd] | (simp [ValidIgmp, initIgmp, acceptsFilter, listUnion, listInter, listDiff, unionAll, interAll, inclLists, exclLists, mergeGroup, hasSid, noDupSids, updateFilter, removeSid, allInclude, allExclude, removeSid_mem, updateFilter_len_le, updateFilter_len_eq, hasSid_ex_sid, hasSid_gx, removeSid_gm, removeSid_gi, hasSid_app_or, noDupSids_ap_id, noDupSids_updateFilter_id, noDupSids_removeSid_id, uf_has, uf_nd, rs_has, rs_nd]; omega))
  · (with_reducible apply run_ok; first | (simp [ValidIgmp, initIgmp, acceptsFilter, listUnion, listInter, listDiff, unionAll, interAll, inclLists, exclLists, mergeGroup, hasSid, noDupSids, updateFilter, removeSid, allInclude, allExclude, removeSid_mem, updateFilter_len_le, updateFilter_len_eq, hasSid_ex_sid, hasSid_gx, removeSid_gm, removeSid_gi, hasSid_app_or, noDupSids_ap_id, noDupSids_updateFilter_id, noDupSids_removeSid_id, uf_has, uf_nd, rs_has, rs_nd]; done) | grind [ValidIgmp, initIgmp, acceptsFilter, listUnion, listInter, listDiff, unionAll, interAll, inclLists, exclLists, mergeGroup, hasSid, noDupSids, updateFilter, removeSid, allInclude, allExclude, removeSid_mem, updateFilter_len_le, updateFilter_len_eq, hasSid_ex_sid, hasSid_gx, removeSid_gm, removeSid_gi, hasSid_app_or, noDupSids_ap_id, noDupSids_updateFilter_id, noDupSids_removeSid_id, uf_has, uf_nd, rs_has, rs_nd] | (simp [ValidIgmp, initIgmp, acceptsFilter, listUnion, listInter, listDiff, unionAll, interAll, inclLists, exclLists, mergeGroup, hasSid, noDupSids, updateFilter, removeSid, allInclude, allExclude, removeSid_mem, updateFilter_len_le, updateFilter_len_eq, hasSid_ex_sid, hasSid_gx, removeSid_gm, removeSid_gi, hasSid_app_or, noDupSids_ap_id, noDupSids_updateFilter_id, noDupSids_removeSid_id, uf_has, uf_nd, rs_has, rs_nd]; omega))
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
