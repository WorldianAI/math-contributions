/-
  AutoPrize (autoprize.org), problem linux-mmc-cqe-32slot-tag-recovery-drain
  Accepted 2026-12-31, proof id 61188, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getTaskByTag_mem (k : Nat) (l : List CqeTask) (e : CqeTask) (h : getTaskByTag k l = some e) : e ∈ l ∧ e.tag = k := by
  induction l <;> first | grind [getTaskByTag] | grind (splits := 20) [getTaskByTag, Option.isSome]
theorem getTaskByTag_none (k : Nat) (l : List CqeTask) (h : getTaskByTag k l = none) : ∀ e ∈ l, e.tag ≠ k := by
  induction l <;> first | grind [getTaskByTag] | grind (splits := 20) [getTaskByTag, Option.isSome]
theorem getTaskByTag_isNone (k : Nat) (l : List CqeTask) (h : (getTaskByTag k l).isSome = false) : getTaskByTag k l = none := by
  induction l <;> first | grind [getTaskByTag, Option.isSome] | grind (splits := 20) [getTaskByTag, Option.isSome, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem hasReqId_ex_reqId (k : Nat) (l : List CqeTask) : hasReqId k l = true ↔ ∃ e ∈ l, e.reqId = k := by
  induction l <;> first | grind [hasReqId] | grind (splits := 20) [hasReqId, Option.isSome]
theorem getTaskByTag_gs (tag : Nat) (l : List CqeTask) (x : CqeTask) (h : getTaskByTag tag l = some x) : x ∈ l ∧ (x.tag == tag) := by
  induction l <;> first | grind [getTaskByTag] | grind (splits := 20) [getTaskByTag, Option.isSome]
theorem getTaskByTag_gn (tag : Nat) (l : List CqeTask) (h : getTaskByTag tag l = none) : ∀ x ∈ l, ¬(x.tag == tag) := by
  induction l <;> first | grind [getTaskByTag] | grind (splits := 20) [getTaskByTag, Option.isSome]
theorem hasReqId_gx (rid : Nat) (l : List CqeTask) : hasReqId rid l = true ↔ ∃ x ∈ l, ((x.reqId == rid)) := by
  induction l <;> first | grind [hasReqId] | grind (splits := 20) [hasReqId, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem hasReqId_app_or (rid : Nat) (l m : List CqeTask) : hasReqId rid (l ++ m) = (hasReqId rid l || hasReqId rid m) := by
  induction l <;> first | grind [hasReqId] | grind (splits := 20) [hasReqId, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_tag_ap_id (a : CqeTask) (l : List CqeTask) (h : NoDupNat (l.map (·.tag))) (h2 : ∀ x ∈ l, x.tag ≠ a.tag) : NoDupNat ((l ++ [a]).map (·.tag)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem NoDupNat_reqId_ap_id (a : CqeTask) (l : List CqeTask) (h : NoDupNat (l.map (·.reqId))) (h2 : ∀ x ∈ l, x.reqId ≠ a.reqId) : NoDupNat ((l ++ [a]).map (·.reqId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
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
theorem NoDupNat_CqeTask_tag_uq_hh (l : List CqeTask) (hn : NoDupNat (l.map (·.tag))) (x y : CqeTask) (hx : x ∈ l) (hy : y ∈ l) (e : x.tag = y.tag) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_CqeTask_tag_ax_hh (l : List CqeTask) (a : CqeTask) (hn : NoDupNat (l.map (·.tag))) (h : ∀ y ∈ l, y.tag ≠ a.tag) : NoDupNat ((l ++ [a]).map (·.tag)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_CqeTask_reqId_uq_hh (l : List CqeTask) (hn : NoDupNat (l.map (·.reqId))) (x y : CqeTask) (hx : x ∈ l) (hy : y ∈ l) (e : x.reqId = y.reqId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_CqeTask_reqId_ax_hh (l : List CqeTask) (a : CqeTask) (hn : NoDupNat (l.map (·.reqId))) (h : ∀ y ∈ l, y.reqId ≠ a.reqId) : NoDupNat ((l ++ [a]).map (·.reqId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem getTaskByTag_pk_hh (tag0 : Nat) (l : List CqeTask) (e : CqeTask) (h : getTaskByTag tag0 l = some e) : e ∈ l ∧ (e.tag == tag0) := by
  induction l generalizing e with
  | nil => simp [getTaskByTag] at h
  | cons a0 t ih => first | grind [getTaskByTag] | (simp only [getTaskByTag] at h; (repeat' split at h) <;> grind)
grind_pattern getTaskByTag_pk_hh => getTaskByTag tag0 l, some e
theorem getTaskByTag_pk (tag0 : Nat) (l : List CqeTask) (e : CqeTask) (h : getTaskByTag tag0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getTaskByTag] at h
  | cons a0 t ih => first | grind [getTaskByTag] | (simp only [getTaskByTag] at h; (repeat' split at h) <;> grind)
--auto
theorem bq (a b : CqePhase) : (a == b) = decide (a = b) := by cases a <;> cases b <;> rfl
theorem nd (l : List Nat) : NoDupNat l ↔ l.Pairwise (· ≠ ·) := by
  induction l with
  | nil => exact ⟨fun _ => List.Pairwise.nil, fun _ => trivial⟩
  | cons a r ih => exact ⟨fun h => List.Pairwise.cons (fun x m e => h.1 (by rw [e]; exact m)) (ih.1 h.2), fun h => by cases h with | cons a b => exact ⟨fun m => a _ m rfl, ih.2 b⟩⟩
theorem na (l : List Nat) (k : Nat) (h : NoDupNat l) (g : k ∉ l) : NoDupNat (l ++ [k]) :=
  (nd _).2 (List.pairwise_append.2 ⟨(nd _).1 h, List.pairwise_singleton _ _, fun a m b n e => g (by rw [← List.mem_singleton.1 n, ← e]; exact m)⟩)
theorem ns (l r : List Nat) (h : NoDupNat l) (g : r.Sublist l) : NoDupNat r := (nd _).2 (((nd _).1 h).sublist g)
theorem oi {α : Type} (o : Option α) (h : o.isSome = false) : o = none := by
  cases o with
  | none => rfl
  | some x => cases h
theorem pn (l r : List Nat) (h : l.Perm r) (g : NoDupNat r) : NoDupNat l := (nd _).2 ((h.pairwise_iff (fun h => Ne.symm h)).2 ((nd _).1 g))
theorem fp (i : Nat) (l : List Nat) (h : NoDupNat l) (m : i ∈ l) : l.Perm (i :: l.filter (· != i)) := by
  induction l with
  | nil => cases m
  | cons a t ih =>
    by_cases e : a = i
    · rw [List.filter_cons, if_neg (by simp [e]), List.filter_eq_self.2 (fun x k => by simp; intro q; exact h.1 (by rw [e, ← q]; exact k)), e]
    · rw [List.filter_cons, if_pos (by simp [e])]; rcases List.mem_cons.1 m with m | m
      · exact absurd m.symm e
      · exact ((ih h.2 m).cons a).trans (List.Perm.swap _ _ _)
theorem gn (i : Nat) (l : List CqeTask) (h : getTaskByTag i l = none) : ∀ r ∈ l, r.tag ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getTaskByTag] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List CqeTask) (h : getTaskByTag i l = none) : i ∉ l.map (·.tag) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem pg (n : Nat) (l : List Nat) (h : NoDupNat l) (b : ∀ x ∈ l, x < n) : l.length ≤ n := by
  induction n generalizing l with
  | zero => cases l with
            | nil => exact Nat.le_refl _
            | cons a t => exact absurd (b a (by simp)) (Nat.not_lt_zero _)
  | succ n ih =>
    by_cases m : n ∈ l
    · have p := (fp n l h m).length_eq; have := ih (l.filter (· != n)) (ns _ _ h List.filter_sublist) (fun x k => by
        have k := List.mem_filter.1 k; have := b x k.1; have := k.2; simp only [bne_iff_ne, ne_eq] at this; omega)
      simp only [List.length_cons] at p; omega
    · exact Nat.le_succ_of_le (ih l h fun x k => by
        have := b x k; have : x ≠ n := fun e => m (by rw [← e]; exact k)
        omega)
theorem ue (l : List CqeTask) (h : NoDupNat (l.map (·.tag))) (a b : CqeTask) (ha : a ∈ l) (hb : b ∈ l) (e : a.tag = b.tag) : a = b := by
  induction l with
  | nil => cases ha
  | cons c r ih =>
    rcases List.mem_cons.1 ha with ha | ha <;> rcases List.mem_cons.1 hb with hb | hb
    · rw [ha, hb]
    · exact absurd (List.mem_map.2 ⟨b, hb, by rw [← e, ha]⟩) h.1
    · exact absurd (List.mem_map.2 ⟨a, ha, by rw [e, hb]⟩) h.1
    · exact ih h.2 ha hb
theorem hr (i : Nat) (l : List CqeTask) (h : hasReqId i l = false) : i ∉ l.map (·.reqId) := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [hasReqId, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h; simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨fun e => h.1 e.symm, ih h.2⟩
theorem fn (i : Nat) (l : List CqeTask) (h : i ∉ l.map (·.tag)) : l.filter (fun x => x.tag != i) = l := List.filter_eq_self.2 fun x m => by simp only [bne_iff_ne, ne_eq]; exact fun e => h (List.mem_map.2 ⟨x, m, e⟩)
theorem fl (i : Nat) (l : List CqeTask) (t : CqeTask) (e : getTaskByTag i l = some t) (h : NoDupNat (l.map (·.tag))) : (l.filter (fun x => x.tag != i)).length + 1 = l.length := by
  induction l with
  | nil => cases e
  | cons a r ih =>
    simp only [getTaskByTag] at e; split at e
    · rename_i z; have z : a.tag = i := by simpa using z
      rw [List.filter_cons, if_neg (by simp [z]), fn i r (by rw [← z]; exact h.1)]; rfl
    · rename_i z; have z : a.tag ≠ i := by simpa using z
      rw [List.filter_cons, if_pos (by simp [z])]; exact congrArg (· + 1) (ih e h.2)
theorem ad (s : MmcCqeState) (h : ValidMmcCqe s) (t : CqeTask) (e : t.errored = false) (n1 : t.tag ∉ s.tasks.map (·.tag)) (n2 : t.reqId ∉ s.tasks.map (·.reqId)) (c : t.tag < CQE_NUM_SLOTS ∧ (t.isDcmd = true ↔ t.tag = CQE_DCMD_TAG)) (r : s.phase = .running) : ValidMmcCqe { s with tasks := s.tasks ++ [t], issuedCount := s.issuedCount + 1 } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have A : ∀ x ∈ s.tasks ++ [t], x.tag < CQE_NUM_SLOTS ∧ (x.isDcmd = true ↔ x.tag = CQE_DCMD_TAG) := fun x m => by
    rcases List.mem_append.1 m with m | m
    · exact h7 x m
    · rw [List.mem_singleton.1 m]; exact c
  have N : NoDupNat ((s.tasks ++ [t]).map (·.tag)) := by rw [List.map_append]; exact na _ _ h1 n1
  refine ⟨N, by dsimp only; rw [List.map_append]; exact na _ _ h2 n2, ?_, by simp only [List.length_append, List.length_cons, List.length_nil]; omega, fun k => (by dsimp only at k; rw [r] at k; cases k), fun _ x m => ?_, A⟩
  · have := pg CQE_NUM_SLOTS _ N (fun x m => by obtain ⟨y, m, q⟩ := List.mem_map.1 m; rw [← q]; exact (A y m).1); simpa using this
  · rcases List.mem_append.1 m with m | m
    · exact h6 r x m
    · rw [List.mem_singleton.1 m]; exact e
theorem fi (s : MmcCqeState) (h : ValidMmcCqe s) (i : Nat) (t : CqeTask) (e : getTaskByTag i s.tasks = some t) (a b : Nat) (q : a + b = s.completedCount + s.abortedCount + 1) : ValidMmcCqe { s with tasks := s.tasks.filter (fun x => x.tag != i), completedCount := a, abortedCount := b } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h; have l := fl _ _ _ e h1; have S : (s.tasks.filter (fun x => x.tag != i)).Sublist s.tasks := List.filter_sublist
  exact ⟨ns _ _ h1 (S.map _), ns _ _ h2 (S.map _), by dsimp only; omega, by dsimp only; omega, fun k => by dsimp only; rw [h5 k]; rfl, fun k x m => h6 k x (S.subset m), fun x m => h7 x (S.subset m)⟩
theorem step_ok (s : MmcCqeState) (o : MmcCqeOp) (h : ValidMmcCqe s) : ValidMmcCqe (stepMmcCqe s o) := by
  have ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases o with
  | issueDataTask i r =>
    simp only [stepMmcCqe]; split
    · exact h
    · rename_i z; simp only [bne, bq, Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not] at z
      obtain ⟨⟨⟨z1, z2⟩, z3⟩, z4⟩ := z; simp only [CQE_DCMD_TAG] at z2
      exact ad s h _ rfl (gk _ _ (oi _ z3)) (hr _ _ z4) ⟨by show i < 32; omega, ⟨fun k => (by cases k), fun k => by have k : i = 31 := k; omega⟩⟩ z1
  | issueDcmd r =>
    simp only [stepMmcCqe]; split
    · exact h
    · rename_i z; simp only [bne, bq, Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_false', decide_eq_true_eq] at z
      exact ad s h _ rfl (gk _ _ (oi _ z.1.2)) (hr _ _ z.2) ⟨(by show CQE_DCMD_TAG < CQE_NUM_SLOTS; decide), ⟨fun _ => rfl, fun _ => rfl⟩⟩ z.1.1
  | completeTask i =>
    simp only [stepMmcCqe]; split
    · exact h
    · split
      · rename_i t e; split
        · exact h
        · exact fi s h i t e _ _ (by omega)
      · exact h
  | abortInflight i =>
    simp only [stepMmcCqe]; split
    · exact h
    · split
      · rename_i t e; exact fi s h i t e _ _ (by omega)
      · exact h
  | reportError i =>
    simp only [stepMmcCqe]; split
    · exact h
    · split
      · have E : ∀ x : CqeTask, (if (x.tag == i) = true then { x with errored := true } else x).tag = x.tag ∧ (if (x.tag == i) = true then { x with errored := true } else x).reqId = x.reqId ∧ (if (x.tag == i) = true then { x with errored := true } else x).isDcmd = x.isDcmd := fun x => by split <;> exact ⟨rfl, rfl, rfl⟩
        refine ⟨?_, ?_, by simp only [List.length_map]; exact h3, by simp only [List.length_map]; exact h4, fun k => (by cases k), fun k => (by cases k), fun x m => ?_⟩
        · dsimp only; rw [List.map_map]; have := List.map_congr_left (l := s.tasks) (fun x _ => (E x).1); exact this ▸ h1
        · dsimp only; rw [List.map_map]; have := List.map_congr_left (l := s.tasks) (fun x _ => (E x).2.1); exact this ▸ h2
        · obtain ⟨y, m, q⟩ := List.mem_map.1 m; rw [← q, (E y).1, (E y).2.2]; exact h7 y m
      · exact h
  | beginReset =>
    simp only [stepMmcCqe]; split
    · rename_i z; simp only [Bool.and_eq_true, List.isEmpty_iff] at z; exact ⟨h1, h2, h3, h4, fun _ => z.2, fun k => (by cases k), h7⟩
    · exact h
  | finishReset =>
    simp only [stepMmcCqe]; split
    · rename_i z; simp only [Bool.and_eq_true, List.isEmpty_iff] at z; exact ⟨h1, h2, h3, h4, fun _ => z.2, fun _ t m => (by dsimp only at m; rw [z.2] at m; cases m), h7⟩
    · exact h
--nohint bq
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint pn
--nohint fp
--nohint gn
--nohint gk
--nohint pg
--nohint ue
--nohint hr
--nohint fn
--nohint fl
--nohint ad
--nohint fi



theorem run_ok (ops : List MmcCqeOp) : ∀ s, ValidMmcCqe s → ValidMmcCqe (runMmcCqe s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidMmcCqe (initMmcCqe ) := by
  first | (simp [ValidMmcCqe, initMmcCqe, CQE_NUM_SLOTS, CQE_DCMD_TAG, NoDupNat, getTaskByTag, hasReqId, getTaskByTag_mem, getTaskByTag_none, getTaskByTag_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasReqId_ex_reqId, getTaskByTag_gs, getTaskByTag_gn, hasReqId_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasReqId_app_or, NoDupNat_tag_ap_id, NoDupNat_reqId_ap_id, getTaskByTag_pk]; done) | grind [ValidMmcCqe, initMmcCqe, CQE_NUM_SLOTS, CQE_DCMD_TAG, NoDupNat, getTaskByTag, hasReqId, getTaskByTag_mem, getTaskByTag_none, getTaskByTag_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasReqId_ex_reqId, getTaskByTag_gs, getTaskByTag_gn, hasReqId_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasReqId_app_or, NoDupNat_tag_ap_id, NoDupNat_reqId_ap_id, getTaskByTag_pk] | (simp [ValidMmcCqe, initMmcCqe, CQE_NUM_SLOTS, CQE_DCMD_TAG, NoDupNat, getTaskByTag, hasReqId, getTaskByTag_mem, getTaskByTag_none, getTaskByTag_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasReqId_ex_reqId, getTaskByTag_gs, getTaskByTag_gn, hasReqId_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasReqId_app_or, NoDupNat_tag_ap_id, NoDupNat_reqId_ap_id, getTaskByTag_pk]; omega)
theorem reach_ok  (ops : List MmcCqeOp) : ValidMmcCqe (runMmcCqe (initMmcCqe ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runMmcCqe (initMmcCqe ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMmcCqe, initMmcCqe, CQE_NUM_SLOTS, CQE_DCMD_TAG, NoDupNat, getTaskByTag, hasReqId, getTaskByTag_mem, getTaskByTag_none, getTaskByTag_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasReqId_ex_reqId, getTaskByTag_gs, getTaskByTag_gn, hasReqId_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasReqId_app_or, NoDupNat_tag_ap_id, NoDupNat_reqId_ap_id, getTaskByTag_pk]; done) | grind [ValidMmcCqe, initMmcCqe, CQE_NUM_SLOTS, CQE_DCMD_TAG, NoDupNat, getTaskByTag, hasReqId, getTaskByTag_mem, getTaskByTag_none, getTaskByTag_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasReqId_ex_reqId, getTaskByTag_gs, getTaskByTag_gn, hasReqId_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasReqId_app_or, NoDupNat_tag_ap_id, NoDupNat_reqId_ap_id, getTaskByTag_pk] | (simp [ValidMmcCqe, initMmcCqe, CQE_NUM_SLOTS, CQE_DCMD_TAG, NoDupNat, getTaskByTag, hasReqId, getTaskByTag_mem, getTaskByTag_none, getTaskByTag_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasReqId_ex_reqId, getTaskByTag_gs, getTaskByTag_gn, hasReqId_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasReqId_app_or, NoDupNat_tag_ap_id, NoDupNat_reqId_ap_id, getTaskByTag_pk]; omega))
  · rename_i h a b c; exact ue _ h.1 _ _ a b c
  · rename_i h a b c d; exact ue _ h.1 _ _ a b (((h.2.2.2.2.2.2 _ a).2.1 c).trans ((h.2.2.2.2.2.2 _ b).2.1 d).symm)
  · (simp_all [CQE_NUM_SLOTS, CQE_DCMD_TAG, NoDupNat, getTaskByTag, hasReqId, initMmcCqe, stepMmcCqe, runMmcCqe, ValidMmcCqe, mmcCqeWitness, getTaskByTag_mem, getTaskByTag_none, getTaskByTag_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasReqId_ex_reqId, getTaskByTag_gs, getTaskByTag_gn, hasReqId_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasReqId_app_or, NoDupNat_tag_ap_id, NoDupNat_reqId_ap_id, getTaskByTag_pk]; done)
  · (simp_all [CQE_NUM_SLOTS, CQE_DCMD_TAG, NoDupNat, getTaskByTag, hasReqId, initMmcCqe, stepMmcCqe, runMmcCqe, ValidMmcCqe, mmcCqeWitness, getTaskByTag_mem, getTaskByTag_none, getTaskByTag_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasReqId_ex_reqId, getTaskByTag_gs, getTaskByTag_gn, hasReqId_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasReqId_app_or, NoDupNat_tag_ap_id, NoDupNat_reqId_ap_id, getTaskByTag_pk]; done)
  · (simp_all [CQE_NUM_SLOTS, CQE_DCMD_TAG, NoDupNat, getTaskByTag, hasReqId, initMmcCqe, stepMmcCqe, runMmcCqe, ValidMmcCqe, mmcCqeWitness, getTaskByTag_mem, getTaskByTag_none, getTaskByTag_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasReqId_ex_reqId, getTaskByTag_gs, getTaskByTag_gn, hasReqId_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasReqId_app_or, NoDupNat_tag_ap_id, NoDupNat_reqId_ap_id, getTaskByTag_pk]; done)
  · (simp_all [CQE_NUM_SLOTS, CQE_DCMD_TAG, NoDupNat, getTaskByTag, hasReqId, initMmcCqe, stepMmcCqe, runMmcCqe, ValidMmcCqe, mmcCqeWitness, getTaskByTag_mem, getTaskByTag_none, getTaskByTag_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasReqId_ex_reqId, getTaskByTag_gs, getTaskByTag_gn, hasReqId_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasReqId_app_or, NoDupNat_tag_ap_id, NoDupNat_reqId_ap_id, getTaskByTag_pk]; done)
  · (simp_all [CQE_NUM_SLOTS, CQE_DCMD_TAG, NoDupNat, getTaskByTag, hasReqId, initMmcCqe, stepMmcCqe, runMmcCqe, ValidMmcCqe, mmcCqeWitness, getTaskByTag_mem, getTaskByTag_none, getTaskByTag_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasReqId_ex_reqId, getTaskByTag_gs, getTaskByTag_gn, hasReqId_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasReqId_app_or, NoDupNat_tag_ap_id, NoDupNat_reqId_ap_id, getTaskByTag_pk]; done)
  · (simp_all [CQE_NUM_SLOTS, CQE_DCMD_TAG, NoDupNat, getTaskByTag, hasReqId, initMmcCqe, stepMmcCqe, runMmcCqe, ValidMmcCqe, mmcCqeWitness, getTaskByTag_mem, getTaskByTag_none, getTaskByTag_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasReqId_ex_reqId, getTaskByTag_gs, getTaskByTag_gn, hasReqId_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasReqId_app_or, NoDupNat_tag_ap_id, NoDupNat_reqId_ap_id, getTaskByTag_pk]; done)
  · (simp_all [CQE_NUM_SLOTS, CQE_DCMD_TAG, NoDupNat, getTaskByTag, hasReqId, initMmcCqe, stepMmcCqe, runMmcCqe, ValidMmcCqe, mmcCqeWitness, getTaskByTag_mem, getTaskByTag_none, getTaskByTag_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasReqId_ex_reqId, getTaskByTag_gs, getTaskByTag_gn, hasReqId_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasReqId_app_or, NoDupNat_tag_ap_id, NoDupNat_reqId_ap_id, getTaskByTag_pk]; done)
  · (simp_all [CQE_NUM_SLOTS, CQE_DCMD_TAG, NoDupNat, getTaskByTag, hasReqId, initMmcCqe, stepMmcCqe, runMmcCqe, ValidMmcCqe, mmcCqeWitness, getTaskByTag_mem, getTaskByTag_none, getTaskByTag_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasReqId_ex_reqId, getTaskByTag_gs, getTaskByTag_gn, hasReqId_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasReqId_app_or, NoDupNat_tag_ap_id, NoDupNat_reqId_ap_id, getTaskByTag_pk]; done)
  · (simp_all [CQE_NUM_SLOTS, CQE_DCMD_TAG, NoDupNat, getTaskByTag, hasReqId, initMmcCqe, stepMmcCqe, runMmcCqe, ValidMmcCqe, mmcCqeWitness, getTaskByTag_mem, getTaskByTag_none, getTaskByTag_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasReqId_ex_reqId, getTaskByTag_gs, getTaskByTag_gn, hasReqId_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasReqId_app_or, NoDupNat_tag_ap_id, NoDupNat_reqId_ap_id, getTaskByTag_pk]; done)
  · (simp_all [CQE_NUM_SLOTS, CQE_DCMD_TAG, NoDupNat, getTaskByTag, hasReqId, initMmcCqe, stepMmcCqe, runMmcCqe, ValidMmcCqe, mmcCqeWitness, getTaskByTag_mem, getTaskByTag_none, getTaskByTag_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasReqId_ex_reqId, getTaskByTag_gs, getTaskByTag_gn, hasReqId_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasReqId_app_or, NoDupNat_tag_ap_id, NoDupNat_reqId_ap_id, getTaskByTag_pk]; done)
  · (simp_all [CQE_NUM_SLOTS, CQE_DCMD_TAG, NoDupNat, getTaskByTag, hasReqId, initMmcCqe, stepMmcCqe, runMmcCqe, ValidMmcCqe, mmcCqeWitness, getTaskByTag_mem, getTaskByTag_none, getTaskByTag_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasReqId_ex_reqId, getTaskByTag_gs, getTaskByTag_gn, hasReqId_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasReqId_app_or, NoDupNat_tag_ap_id, NoDupNat_reqId_ap_id, getTaskByTag_pk]; done)
  · (simp_all [CQE_NUM_SLOTS, CQE_DCMD_TAG, NoDupNat, getTaskByTag, hasReqId, initMmcCqe, stepMmcCqe, runMmcCqe, ValidMmcCqe, mmcCqeWitness, getTaskByTag_mem, getTaskByTag_none, getTaskByTag_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasReqId_ex_reqId, getTaskByTag_gs, getTaskByTag_gn, hasReqId_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasReqId_app_or, NoDupNat_tag_ap_id, NoDupNat_reqId_ap_id, getTaskByTag_pk]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
