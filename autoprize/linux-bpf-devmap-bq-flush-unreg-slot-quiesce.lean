/-
  AutoPrize (autoprize.org), problem linux-bpf-devmap-bq-flush-unreg-slot-quiesce
  Accepted 2026-12-31, proof id 61262, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findQueue_mem (k : Nat) (l : List BulkQueue) (e : BulkQueue) (h : findQueue k l = some e) : e ∈ l ∧ e.ifindex = k := by
  induction l <;> first | grind [findQueue] | grind (splits := 20) [findQueue, Option.isSome]
theorem findQueue_none (k : Nat) (l : List BulkQueue) (h : findQueue k l = none) : ∀ e ∈ l, e.ifindex ≠ k := by
  induction l <;> first | grind [findQueue] | grind (splits := 20) [findQueue, Option.isSome]
theorem findQueue_isNone (k : Nat) (l : List BulkQueue) (h : (findQueue k l).isSome = false) : findQueue k l = none := by
  induction l <;> first | grind [findQueue, Option.isSome] | grind (splits := 20) [findQueue, Option.isSome, Option.isSome]
theorem totalQueued_findQueue_le (k : Nat) (l : List BulkQueue) (e : BulkQueue) (h : findQueue k l = some e) : (e.frames.length) ≤ totalQueued l := by
  induction l <;> first | grind [findQueue, totalQueued] | grind (splits := 20) [findQueue, totalQueued, Option.isSome]
theorem totalQueued_append (l m : List BulkQueue) : totalQueued (l ++ m) = totalQueued l + totalQueued m := by
  induction l <;> first | grind [totalQueued] | grind (splits := 20) [totalQueued, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findQueue_gs (ifidx : Nat) (l : List BulkQueue) (x : BulkQueue) (h : findQueue ifidx l = some x) : x ∈ l ∧ (x.ifindex == ifidx) := by
  induction l <;> first | grind [findQueue] | grind (splits := 20) [findQueue, Option.isSome]
theorem findQueue_gn (ifidx : Nat) (l : List BulkQueue) (h : findQueue ifidx l = none) : ∀ x ∈ l, ¬(x.ifindex == ifidx) := by
  induction l <;> first | grind [findQueue] | grind (splits := 20) [findQueue, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem totalQueued_app_add  (l m : List BulkQueue) : totalQueued  (l ++ m) = totalQueued  l + totalQueued  m := by
  induction l <;> first | grind [totalQueued] | grind (splits := 20) [totalQueued, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_ifindex_ap_id (a : BulkQueue) (l : List BulkQueue) (h : NoDupNat (l.map (·.ifindex))) (h2 : ∀ x ∈ l, x.ifindex ≠ a.ifindex) : NoDupNat ((l ++ [a]).map (·.ifindex)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem upsertQueue_ifindex_up_hh (ifidx frameId : Nat) (l : List BulkQueue) (x : Nat) (h : x ∈ (upsertQueue ifidx frameId l).map (·.ifindex)) : x = ifidx ∨ x ∈ l.map (·.ifindex) := by
  induction l with
  | nil => simpa [upsertQueue] using h
  | cons a0 t ih => simp only [upsertQueue] at h; (repeat' split at h) <;> simp only [List.map_cons, List.mem_cons] at h ⊢ <;> first | grind | (simp_all; done)
theorem upsertQueue_ifindex_un_hh (ifidx frameId : Nat) (l : List BulkQueue) (h : (l.map (·.ifindex)).Nodup) : ((upsertQueue ifidx frameId l).map (·.ifindex)).Nodup := by
  induction l with
  | nil => simp [upsertQueue]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at h; have i := ih h.2
    have u := upsertQueue_ifindex_up_hh ifidx frameId t
    simp only [upsertQueue]; (repeat' split) <;> simp only [List.map_cons, List.nodup_cons] <;> grind
theorem NoDupNat_ifindex_upsertQueue_id (ifidx frameId : Nat) (l : List BulkQueue) (h : NoDupNat (l.map (·.ifindex))) : NoDupNat ((upsertQueue ifidx frameId l).map (·.ifindex)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact upsertQueue_ifindex_un_hh ifidx frameId l h
theorem totalQueued_findQueue_fle  (k0 : Nat) (l0 : List BulkQueue) (e0 : BulkQueue) (h : findQueue k0 l0 = some e0) : e0.frames.length ≤ totalQueued l0 := by
  induction l0 with
  | nil => simp [findQueue] at h
  | cons a0 t0 ih =>
    simp only [findQueue] at h; split at h
    · cases h; simp only [totalQueued]; omega
    · have := ih h; simp only [totalQueued]; omega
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
theorem NoDupNat_BulkQueue_ifindex_uq_hh (l : List BulkQueue) (hn : NoDupNat (l.map (·.ifindex))) (x y : BulkQueue) (hx : x ∈ l) (hy : y ∈ l) (e : x.ifindex = y.ifindex) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_BulkQueue_ifindex_ax_hh (l : List BulkQueue) (a : BulkQueue) (hn : NoDupNat (l.map (·.ifindex))) (h : ∀ y ∈ l, y.ifindex ≠ a.ifindex) : NoDupNat ((l ++ [a]).map (·.ifindex)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem findQueue_pk_hh (ifidx0 : Nat) (l : List BulkQueue) (e : BulkQueue) (h : findQueue ifidx0 l = some e) : e ∈ l ∧ (e.ifindex == ifidx0) := by
  induction l generalizing e with
  | nil => simp [findQueue] at h
  | cons a0 t ih => first | grind [findQueue] | (simp only [findQueue] at h; (repeat' split at h) <;> grind)
grind_pattern findQueue_pk_hh => findQueue ifidx0 l, some e
theorem findQueue_pk (ifidx0 : Nat) (l : List BulkQueue) (e : BulkQueue) (h : findQueue ifidx0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findQueue] at h
  | cons a0 t ih => first | grind [findQueue] | (simp only [findQueue] at h; (repeat' split at h) <;> grind)
theorem totalQueued_ml_hh  (l : List BulkQueue) (e : BulkQueue) (h : e ∈ l) : totalQueued  [e] ≤ totalQueued  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [totalQueued]; omega
                    · have := ih g; simp only [totalQueued] at *; omega
grind_pattern totalQueued_ml_hh => totalQueued  l, e ∈ l
--auto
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
theorem gn (i : Nat) (l : List BulkQueue) (h : findQueue i l = none) : ∀ r ∈ l, r.ifindex ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [findQueue] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List BulkQueue) (h : findQueue i l = none) : i ∉ l.map (·.ifindex) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem ql (l : List (Option Nat)) (n : Nat) (v : Option Nat) : (setSlot l n v).length = l.length ∧ ∀ x ∈ setSlot l n v, x = v ∨ x ∈ l := by
  induction l generalizing n with
  | nil => exact ⟨rfl, fun x m => (by cases m)⟩
  | cons a t ih => cases n with
    | zero => exact ⟨rfl, fun x m => (List.mem_cons.1 m).imp id (List.mem_cons_of_mem _)⟩
    | succ n => refine ⟨congrArg (· + 1) (ih n).1, fun x m => ?_⟩
                rcases List.mem_cons.1 m with m | m
                · rw [m]; exact Or.inr List.mem_cons_self
                · exact ((ih n).2 x m).imp id (List.mem_cons_of_mem _)
theorem fd (i : Nat) (l : List BulkQueue) (q : BulkQueue) (h : findQueue i l = some q) : q ∈ l ∧ q.ifindex = i := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [findQueue] at h; split at h
                   · rename_i z; cases h; exact ⟨List.mem_cons_self, by simpa using z⟩
                   · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
theorem mf (l : List BulkQueue) (h : NoDupNat (l.map (·.ifindex))) (d : BulkQueue) (m : d ∈ l) : findQueue d.ifindex l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [findQueue]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
theorem r0 (i : Nat) (l : List BulkQueue) (h : i ∉ l.map (·.ifindex)) : removeQueue i l = l := List.filter_eq_self.2 fun q m => by
  have : q.ifindex ≠ i := fun e => h (List.mem_map.2 ⟨q, m, e⟩)
  simpa using this
theorem rt (i : Nat) (l : List BulkQueue) (h : NoDupNat (l.map (·.ifindex))) : totalQueued (removeQueue i l) + (match findQueue i l with | none => 0 | some q => q.frames.length) = totalQueued l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [findQueue]; by_cases z : a.ifindex = i
    · rw [if_pos (by simpa using z)]; have := r0 i t (by rw [← z]; exact h.1)
      unfold removeQueue at this ⊢; rw [List.filter_cons, if_neg (by simp [z]), this]; simp only [totalQueued]; omega
    · rw [if_neg (by simpa using z)]; have := ih h.2
      unfold removeQueue at this ⊢; rw [List.filter_cons, if_pos (by simp [z])]; simp only [totalQueued]; omega
theorem us (i f : Nat) (l : List BulkQueue) (h : NoDupNat (l.map (·.ifindex))) : (∀ k ∈ (upsertQueue i f l).map (·.ifindex), k ∈ l.map (·.ifindex) ∨ k = i) ∧ NoDupNat ((upsertQueue i f l).map (·.ifindex)) ∧ totalQueued (upsertQueue i f l) = totalQueued l + 1 ∧ ∀ x ∈ upsertQueue i f l, x ∈ l ∨ (x.ifindex = i ∧ (x.frames.length = 1 ∨ ∃ q, findQueue i l = some q ∧ x.frames.length = q.frames.length + 1)) := by
  induction l with
  | nil => exact ⟨fun k m => Or.inr (List.mem_singleton.1 m), ⟨by simp, trivial⟩, rfl, fun x m => Or.inr (by rw [List.mem_singleton.1 m]; exact ⟨rfl, Or.inl rfl⟩)⟩
  | cons a t ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih h.2; simp only [upsertQueue, findQueue]; split
    · rename_i z; have z : a.ifindex = i := by simpa using z
      refine ⟨fun k m => Or.inl m, h, by simp [totalQueued]; omega, fun x m => ?_⟩
      rcases List.mem_cons.1 m with m | m
      · exact Or.inr (by rw [m]; exact ⟨z, Or.inr ⟨a, rfl, by simp⟩⟩)
      · exact Or.inl (List.mem_cons_of_mem _ m)
    · rename_i z; have z : a.ifindex ≠ i := by simpa using z
      refine ⟨fun k m => ?_, ⟨fun m => (i1 _ m).elim h.1 z, i2⟩, by simp only [totalQueued]; omega, fun x m => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inl List.mem_cons_self
        · exact (i1 k m).imp (List.mem_cons_of_mem _) id
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inl List.mem_cons_self
        · exact (i4 x m).imp (List.mem_cons_of_mem _) id
theorem gd (l : List (Option Nat)) (n i : Nat) (h : l.getD n none = some i) : some i ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h; cases e : l[n]? with
  | none => rw [e] at h; cases h
  | some v => rw [e] at h; have h : v = some i := h
              rw [← h]; exact List.mem_of_getElem? e
theorem cq (l : List Nat) (i : Nat) (h : ¬ (!l.contains i) = true) : i ∈ l := by simpa using h
theorem ini (m : Nat) : ValidDevmap (initDevmap m) := ⟨Nat.le_max_left _ _, List.length_replicate, trivial, fun d m => (by cases m), trivial, fun i m => (by cases (List.mem_replicate.1 m).2), fun q m => (by cases m), rfl⟩
theorem step_ok (s : DevmapState) (o : DevmapOp) (h : ValidDevmap s) : ValidDevmap (stepDevmap s o) := by
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  cases o with
  | registerDev i =>
    simp only [stepDevmap]; split
    · exact h
    · rename_i z; have z : i ≠ 0 ∧ i ∉ s.liveDevs := by simpa using z
      refine ⟨h1, h2, ⟨z.2, h3⟩, fun d m => ?_, h5, fun x m => List.mem_cons_of_mem _ (h6 x m), fun q m => ⟨List.mem_cons_of_mem _ (h7 q m).1, (h7 q m).2⟩, h8⟩
      rcases List.mem_cons.1 m with m | m
      · rw [m]; exact Nat.pos_of_ne_zero z.1
      · exact h4 d m
  | updateSlot n i =>
    simp only [stepDevmap]; split
    · rename_i z; have z : n < s.maxEntries ∧ i ∈ s.liveDevs := by simpa using z
      obtain ⟨a, b⟩ := ql s.slots n (some i); refine ⟨h1, a.trans h2, h3, h4, h5, fun x m => ?_, h7, h8⟩
      rcases b _ m with q | q
      · cases q; exact z.2
      · exact h6 x q
    · exact h
  | deleteSlot n =>
    simp only [stepDevmap]; split
    · obtain ⟨a, b⟩ := ql s.slots n none; refine ⟨h1, a.trans h2, h3, h4, h5, fun x m => ?_, h7, h8⟩
      rcases b _ m with q | q
      · cases q
      · exact h6 x q
    · exact h
  | xdpRedirect n f =>
    simp only [stepDevmap]; split
    · exact h
    · rename_i i e; split
      · exact ⟨h1, h2, h3, h4, h5, h6, h7, by (try dsimp only); omega⟩
      · rename_i z; have z := cq _ _ z; obtain ⟨u1, u2, u3, u4⟩ := us i f _ h5; have R := rt i _ h5; split
        · rename_i q eq; rw [eq] at R; have R : _ + q.frames.length = _ := R; split
          · exact ⟨h1, h2, h3, h4, ns _ _ h5 (List.filter_sublist.map _), h6, fun x m => h7 x (List.mem_filter.1 m |>.1), by (try dsimp only); omega⟩
          · rename_i y; refine ⟨h1, h2, h3, h4, u2, h6, fun x m => ?_, by (try dsimp only); omega⟩
            rcases u4 x m with k | ⟨k1, k2⟩
            · exact h7 x k
            · refine ⟨by rw [k1]; exact z, ?_⟩; rcases k2 with k2 | ⟨p, k2, k3⟩
              · rw [k2]; decide
              · rw [eq] at k2; cases k2; omega
        · rename_i eq; refine ⟨h1, h2, h3, h4, u2, h6, fun x m => ?_, by (try dsimp only); omega⟩
          rcases u4 x m with k | ⟨k1, k2⟩
          · exact h7 x k
          · refine ⟨by rw [k1]; exact z, ?_⟩; rcases k2 with k2 | ⟨p, k2, k3⟩
            · rw [k2]; decide
            · rw [eq] at k2; cases k2
  | devFlush => exact ⟨h1, h2, h3, h4, trivial, h6, fun q m => (by cases m), by simp only [stepDevmap, totalQueued]; omega⟩
  | netdevUnregister i =>
    have R := rt i _ h5; simp only [stepDevmap]
    refine ⟨h1, by (try dsimp only); rw [List.length_map]; exact h2, ns _ _ h3 List.filter_sublist, fun d m => h4 d (List.mem_filter.1 m |>.1), ns _ _ h5 (List.filter_sublist.map _), fun x m => ?_, fun q m => ?_, by (try dsimp only); revert R; cases findQueue i s.bulkQueues <;> (intro R; (try dsimp only at R ⊢); omega)⟩
    · obtain ⟨o, m, q⟩ := List.mem_map.1 m; split at q
      · cases q
      · rename_i z; rw [q] at z m; exact List.mem_filter.2 ⟨h6 x m, by simpa using z⟩
    · obtain ⟨m, k⟩ := List.mem_filter.1 m; exact ⟨List.mem_filter.2 ⟨(h7 q m).1, k⟩, (h7 q m).2⟩
theorem c4 (s : DevmapState) (n f i : Nat) (q : BulkQueue) (h : ValidDevmap s) (e : s.slots.getD n none = some i) (m : q ∈ s.bulkQueues) (k : q.ifindex = i) (l : q.frames.length + 1 = devMapBulkSize) :
    (stepDevmap s (.xdpRedirect n f)).txCount = s.txCount + devMapBulkSize ∧ ∀ x ∈ (stepDevmap s (.xdpRedirect n f)).bulkQueues, x.ifindex ≠ i := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h; have g := mf _ h5 q m; rw [k] at g; have z := h6 i (gd _ _ _ e)
  simp only [stepDevmap, e, g]; rw [if_neg (by simpa using z), if_pos (by omega)]
  exact ⟨by (try dsimp only); omega, fun x m => (by have := (List.mem_filter.1 m).2; simpa using this)⟩
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint gn
--nohint gk
--nohint ql
--nohint fd
--nohint mf
--nohint r0
--nohint rt
--nohint us
--nohint gd
--nohint cq
--nohint ini
--nohint c4



theorem run_ok (ops : List DevmapOp) : ∀ s, ValidDevmap s → ValidDevmap (runDevmap s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (maxEntries : Nat) : ValidDevmap (initDevmap maxEntries) := by
  first | (simp [ValidDevmap, initDevmap, devMapBulkSize, NoDupNat, setSlot, totalQueued, findQueue, removeQueue, upsertQueue, findQueue_mem, findQueue_none, findQueue_isNone, totalQueued_findQueue_le, totalQueued_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findQueue_gs, findQueue_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalQueued_app_add, NoDupNat_ifindex_ap_id, NoDupNat_ifindex_upsertQueue_id, totalQueued_findQueue_fle, findQueue_pk]; done) | grind [ValidDevmap, initDevmap, devMapBulkSize, NoDupNat, setSlot, totalQueued, findQueue, removeQueue, upsertQueue, findQueue_mem, findQueue_none, findQueue_isNone, totalQueued_findQueue_le, totalQueued_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findQueue_gs, findQueue_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalQueued_app_add, NoDupNat_ifindex_ap_id, NoDupNat_ifindex_upsertQueue_id, totalQueued_findQueue_fle, findQueue_pk] | (simp [ValidDevmap, initDevmap, devMapBulkSize, NoDupNat, setSlot, totalQueued, findQueue, removeQueue, upsertQueue, findQueue_mem, findQueue_none, findQueue_isNone, totalQueued_findQueue_le, totalQueued_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findQueue_gs, findQueue_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalQueued_app_add, NoDupNat_ifindex_ap_id, NoDupNat_ifindex_upsertQueue_id, totalQueued_findQueue_fle, findQueue_pk]; omega)
theorem reach_ok (maxEntries : Nat) (ops : List DevmapOp) : ValidDevmap (runDevmap (initDevmap maxEntries) ops) := run_ok ops _ (init_ok maxEntries)
grind_pattern reach_ok => runDevmap (initDevmap maxEntries) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ (ini _)
  · rfl
  · rfl
  · rfl
  · rename_i h e m k l; exact (c4 _ _ _ _ _ h e m k l).1
  · first | (rename_i h e m k l x y; exact (c4 _ _ _ _ _ h e m k l).2 x y) | (rename_i h e m k l x y z; exact (c4 _ _ _ _ _ h e m k l).2 x y z)
  · (simp_all [devMapBulkSize, NoDupNat, setSlot, totalQueued, findQueue, removeQueue, upsertQueue, initDevmap, stepDevmap, runDevmap, ValidDevmap, devmapWitness, findQueue_mem, findQueue_none, findQueue_isNone, totalQueued_findQueue_le, totalQueued_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findQueue_gs, findQueue_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalQueued_app_add, NoDupNat_ifindex_ap_id, NoDupNat_ifindex_upsertQueue_id, totalQueued_findQueue_fle, findQueue_pk]; done)
  · (simp_all [devMapBulkSize, NoDupNat, setSlot, totalQueued, findQueue, removeQueue, upsertQueue, initDevmap, stepDevmap, runDevmap, ValidDevmap, devmapWitness, findQueue_mem, findQueue_none, findQueue_isNone, totalQueued_findQueue_le, totalQueued_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findQueue_gs, findQueue_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalQueued_app_add, NoDupNat_ifindex_ap_id, NoDupNat_ifindex_upsertQueue_id, totalQueued_findQueue_fle, findQueue_pk]; done)
  · (simp_all [devMapBulkSize, NoDupNat, setSlot, totalQueued, findQueue, removeQueue, upsertQueue, initDevmap, stepDevmap, runDevmap, ValidDevmap, devmapWitness, findQueue_mem, findQueue_none, findQueue_isNone, totalQueued_findQueue_le, totalQueued_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findQueue_gs, findQueue_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalQueued_app_add, NoDupNat_ifindex_ap_id, NoDupNat_ifindex_upsertQueue_id, totalQueued_findQueue_fle, findQueue_pk]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
