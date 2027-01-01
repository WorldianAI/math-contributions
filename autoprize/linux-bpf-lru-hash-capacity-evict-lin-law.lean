/-
  AutoPrize (autoprize.org), problem linux-bpf-lru-hash-capacity-evict-lin-law
  Accepted 2026-12-31, proof id 60090, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem removeKey_mem (k : Nat) (l : List LruEntry) (x : LruEntry) (h : x ∈ removeKey k l) : x ∈ l := by
  induction l <;> first | grind [removeKey] | grind (splits := 20) [removeKey, Option.isSome]
theorem removeKey_gm (k : Nat) (l : List LruEntry) (x : LruEntry) (h : x ∈ removeKey k l) : x ∈ l := by
  induction l <;> first | grind [removeKey] | grind (splits := 20) [removeKey, Option.isSome]
theorem removeKey_gi (k : Nat) (l : List LruEntry) (x : LruEntry) : x ∈ removeKey k l ↔ x ∈ l ∧ ¬(x.key == k) := by
  induction l <;> first | grind [removeKey] | grind (splits := 20) [removeKey, Option.isSome]
theorem findKey_m_hh (k : Nat) (l : List LruEntry) : findKey k l = none ↔ ∀ e ∈ l, e.key ≠ k := by
  induction l with
  | nil => simp [findKey]
  | cons a0 t ih => simp only [findKey]; first | grind | (split <;> grind)
theorem noDupKeys_n_hh (l : List LruEntry) : (noDupKeys l) ↔ (l.map (·.key)).Nodup := by
  induction l with
  | nil => simp [noDupKeys]
  | cons a0 t ih => simp only [noDupKeys, List.map_cons, List.nodup_cons, List.mem_map, ih, findKey_m_hh]; first | done | grind
theorem noDupKeys_ap_id (a : LruEntry) (l : List LruEntry) (h : noDupKeys l) (h2 : ∀ x ∈ l, x.key ≠ a.key) : noDupKeys (l ++ [a]) := by
  rw [noDupKeys_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeKey_key_s_hh (k : Nat) (l : List LruEntry) : ((removeKey k l).map (·.key)).Sublist (l.map (·.key)) := by
  induction l with
  | nil => simp [removeKey]
  | cons a0 t ih =>
    simp only [removeKey, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupKeys_removeKey_id (k : Nat) (l : List LruEntry) (h : noDupKeys l) : noDupKeys (removeKey k l) := by
  rw [noDupKeys_n_hh] at h ⊢; exact h.sublist (removeKey_key_s_hh k l)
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
theorem noDupKeys_LruEntry_key_uq_hh (l : List LruEntry) (hn : noDupKeys l) (x y : LruEntry) (hx : x ∈ l) (hy : y ∈ l) (e : x.key = y.key) : x = y := by
  rw [noDupKeys_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem removeKey_rz_hh (k0 : Nat) (l : List LruEntry) (h : ∀ y ∈ l, y.key ≠ k0) : removeKey k0 l = l := by
  induction l with
  | nil => simp [removeKey]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeKey, *]
theorem removeKey_rk_hh (k0 : Nat) (l : List LruEntry) (hn : (l.map (·.key)).Nodup) (x : LruEntry) : x ∈ removeKey k0 l ↔ x ∈ l ∧ x.key ≠ k0 := by
  induction l with
  | nil => simp [removeKey]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeKey_rz_hh k0 t; have hm : ∀ y ∈ t, y.key ≠ a0.key := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.key = k0
    · have w := hz (by rw [← c]; exact hm); simp [removeKey, c, w]; grind
    · simp [removeKey, c, i]; grind
theorem List_length_removeKey_rm_hh  (k0 : Nat) (l : List LruEntry) (e : LruEntry) (hn : (l.map (·.key)).Nodup) (hm : e ∈ l) (hk : e.key = k0) : List.length  (removeKey k0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeKey_rz_hh k0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeKey, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.key = k0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeKey, List.length_cons, c] at *; omega
theorem removeKey_noDupKeys_ri (k0 : Nat) (l : List LruEntry) (hn : noDupKeys l) (x : LruEntry) (h : x ∈ removeKey k0 l) : x ∈ l ∧ x.key ≠ k0 := by
  rw [noDupKeys_n_hh] at hn; exact (removeKey_rk_hh _ l hn x).1 h
theorem List_length_removeKey_noDupKeys_rp_hh  (k0 : Nat) (l : List LruEntry) (e : LruEntry) (hn : noDupKeys l) (hm : e ∈ l) (hk : e.key = k0) : List.length  (removeKey k0 l) + List.length  [e] = List.length  l := by
  rw [noDupKeys_n_hh] at hn; exact List_length_removeKey_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeKey_noDupKeys_rp_hh => List.length  (removeKey k0 l), e ∈ l
--auto
theorem rk (j k : Nat) (l : List LruEntry) : findKey j (removeKey k l) = if j = k then none else findKey j l := by
  induction l with
  | nil => simp [removeKey, findKey]
  | cons a t ih => simp only [removeKey, findKey]; by_cases c : a.key = k
                   · simp only [c, beq_self_eq_true, if_true, ih]; split
                     · rfl
                     · rename_i d; rw [if_neg (by simpa using fun e => d e.symm)]
                   · rw [if_neg (by simpa using c)]; simp only [findKey, ih]; by_cases d : j = k
                     · subst d; simp [c]
                     · simp [d]
theorem r0 (k : Nat) (l : List LruEntry) (h : findKey k l = none) : removeKey k l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [findKey] at h; split at h
                   · cases h
                   · rename_i c; simp only [removeKey]; rw [if_neg c, ih h]
theorem rl (k v : Nat) (l : List LruEntry) (hn : noDupKeys l) (h : findKey k l = some v) : (removeKey k l).length + 1 = l.length := by
  induction l with
  | nil => simp [findKey] at h
  | cons a t ih => simp only [noDupKeys] at hn; simp only [findKey] at h; simp only [removeKey]; split at h
                   · rename_i c; rw [if_pos c, r0 _ _ (by rw [← hn.1]; simp at c; rw [c])]; rfl
                   · rename_i c; rw [if_neg c]; simp only [List.length_cons]; have := ih hn.2 h; omega
theorem dl (l : List LruEntry) : (dropLast l).length = l.length - 1 ∧ (∀ k, findKey k l = none → findKey k (dropLast l) = none) ∧ (noDupKeys l → noDupKeys (dropLast l)) ∧ (noDupKeys l → ∀ j, lastKey l = some j → findKey j (dropLast l) = none ∧ findKey j l ≠ none) := by
  induction l with
  | nil => simp [dropLast, lastKey]
  | cons a t ih => cases t with
    | nil => simp [dropLast, lastKey, findKey, noDupKeys]
    | cons b u =>
      obtain ⟨i1, i2, i3, i4⟩ := ih
      refine ⟨by simp only [dropLast, List.length_cons] at *; omega, fun k h => ?_, fun h => ?_, fun h j e => ?_⟩
      · simp only [dropLast]; simp only [findKey] at h ⊢; split at h
        · cases h
        · rename_i c; rw [if_neg c]; exact i2 k h
      · simp only [dropLast]; exact ⟨i2 _ h.1, i3 h.2⟩
      · simp only [lastKey] at e; have q := i4 h.2 j e; have c : ¬ (a.key == j) = true := by
          intro c; simp at c; rw [← c] at q; exact q.2 h.1
        simp only [dropLast]; constructor
        · simp only [findKey]; rw [if_neg c]; exact q.1
        · simp only [findKey] at q ⊢; rw [if_neg c]; exact q.2
--nohint rk
--nohint r0
--nohint rl
--nohint dl

set_option maxHeartbeats 0 in
theorem step_ok (s : LruMapState) (op : LruOp) (h : ValidLru s) : ValidLru ((stepLru s op).1) := by
  simp only [ValidLru] at h
  cases op <;> (try simp only [stepLru]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidLru]); (repeat' apply And.intro)))
  · omega
  · have := rl _ _ _ h.2.2 (by assumption); have := h.2.1; simp only [List.length_cons]; omega
  · rw [rk]; simp
  · grind [findKey, removeKey, noDupKeys, removeKey_mem, removeKey_gm, removeKey_gi, noDupKeys_ap_id, noDupKeys_removeKey_id, removeKey_noDupKeys_ri]
  · omega
  · have := rl _ _ _ h.2.2 (by assumption); have := h.2.1; simp only [List.length_cons]; omega
  · rw [rk]; simp
  · grind [findKey, removeKey, noDupKeys, removeKey_mem, removeKey_gm, removeKey_gi, noDupKeys_ap_id, noDupKeys_removeKey_id, removeKey_noDupKeys_ri]
  · omega
  · assumption
  · assumption
  · grind [findKey, noDupKeys, noDupKeys_ap_id]
  · omega
  · have := (dl s.entries).1; have := h.1; have := h.2.1; simp only [List.length_cons]; omega
  · exact (dl _).2.1 _ (by assumption)
  · exact (dl _).2.2.1 h.2.2
  · omega
  · have := rl _ _ _ h.2.2 (by assumption); have := h.2.1; omega
  · grind [findKey, removeKey, noDupKeys, removeKey_mem, removeKey_gm, removeKey_gi, noDupKeys_ap_id, noDupKeys_removeKey_id, removeKey_noDupKeys_ri]
theorem run_ok (ops : List LruOp) : ∀ s, ValidLru s → ValidLru (runLru s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (maxEntries : Nat) : ValidLru (initLru maxEntries) := by
  first | (simp [ValidLru, initLru, findKey, removeKey, dropLast, lastKey, noDupKeys, removeKey_mem, removeKey_gm, removeKey_gi, noDupKeys_ap_id, noDupKeys_removeKey_id, removeKey_noDupKeys_ri]; done) | grind [ValidLru, initLru, findKey, removeKey, dropLast, lastKey, noDupKeys, removeKey_mem, removeKey_gm, removeKey_gi, noDupKeys_ap_id, noDupKeys_removeKey_id, removeKey_noDupKeys_ri] | (simp [ValidLru, initLru, findKey, removeKey, dropLast, lastKey, noDupKeys, removeKey_mem, removeKey_gm, removeKey_gi, noDupKeys_ap_id, noDupKeys_removeKey_id, removeKey_noDupKeys_ri]; omega)
theorem reach_ok (maxEntries : Nat) (ops : List LruOp) : ValidLru (runLru (initLru maxEntries) ops) := run_ok ops _ (init_ok maxEntries)
grind_pattern reach_ok => runLru (initLru maxEntries) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidLru, initLru, findKey, removeKey, dropLast, lastKey, noDupKeys, removeKey_mem, removeKey_gm, removeKey_gi, noDupKeys_ap_id, noDupKeys_removeKey_id, removeKey_noDupKeys_ri]; done) | grind [ValidLru, initLru, findKey, removeKey, dropLast, lastKey, noDupKeys, removeKey_mem, removeKey_gm, removeKey_gi, noDupKeys_ap_id, noDupKeys_removeKey_id, removeKey_noDupKeys_ri] | (simp [ValidLru, initLru, findKey, removeKey, dropLast, lastKey, noDupKeys, removeKey_mem, removeKey_gm, removeKey_gi, noDupKeys_ap_id, noDupKeys_removeKey_id, removeKey_noDupKeys_ri]; omega))
  · (simp_all [findKey, removeKey, dropLast, lastKey, noDupKeys, initLru, stepLru, runLru, ValidLru, wLruOps, removeKey_mem, removeKey_gm, removeKey_gi, noDupKeys_ap_id, noDupKeys_removeKey_id, removeKey_noDupKeys_ri]; done)
  · rename_i v _ _ _; have q := (dl (LruMapState.entries ‹_›)).1; have w := v.1; simp only [‹findKey _ _ = none›]; rw [if_neg (by omega)]; simp only [List.length_cons]; omega
  · (simp_all [findKey, removeKey, dropLast, lastKey, noDupKeys, initLru, stepLru, runLru, ValidLru, wLruOps, removeKey_mem, removeKey_gm, removeKey_gi, noDupKeys_ap_id, noDupKeys_removeKey_id, removeKey_noDupKeys_ri]; done)
  · (simp_all [findKey, removeKey, dropLast, lastKey, noDupKeys, initLru, stepLru, runLru, ValidLru, wLruOps, removeKey_mem, removeKey_gm, removeKey_gi, noDupKeys_ap_id, noDupKeys_removeKey_id, removeKey_noDupKeys_ri]; done)
  · rename_i v _ n l; have q := (dl _).2.2.2 v.2.2 _ l; simp only [n]; rw [if_neg (by omega)]; simp only [findKey]; rw [if_neg]
    · exact q.1
    · intro c; simp at c; rw [← c] at q; exact q.2 n
  · grind [ValidLru, stepLru, findKey, removeKey, dropLast, lastKey, noDupKeys, removeKey_mem, removeKey_gm, removeKey_gi, noDupKeys_ap_id, noDupKeys_removeKey_id, removeKey_noDupKeys_ri]
  · rename_i v; split
    · rfl
    · rename_i e; exact rl _ _ _ v.2.2 e
  · grind [ValidLru, stepLru, findKey, removeKey, dropLast, lastKey, noDupKeys, removeKey_mem, removeKey_gm, removeKey_gi, noDupKeys_ap_id, noDupKeys_removeKey_id, removeKey_noDupKeys_ri]
  · split
    · rfl
    · rename_i e; simp only [findKey, rk]; split
      · rename_i c; simp at c; rw [← c, e]
      · rename_i c; rw [if_neg (by simpa using fun z => c (by simp [z]))]
  · grind [ValidLru, stepLru, findKey, removeKey, dropLast, lastKey, noDupKeys, removeKey_mem, removeKey_gm, removeKey_gi, noDupKeys_ap_id, noDupKeys_removeKey_id, removeKey_noDupKeys_ri]
  · (simp_all [findKey, removeKey, dropLast, lastKey, noDupKeys, initLru, stepLru, runLru, ValidLru, wLruOps, removeKey_mem, removeKey_gm, removeKey_gi, noDupKeys_ap_id, noDupKeys_removeKey_id, removeKey_noDupKeys_ri]; done)
  · (simp_all [findKey, removeKey, dropLast, lastKey, noDupKeys, initLru, stepLru, runLru, ValidLru, wLruOps, removeKey_mem, removeKey_gm, removeKey_gi, noDupKeys_ap_id, noDupKeys_removeKey_id, removeKey_noDupKeys_ri]; done)
  · rename_i v e; simp only [e]; exact rl _ _ _ v.2.2 e
  · (simp_all [findKey, removeKey, dropLast, lastKey, noDupKeys, initLru, stepLru, runLru, ValidLru, wLruOps, removeKey_mem, removeKey_gm, removeKey_gi, noDupKeys_ap_id, noDupKeys_removeKey_id, removeKey_noDupKeys_ri]; done)
  · rename_i v e _ n; simp only [e, findKey, rk]; rw [if_neg (by simpa using fun z => n z.symm), if_neg n]
  · grind [ValidLru, stepLru, findKey, removeKey, dropLast, lastKey, noDupKeys, removeKey_mem, removeKey_gm, removeKey_gi, noDupKeys_ap_id, noDupKeys_removeKey_id, removeKey_noDupKeys_ri]
  · split
    · assumption
    · simp only [rk]; simp
  · rename_i n; split
    · rfl
    · simp only [rk]; rw [if_neg n]
  · (with_reducible apply run_ok; first | (simp [ValidLru, initLru, findKey, removeKey, dropLast, lastKey, noDupKeys, removeKey_mem, removeKey_gm, removeKey_gi, noDupKeys_ap_id, noDupKeys_removeKey_id, removeKey_noDupKeys_ri]; done) | grind [ValidLru, initLru, findKey, removeKey, dropLast, lastKey, noDupKeys, removeKey_mem, removeKey_gm, removeKey_gi, noDupKeys_ap_id, noDupKeys_removeKey_id, removeKey_noDupKeys_ri] | (simp [ValidLru, initLru, findKey, removeKey, dropLast, lastKey, noDupKeys, removeKey_mem, removeKey_gm, removeKey_gi, noDupKeys_ap_id, noDupKeys_removeKey_id, removeKey_noDupKeys_ri]; omega))
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidLru, initLru, findKey, removeKey, dropLast, lastKey, noDupKeys, removeKey_mem, removeKey_gm, removeKey_gi, noDupKeys_ap_id, noDupKeys_removeKey_id, removeKey_noDupKeys_ri]; done) | grind [ValidLru, initLru, findKey, removeKey, dropLast, lastKey, noDupKeys, removeKey_mem, removeKey_gm, removeKey_gi, noDupKeys_ap_id, noDupKeys_removeKey_id, removeKey_noDupKeys_ri] | (simp [ValidLru, initLru, findKey, removeKey, dropLast, lastKey, noDupKeys, removeKey_mem, removeKey_gm, removeKey_gi, noDupKeys_ap_id, noDupKeys_removeKey_id, removeKey_noDupKeys_ri]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidLru, initLru, findKey, removeKey, dropLast, lastKey, noDupKeys, removeKey_mem, removeKey_gm, removeKey_gi, noDupKeys_ap_id, noDupKeys_removeKey_id, removeKey_noDupKeys_ri]; done) | grind [ValidLru, initLru, findKey, removeKey, dropLast, lastKey, noDupKeys, removeKey_mem, removeKey_gm, removeKey_gi, noDupKeys_ap_id, noDupKeys_removeKey_id, removeKey_noDupKeys_ri] | (simp [ValidLru, initLru, findKey, removeKey, dropLast, lastKey, noDupKeys, removeKey_mem, removeKey_gm, removeKey_gi, noDupKeys_ap_id, noDupKeys_removeKey_id, removeKey_noDupKeys_ri]; omega))
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidLru, initLru, findKey, removeKey, dropLast, lastKey, noDupKeys, removeKey_mem, removeKey_gm, removeKey_gi, noDupKeys_ap_id, noDupKeys_removeKey_id, removeKey_noDupKeys_ri]; done) | grind [ValidLru, initLru, findKey, removeKey, dropLast, lastKey, noDupKeys, removeKey_mem, removeKey_gm, removeKey_gi, noDupKeys_ap_id, noDupKeys_removeKey_id, removeKey_noDupKeys_ri] | (simp [ValidLru, initLru, findKey, removeKey, dropLast, lastKey, noDupKeys, removeKey_mem, removeKey_gm, removeKey_gi, noDupKeys_ap_id, noDupKeys_removeKey_id, removeKey_noDupKeys_ri]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
