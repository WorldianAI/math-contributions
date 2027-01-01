/-
  AutoPrize (autoprize.org), problem linux-bpf-hashtab-prealloc-flags-fsm
  Accepted 2026-12-31, proof id 59806, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem removeKey_mem (k : Nat) (l : List HtabEntry) (x : HtabEntry) (h : x ∈ removeKey k l) : x ∈ l := by
  induction l <;> first | grind [removeKey] | grind (splits := 20) [removeKey, Option.isSome]
theorem updateKey_len_le (k v : Nat) (l : List HtabEntry) : (updateKey k v l).length ≤ l.length := by
  induction l <;> first | grind [updateKey] | grind (splits := 20) [updateKey, Option.isSome]
theorem updateKey_len_eq (k v : Nat) (l : List HtabEntry) : (updateKey k v l).length = l.length := by
  induction l <;> first | grind [updateKey] | grind (splits := 20) [updateKey, Option.isSome]
theorem removeKey_gm (k : Nat) (l : List HtabEntry) (x : HtabEntry) (h : x ∈ removeKey k l) : x ∈ l := by
  induction l <;> first | grind [removeKey] | grind (splits := 20) [removeKey, Option.isSome]
theorem removeKey_gk (k : Nat) (l : List HtabEntry) (x : HtabEntry) (h : x ∈ l) (hc : ¬(x.key == k)) : x ∈ removeKey k l := by
  induction l <;> first | grind [removeKey] | grind (splits := 20) [removeKey, Option.isSome]
theorem lookupKey_m_hh (k : Nat) (l : List HtabEntry) : lookupKey k l = none ↔ ∀ e ∈ l, e.key ≠ k := by
  induction l with
  | nil => simp [lookupKey]
  | cons a0 t ih => simp only [lookupKey]; first | grind | (split <;> grind)
theorem keysDistinct_n_hh (l : List HtabEntry) : (keysDistinct l) ↔ (l.map (·.key)).Nodup := by
  induction l with
  | nil => simp [keysDistinct]
  | cons a0 t ih => simp only [keysDistinct, List.map_cons, List.nodup_cons, List.mem_map, ih, lookupKey_m_hh]; first | done | grind
theorem keysDistinct_ap_id (a : HtabEntry) (l : List HtabEntry) (h : keysDistinct l) (h2 : ∀ x ∈ l, x.key ≠ a.key) : keysDistinct (l ++ [a]) := by
  rw [keysDistinct_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateKey_key_s_hh (k v : Nat) (l : List HtabEntry) : ((updateKey k v l).map (·.key)).Sublist (l.map (·.key)) := by
  induction l with
  | nil => simp [updateKey]
  | cons a0 t ih =>
    simp only [updateKey, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem keysDistinct_updateKey_id (k v : Nat) (l : List HtabEntry) (h : keysDistinct l) : keysDistinct (updateKey k v l) := by
  rw [keysDistinct_n_hh] at h ⊢; exact h.sublist (updateKey_key_s_hh k v l)
theorem removeKey_key_s_hh (k : Nat) (l : List HtabEntry) : ((removeKey k l).map (·.key)).Sublist (l.map (·.key)) := by
  induction l with
  | nil => simp [removeKey]
  | cons a0 t ih =>
    simp only [removeKey, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem keysDistinct_removeKey_id (k : Nat) (l : List HtabEntry) (h : keysDistinct l) : keysDistinct (removeKey k l) := by
  rw [keysDistinct_n_hh] at h ⊢; exact h.sublist (removeKey_key_s_hh k l)
--w122
theorem ln (k : Nat) (l : List HtabEntry) : lookupKey k l = none ↔ ∀ e ∈ l, e.key ≠ k := by
  induction l with
  | nil => simp [lookupKey]
  | cons a t ih => simp only [lookupKey, List.forall_mem_cons]; split
                   · rename_i c; simp at c; simp [c]
                   · rename_i c; simp at c; simp [ih, c]
theorem ka (k v : Nat) (l : List HtabEntry) (h : keysDistinct l) (h1 : lookupKey k l = none) : keysDistinct (l ++ [{ key := k, val := v }]) := by
  induction l with
  | nil => exact ⟨rfl, trivial⟩
  | cons a t ih => rw [ln] at h1; refine ⟨(ln _ _).2 fun x hx => ?_, ih h.2 ((ln _ _).2 fun x hx => h1 x (by simp [hx]))⟩
                   rcases List.mem_append.1 hx with g | g
                   · exact (ln _ _).1 h.1 x g
                   · simp at g; subst g; exact fun e => h1 a (by simp) e.symm
theorem um (k v : Nat) (l : List HtabEntry) : (updateKey k v l).length = l.length ∧ ∀ x ∈ updateKey k v l, ∃ y ∈ l, x.key = y.key := by
  induction l with
  | nil => simp [updateKey]
  | cons a t ih => simp only [updateKey]; split
                   · rename_i c; simp at c; refine ⟨rfl, fun x hx => ?_⟩; rcases List.mem_cons.1 hx with g | g
                     · exact ⟨a, by simp, by rw [g, c]⟩
                     · exact ⟨x, by simp [g], rfl⟩
                   · refine ⟨by simp [ih.1], fun x hx => ?_⟩; rcases List.mem_cons.1 hx with g | g
                     · exact ⟨a, by simp, by rw [g]⟩
                     · obtain ⟨y, h1, h2⟩ := ih.2 x g; exact ⟨y, by simp [h1], h2⟩
theorem ku (k v : Nat) (l : List HtabEntry) (h : keysDistinct l) : keysDistinct (updateKey k v l) := by
  induction l with
  | nil => exact h
  | cons a t ih => simp only [updateKey]; split
                   · rename_i c; simp at c; refine ⟨?_, h.2⟩; dsimp only; rw [← c]; exact h.1
                   · refine ⟨(ln _ _).2 fun x hx => ?_, ih h.2⟩; obtain ⟨y, h1, h2⟩ := (um _ _ _).2 x hx; rw [h2]; exact (ln _ _).1 h.1 y h1
theorem rk (k : Nat) (l : List HtabEntry) (h : keysDistinct l) : keysDistinct (removeKey k l) ∧ (∀ x ∈ removeKey k l, x ∈ l) ∧ (lookupKey k l ≠ none → l.length = (removeKey k l).length + 1) := by
  induction l with
  | nil => simp [removeKey, lookupKey, keysDistinct]
  | cons a t ih => obtain ⟨p, q, r⟩ := ih h.2; simp only [removeKey, lookupKey]; split
                   · exact ⟨h.2, fun x hx => by simp [hx], fun _ => rfl⟩
                   · refine ⟨⟨(ln _ _).2 fun x hx => (ln _ _).1 h.1 x (q x hx), p⟩, fun x hx => ?_, fun g => by simp [r g]⟩
                     rcases List.mem_cons.1 hx with g | g
                     · simp [g]
                     · simp [q x g]
theorem rz (k v : Nat) (l : List HtabEntry) (h : keysDistinct l) (e : lookupKey k l = some v) : l.length = (removeKey k l).length + 1 := (rk k l h).2.2 (by simp [e])
--stepalt exact ka _ _ _ h.2.2.1 (by assumption)
--stepalt exact ku _ _ _ h.2.2.1
--stepalt exact (rk _ _ h.2.2.1).1
--stepalt have q := rz _ _ _ h.2.2.1 (by assumption); omega
--stepalt rw [(um _ _ _).1]; omega

--nohint ln
--nohint ka
--nohint um
--nohint ku
--nohint rk
--nohint rz
theorem la (j k v : Nat) (l : List HtabEntry) (h : lookupKey k l = none) : lookupKey j (l ++ [{ key := k, val := v }]) = if j = k then some v else lookupKey j l := by
  induction l with
  | nil => simp only [List.nil_append, lookupKey]; by_cases c : j = k
           · simp [c]
           · simp [c, Ne.symm c]
  | cons a t ih => simp only [lookupKey] at h; split at h
                   · cases h
                   · rename_i c; simp only [List.cons_append, lookupKey]; split
                     · rename_i d; simp at c d; rw [if_neg (by omega)]
                     · exact ih h
theorem lu (j k v : Nat) (l : List HtabEntry) : lookupKey j (updateKey k v l) = if j = k then (if lookupKey k l = none then none else some v) else lookupKey j l := by
  induction l with
  | nil => simp [updateKey, lookupKey]
  | cons a t ih => simp only [updateKey]; by_cases c : a.key = k
                   · by_cases d : j = k
                     · simp [c, d, lookupKey]
                     · simp [c, d, Ne.symm d, lookupKey]
                   · by_cases d : a.key = j
                     · have : j ≠ k := fun e => c (d.trans e); simp [c, d, this, lookupKey]
                     · simp [c, d, lookupKey, ih]
theorem lr (j k : Nat) (l : List HtabEntry) (h : keysDistinct l) : lookupKey j (removeKey k l) = if j = k then none else lookupKey j l := by
  induction l with
  | nil => simp [removeKey, lookupKey]
  | cons a t ih => simp only [removeKey]; by_cases c : a.key = k
                   · by_cases d : j = k
                     · have := h.1; rw [c] at this; simp [c, d, this]
                     · simp [c, d, Ne.symm d, lookupKey]
                   · by_cases d : a.key = j
                     · have : j ≠ k := fun e => c (d.trans e); simp [c, d, this, lookupKey]
                     · simp [c, d, lookupKey, ih h.2]
theorem g10 (s : HtabState) (k j v : Nat) (f : UpdateFlag) (h : j ≠ k) : lookupKey j (stepHtab s (.updateElem k v f)).entries = lookupKey j s.entries := by
  simp only [stepHtab]; (repeat' split) <;> first | rfl | (rw [lu, if_neg h]) | (rename_i e _ _ _; rw [la _ _ _ _ (by assumption), if_neg h]) | (rw [la _ _ _ _ (by assumption), if_neg h])
theorem g11 (s : HtabState) (k j : Nat) (hv : ValidHtab s) (h : j ≠ k) : lookupKey j (stepHtab s (.deleteElem k)).entries = lookupKey j s.entries := by
  simp only [stepHtab]; split
  · rfl
  · dsimp only; rw [lr _ _ _ hv.2.2.1, if_neg h]
--nohint la
--nohint lu
--nohint lr
--nohint g10
--nohint g11

theorem step_ok (s : HtabState) (op : HtabOp) (h : ValidHtab s) : ValidHtab (stepHtab s op) := by
  have hv0 := h
  simp only [ValidHtab] at h
  cases op <;> (try simp only [stepHtab]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidHtab]); (repeat' apply And.intro) <;> first | omega | (exact ka _ _ _ h.2.2.1 (by assumption)) | (exact ku _ _ _ h.2.2.1) | (exact (rk _ _ h.2.2.1).1) | (have q := rz _ _ _ h.2.2.1 (by assumption); omega) | (rw [(um _ _ _).1]; omega) | grind [ValidHtab, htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id] | grind (splits := 20) [ValidHtab, Option.isSome, htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id, cases UpdateFlag] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidHtab, htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id, cases UpdateFlag]) | ((skip) <;> grind [ValidHtab, Option.isSome, htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id, cases UpdateFlag]) | (simp_all [Option.isSome]; grind [htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id]) | grind (splits := 25) (ematch := 10) [ValidHtab, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id, cases UpdateFlag]))
theorem run_ok (ops : List HtabOp) : ∀ s, ValidHtab s → ValidHtab (runHtab s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) : ValidHtab (initHtab cap) := by
  first | (simp [ValidHtab, initHtab, htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id]; done) | grind [ValidHtab, initHtab, htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id] | (simp [ValidHtab, initHtab, htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id]; omega)
theorem reach_ok (cap : Nat) (ops : List HtabOp) : ValidHtab (runHtab (initHtab cap) ops) := run_ok ops _ (init_ok cap)
grind_pattern reach_ok => runHtab (initHtab cap) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidHtab, initHtab, htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id]; done) | grind [ValidHtab, initHtab, htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id] | (simp [ValidHtab, initHtab, htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id]; omega))
  · grind [ValidHtab, stepHtab, htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id]
  · rename_i s k v h h1 h2
    have z : ¬ (s.freeSlots == 0) = true := by simp; omega
    simp only [stepHtab, h1, if_neg z]; rw [la _ _ _ _ h1, if_pos rfl]
  · grind [ValidHtab, stepHtab, htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id]
  · grind [ValidHtab, stepHtab, htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id]
  · grind [ValidHtab, stepHtab, htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id]
  · rename_i s k v h h1
    cases c : lookupKey k s.entries with
    | none => exact absurd c h1
    | some x => simp only [stepHtab, c]; rw [lu, if_pos rfl, if_neg h1]
  · grind [ValidHtab, stepHtab, htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id]
  · (simp_all [htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, initHtab, stepHtab, runHtab, ValidHtab, htabWitnessOps, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id]; done)
  · (simp_all [htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, initHtab, stepHtab, runHtab, ValidHtab, htabWitnessOps, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id]; done)
  · rename_i s k j v f h h1
    exact g10 s k j v f h1
  · rename_i s k j v f h h1
    exact g11 s k j h h1
  · rename_i s k h h1
    cases c : lookupKey k s.entries with
    | none => exact absurd c h1
    | some x => simp only [stepHtab, c]; rw [lr _ _ _ h.2.2.1, if_pos rfl]
  · grind [ValidHtab, stepHtab, htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id]
  · grind [ValidHtab, stepHtab, htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHtab]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHtab]) <;> (repeat' split) <;> first | rfl | grind [htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHtab]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHtab]) <;> (repeat' split) <;> first | rfl | grind [htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHtab]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHtab]) <;> (repeat' split) <;> first | rfl | grind [htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHtab]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHtab]) <;> (repeat' split) <;> first | rfl | grind [htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHtab]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHtab]) <;> (repeat' split) <;> first | rfl | grind [htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHtab]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHtab]) <;> (repeat' split) <;> first | rfl | grind [htabMaxCap, lookupKey, updateKey, removeKey, keysDistinct, removeKey_mem, updateKey_len_le, updateKey_len_eq, removeKey_gm, removeKey_gk, keysDistinct_ap_id, keysDistinct_updateKey_id, keysDistinct_removeKey_id]))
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
