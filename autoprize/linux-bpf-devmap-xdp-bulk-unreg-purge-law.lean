/-
  AutoPrize (autoprize.org), problem linux-bpf-devmap-xdp-bulk-unreg-purge-law
  Accepted 2026-12-31, proof id 60193, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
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
--auto
theorem nk (l : List (Nat × List Nat)) : noDupKeys l ↔ (l.map Prod.fst).Nodup := by
  induction l with
  | nil => simp [noDupKeys]
  | cons a t ih => obtain ⟨k, q⟩ := a; simp only [noDupKeys, List.map_cons, List.nodup_cons, ih]; refine and_congr_left (fun _ => ⟨fun h m => ?_, fun h q m => h (List.mem_map.2 ⟨_, m, rfl⟩)⟩)
                   obtain ⟨⟨x, y⟩, m1, m2⟩ := List.mem_map.1 m; have m2 : x = k := m2
                   exact h y (m2 ▸ m1)
theorem rs (i : Nat) (l : List (Nat × List Nat)) : (removeBulkQ i l).Sublist l ∧ (getBulkQ i l).length + totalQueued (removeBulkQ i l) = totalQueued l := by
  induction l with
  | nil => exact ⟨List.Sublist.refl _, rfl⟩
  | cons a t ih => obtain ⟨k, q⟩ := a; simp only [removeBulkQ, getBulkQ]; split
                   · exact ⟨List.sublist_cons_self _ _, rfl⟩
                   · simp only [totalQueued]; exact ⟨ih.1.cons₂ _, by omega⟩
theorem rn (i : Nat) (l : List (Nat × List Nat)) (n : noDupKeys l) : ∀ p ∈ removeBulkQ i l, p.1 ≠ i := by
  induction l with
  | nil => intro p m; cases m
  | cons a t ih => obtain ⟨k, q⟩ := a; simp only [removeBulkQ]; split
                   · rename_i c; have c : k = i := by simpa using c
                     intro p m e; exact n.1 p.2 (by rw [c, ← e]; exact m)
                   · rename_i c; exact List.forall_mem_cons.2 ⟨by simpa using c, ih n.2⟩
theorem gb (i : Nat) (l : List (Nat × List Nat)) : getBulkQ i l = [] ∨ (i, getBulkQ i l) ∈ l := by
  induction l with
  | nil => exact Or.inl rfl
  | cons a t ih => obtain ⟨k, q⟩ := a; simp only [getBulkQ]; split
                   · rename_i c; have c : k = i := by simpa using c
                     rw [c]; exact Or.inr (by simp)
                   · exact ih.imp id (List.mem_cons_of_mem _)
theorem ge (i : Nat) (l : List (Nat × List Nat)) (n : noDupKeys l) : getBulkQ i (removeBulkQ i l) = [] := (gb i _).resolve_right (fun m => rn i l n _ m rfl)
theorem kn (i : Nat) (l : List (Nat × List Nat)) (n : noDupKeys l) : noDupKeys (removeBulkQ i l) := by rw [nk] at n ⊢; exact n.sublist ((rs i l).1.map _)
theorem sb (i f : Nat) (q : List Nat) (l : List (Nat × List Nat)) : (∀ p ∈ setBulkQ i (f :: q) l, p ∈ l ∨ p = (i, f :: q)) ∧ totalQueued (setBulkQ i (f :: q) l) + (getBulkQ i l).length = totalQueued l + (q.length + 1) := by
  induction l with
  | nil => simp [setBulkQ, totalQueued, getBulkQ]
  | cons a t ih =>
    obtain ⟨k, o⟩ := a; simp only [setBulkQ, getBulkQ, List.isEmpty_cons, Bool.false_eq_true, if_false]; split
    · rename_i c; have c : k = i := by simpa using c
      rw [c]; exact ⟨fun p m => (List.mem_cons.1 m).elim Or.inr (fun g => Or.inl (List.mem_cons_of_mem _ g)), by simp only [totalQueued, List.length_cons]; omega⟩
    · exact ⟨fun p m => (List.mem_cons.1 m).elim (fun g => Or.inl (by rw [g]; simp)) (fun g => (ih.1 p g).imp (List.mem_cons_of_mem _) id), by simp only [totalQueued]; omega⟩
theorem sn (i f : Nat) (q : List Nat) (l : List (Nat × List Nat)) (n : noDupKeys l) : noDupKeys (setBulkQ i (f :: q) l) := by
  induction l with
  | nil => simp [setBulkQ, noDupKeys]
  | cons a t ih =>
    obtain ⟨k, o⟩ := a; simp only [setBulkQ, List.isEmpty_cons, Bool.false_eq_true, if_false]; split
    · exact n
    · rename_i c; refine ⟨fun z m => ?_, ih n.2⟩; rcases (sb i f q t).1 _ m with g | g
      · exact n.1 z g
      · exact c (by have := congrArg Prod.fst g; simpa using this)
theorem sl (l : List (Option Nat)) : ∀ i v, (setSlot l i v).length = l.length := by
  induction l with
  | nil => intro i v; rfl
  | cons a t ih => intro i v; cases i with
    | zero => rfl
    | succ i => simp only [setSlot, List.length_cons, ih]
theorem ss (v : Option Nat) (j : Nat) (l : List (Option Nat)) : ∀ i k, getSlot (setSlot l i v) k = some j → v = some j ∨ getSlot l k = some j := by
  induction l with
  | nil => intro i k h; cases h
  | cons a t ih => intro i k h; cases i with
    | zero => cases k with
      | zero => exact Or.inl h
      | succ k => exact Or.inr h
    | succ i => cases k with
      | zero => exact Or.inr h
      | succ k => exact ih i k h
theorem sm (i j : Nat) (l : List (Option Nat)) : ∀ k, getSlot (l.map (fun o => if o == some i then none else o)) k = some j → j ≠ i ∧ getSlot l k = some j := by
  induction l with
  | nil => intro k h; cases h
  | cons a t ih => intro k h; cases k with
    | zero => have h : (if a == some i then none else a) = some j := h
              split at h
              · cases h
              · rename_i c; subst h; exact ⟨fun e => c (by rw [e]; simp), rfl⟩
    | succ k => exact ih k h
theorem gr (n j : Nat) : ∀ k, getSlot (List.replicate n none) k = some j → False := by
  induction n with
  | zero => intro k h; cases h
  | succ n ih => intro k h; cases k with
    | zero => cases h
    | succ k => exact ih k h
theorem ii (n : Nat) : ValidDevMap (initDevMap n) := ⟨List.length_replicate, trivial, fun k j h => (gr _ _ _ h).elim, fun i q m => (by cases m), rfl⟩
--nohint nk
--nohint rs
--nohint rn
--nohint gb
--nohint ge
--nohint kn
--nohint sb
--nohint sn
--nohint sl
--nohint ss
--nohint sm
--nohint gr
--nohint ii

set_option maxHeartbeats 0 in
theorem step_ok (s : DevMapState) (op : DevMapOp) (h : ValidDevMap s) : ValidDevMap (stepDevMap s op) := by
  simp only [ValidDevMap] at h
  cases op <;> (try simp only [stepDevMap]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidDevMap]); (repeat' apply And.intro)))
  · omega
  · grind [noDupKeys]
  · grind [getSlot]
  · grind [DEV_MAP_BULK_SIZE]
  · omega
  · grind []
  · exact kn _ _ h.2.1
  · intro k j g; obtain ⟨a, b⟩ := sm _ _ _ _ g; exact List.mem_filter.2 ⟨h.2.2.1 k j b, by simpa using a⟩
  · intro j q m; have a := h.2.2.2.1 j q ((rs _ _).1.subset m); exact ⟨List.mem_filter.2 ⟨a.1, by simpa using rn _ _ h.2.1 _ m⟩, a.2⟩
  · rename_i i; have := (rs i s.bulkQ).2; have := h.2.2.2.2; omega
  · exact (sl _ _ _).trans h.1
  · grind [noDupKeys]
  · rename_i c; simp only [Bool.and_eq_true, List.contains_iff_mem] at c; intro k j g; rcases ss _ _ _ _ _ g with q | q
    · cases q; exact c.2
    · exact h.2.2.1 k j q
  · grind [DEV_MAP_BULK_SIZE]
  · omega
  · exact (sl _ _ _).trans h.1
  · grind [noDupKeys]
  · intro k j g; rcases ss _ _ _ _ _ g with q | q
    · cases q
    · exact h.2.2.1 k j q
  · grind [DEV_MAP_BULK_SIZE]
  · omega
  · omega
  · grind [getSlot, noDupKeys]
  · grind [getSlot]
  · grind [DEV_MAP_BULK_SIZE, getSlot]
  · omega
  · omega
  · exact kn _ _ h.2.1
  · grind [DEV_MAP_BULK_SIZE, getSlot, getBulkQ]
  · exact fun j q m => h.2.2.2.1 j q ((rs _ _).1.subset m)
  · rename_i i _ c; have c : (getBulkQ i s.bulkQ).length + 1 = DEV_MAP_BULK_SIZE := by simpa using c
    have := (rs i s.bulkQ).2; have := h.2.2.2.2; omega
  · omega
  · exact sn _ _ _ _ h.2.1
  · grind [DEV_MAP_BULK_SIZE, getSlot, getBulkQ]
  · rename_i i e c; have c : ¬ (getBulkQ i s.bulkQ).length + 1 = DEV_MAP_BULK_SIZE := by simpa using c
    intro j q m; rcases (sb _ _ _ _).1 _ m with g | g
    · exact h.2.2.2.1 j q g
    · cases g; refine ⟨h.2.2.1 _ _ e, ?_⟩; have l : (getBulkQ i s.bulkQ).length < DEV_MAP_BULK_SIZE := by
        rcases gb i s.bulkQ with z | z
        · rw [z]; decide
        · exact (h.2.2.2.1 _ _ z).2
      rw [List.length_cons]; omega
  · rename_i f _ i _ _; have := (sb i f (getBulkQ i s.bulkQ) s.bulkQ).2; have := h.2.2.2.2; omega
  · omega
  · grind [noDupKeys]
  · grind [getSlot]
  · grind [DEV_MAP_BULK_SIZE]
  · grind [totalQueued]
theorem run_ok (ops : List DevMapOp) : ∀ s, ValidDevMap s → ValidDevMap (runDevMap s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ (ii _)
  · (simp_all [DEV_MAP_BULK_SIZE, getSlot, setSlot, getBulkQ, setBulkQ, removeBulkQ, totalQueued, noDupKeys, initDevMap, stepDevMap, runDevMap, ValidDevMap, wBurst16, wDevOps]; done)
  · rename_i g; exact (sm _ _ _ _ g).1 rfl
  · rename_i h; exact ge _ _ h.2.1
  · rename_i s k i f h g c; have e : (stepDevMap s (.xdpRedirect k f)).bulkQ = removeBulkQ i s.bulkQ := by simp only [stepDevMap, g]; rw [if_pos (by simpa using c)]
    rw [e]; exact ge _ _ h.2.1
  · (simp_all [DEV_MAP_BULK_SIZE, getSlot, setSlot, getBulkQ, setBulkQ, removeBulkQ, totalQueued, noDupKeys, initDevMap, stepDevMap, runDevMap, ValidDevMap, wBurst16, wDevOps]; done)
  · rfl
  · rfl
  · exact run_ok _ _ (ii _)
  · decide +kernel
  · decide +kernel
  · exact run_ok _ _ (ii _)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact run_ok _ _ (ii _)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
