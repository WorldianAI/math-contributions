/-
  AutoPrize (autoprize.org), problem linux-bpf-local-storage-memcg-unlink-law
  Accepted 2026-12-31, proof id 60171, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumElemSizes_append (l m : List StorageElem) : sumElemSizes (l ++ m) = sumElemSizes l + sumElemSizes m := by
  induction l <;> first | grind [sumElemSizes] | grind (splits := 20) [sumElemSizes, Option.isSome]
theorem updateInPlace_len_le (oid mid newVal : Nat) (l : List StorageElem) : (updateInPlace oid mid newVal l).length ≤ l.length := by
  induction l <;> first | grind [updateInPlace] | grind (splits := 20) [updateInPlace, Option.isSome]
theorem updateInPlace_len_eq (oid mid newVal : Nat) (l : List StorageElem) : (updateInPlace oid mid newVal l).length = l.length := by
  induction l <;> first | grind [updateInPlace] | grind (splits := 20) [updateInPlace, Option.isSome]
theorem sumElemSizes_updateInPlace_eq (oid mid newVal : Nat) (l : List StorageElem) : sumElemSizes (updateInPlace oid mid newVal l) = sumElemSizes l := by
  induction l <;> first | grind [updateInPlace, sumElemSizes] | grind (splits := 20) [updateInPlace, sumElemSizes, Option.isSome]
theorem sumElemSizes_updateInPlace_le (oid mid newVal : Nat) (l : List StorageElem) : sumElemSizes (updateInPlace oid mid newVal l) ≤ sumElemSizes l := by
  induction l <;> first | grind [updateInPlace, sumElemSizes] | grind (splits := 20) [updateInPlace, sumElemSizes, Option.isSome]
theorem hasOwner_ex_ownerId (k : Nat) (l : List Owner) : hasOwner k l = true ↔ ∃ e ∈ l, e.ownerId = k := by
  induction l <;> first | grind [hasOwner] | grind (splits := 20) [hasOwner, Option.isSome]
theorem hasOwner_gx (oid : Nat) (l : List Owner) : hasOwner oid l = true ↔ ∃ x ∈ l, ((x.ownerId == oid)) := by
  induction l <;> first | grind [hasOwner] | grind (splits := 20) [hasOwner, Option.isSome]
theorem hasKey_gx (oid mid : Nat) (l : List StorageElem) : hasKey oid mid l = true ↔ ∃ x ∈ l, ((x.ownerId == oid && x.mapId == mid)) := by
  induction l <;> first | grind [hasKey] | grind (splits := 20) [hasKey, Option.isSome]
theorem findElem_gs (oid mid : Nat) (l : List StorageElem) (x : StorageElem) (h : findElem oid mid l = some x) : x ∈ l ∧ (x.ownerId == oid && x.mapId == mid) := by
  induction l <;> first | grind [findElem] | grind (splits := 20) [findElem, Option.isSome]
theorem findElem_gn (oid mid : Nat) (l : List StorageElem) (h : findElem oid mid l = none) : ∀ x ∈ l, ¬(x.ownerId == oid && x.mapId == mid) := by
  induction l <;> first | grind [findElem] | grind (splits := 20) [findElem, Option.isSome]
theorem hasOwner_app_or (oid : Nat) (l m : List Owner) : hasOwner oid (l ++ m) = (hasOwner oid l || hasOwner oid m) := by
  induction l <;> first | grind [hasOwner] | grind (splits := 20) [hasOwner, Option.isSome]
theorem hasKey_app_or (oid mid : Nat) (l m : List StorageElem) : hasKey oid mid (l ++ m) = (hasKey oid mid l || hasKey oid mid m) := by
  induction l <;> first | grind [hasKey] | grind (splits := 20) [hasKey, Option.isSome]
theorem sumElemSizes_app_add  (l m : List StorageElem) : sumElemSizes  (l ++ m) = sumElemSizes  l + sumElemSizes  m := by
  induction l <;> first | grind [sumElemSizes] | grind (splits := 20) [sumElemSizes, Option.isSome]
theorem hasOwner_m_hh (k : Nat) (l : List Owner) : hasOwner k l = false ↔ ∀ e ∈ l, e.ownerId ≠ k := by
  induction l with
  | nil => simp [hasOwner]
  | cons a0 t ih => simp only [hasOwner]; first | grind | (split <;> grind)
theorem noDupOwners_n_hh (l : List Owner) : (noDupOwners l) ↔ (l.map (·.ownerId)).Nodup := by
  induction l with
  | nil => simp [noDupOwners]
  | cons a0 t ih => simp only [noDupOwners, List.map_cons, List.nodup_cons, List.mem_map, ih, hasOwner_m_hh]; first | done | grind
theorem noDupOwners_ap_id (a : Owner) (l : List Owner) (h : noDupOwners l) (h2 : ∀ x ∈ l, x.ownerId ≠ a.ownerId) : noDupOwners (l ++ [a]) := by
  rw [noDupOwners_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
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
theorem noDupOwners_Owner_ownerId_uq_hh (l : List Owner) (hn : noDupOwners l) (x y : Owner) (hx : x ∈ l) (hy : y ∈ l) (e : x.ownerId = y.ownerId) : x = y := by
  rw [noDupOwners_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem findElem_pk_hh (oid0 mid0 : Nat) (l : List StorageElem) (e : StorageElem) (h : findElem oid0 mid0 l = some e) : e ∈ l ∧ (e.ownerId == oid0 && e.mapId == mid0) := by
  induction l generalizing e with
  | nil => simp [findElem] at h
  | cons a0 t ih => first | grind [findElem] | (simp only [findElem] at h; (repeat' split at h) <;> grind)
grind_pattern findElem_pk_hh => findElem oid0 mid0 l, some e
theorem findElem_pk (oid0 mid0 : Nat) (l : List StorageElem) (e : StorageElem) (h : findElem oid0 mid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findElem] at h
  | cons a0 t ih => first | grind [findElem] | (simp only [findElem] at h; (repeat' split at h) <;> grind)
theorem sumElemSizes_ml_hh  (l : List StorageElem) (e : StorageElem) (h : e ∈ l) : sumElemSizes  [e] ≤ sumElemSizes  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumElemSizes]; omega
                    · have := ih g; simp only [sumElemSizes] at *; omega
grind_pattern sumElemSizes_ml_hh => sumElemSizes  l, e ∈ l
theorem sumElemSizes_updateInPlace_lx_hh  (oid0 mid0 newVal0 : Nat) (l : List StorageElem) : sumElemSizes  (updateInPlace oid0 mid0 newVal0 l) ≤ sumElemSizes  l := by
  induction l with
  | nil => simp [updateInPlace, sumElemSizes]
  | cons a0 t ih => simp only [updateInPlace, sumElemSizes]; (repeat' split) <;> simp_all [sumElemSizes] <;> omega
grind_pattern sumElemSizes_updateInPlace_lx_hh => sumElemSizes  (updateInPlace oid0 mid0 newVal0 l)
--auto
theorem hk (o m : Nat) (l : List StorageElem) : hasKey o m l = false ↔ ∀ e ∈ l, ¬ (e.ownerId = o ∧ e.mapId = m) := by
  induction l with
  | nil => simp [hasKey]
  | cons a t ih => rw [List.forall_mem_cons, ← ih]; simp only [hasKey, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨fun h => ⟨fun q => h.1.elim (fun z => z q.1) (fun z => z q.2), h.2⟩, fun h => ⟨Decidable.not_and_iff_not_or_not.1 h.1, h.2⟩⟩
def PK (l : List StorageElem) : Prop := l.Pairwise (fun a b => ¬ (b.ownerId = a.ownerId ∧ b.mapId = a.mapId))
theorem uk (l : List StorageElem) : uniqueOwnerMapKeys l ↔ PK l := by
  unfold PK; induction l with
  | nil => simp [uniqueOwnerMapKeys]
  | cons a t ih => rw [List.pairwise_cons, ← ih, ← hk]; exact Iff.rfl
theorem ui (o m v : Nat) (l : List StorageElem) : ∀ e ∈ updateInPlace o m v l, ∃ x ∈ l, e.ownerId = x.ownerId ∧ e.mapId = x.mapId := by
  induction l with
  | nil => intro e h; cases h
  | cons a t ih =>
    intro e h; simp only [updateInPlace] at h; split at h <;> rcases List.mem_cons.1 h with g | g
    · exact ⟨a, by simp, by rw [g], by rw [g]⟩
    · exact ⟨e, List.mem_cons_of_mem _ g, rfl, rfl⟩
    · exact ⟨a, by simp, by rw [g], by rw [g]⟩
    · obtain ⟨x, x1, x2⟩ := ih e g; exact ⟨x, List.mem_cons_of_mem _ x1, x2⟩
theorem up (o m v : Nat) (l : List StorageElem) (h : PK l) : PK (updateInPlace o m v l) := by
  unfold PK at *; induction l with
  | nil => exact h
  | cons a t ih =>
    rw [List.pairwise_cons] at h; simp only [updateInPlace]; split
    · exact List.pairwise_cons.2 ⟨h.1, h.2⟩
    · refine List.pairwise_cons.2 ⟨fun e he => ?_, ih h.2⟩; obtain ⟨x, x1, x2, x3⟩ := ui _ _ _ _ e he; rw [x2, x3]; exact h.1 x x1
theorem sf (p q : StorageElem → Bool) (hq : ∀ e, q e = !p e) (l : List StorageElem) : sumElemSizes l = sumElemSizes (l.filter p) + sumElemSizes (l.filter q) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.filter_cons, hq]; cases p a <;> simp [sumElemSizes] <;> omega
theorem fd (o m : Nat) (l : List StorageElem) (h : PK l) : ∀ e, findElem o m l = some e → sumElemSizes l = e.elemSize + sumElemSizes (l.filter (fun x => !(x.ownerId == o && x.mapId == m))) := by
  unfold PK at h; induction l with
  | nil => intro e q; cases q
  | cons a t ih =>
    intro e q; rw [List.pairwise_cons] at h; simp only [findElem] at q; split at q
    · rename_i c; cases q; rw [List.filter_cons, if_neg (by rw [c]; simp), List.filter_eq_self.2, sumElemSizes]
      intro x hx; have z := h.1 x hx; simp only [Bool.and_eq_true, beq_iff_eq] at c; rw [c.1, c.2] at z; simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]; exact Decidable.not_and_iff_not_or_not.1 z
    · rename_i c; rw [List.filter_cons, if_pos (by simp only [Bool.not_eq_true] at c; rw [c]; rfl)]; simp only [sumElemSizes]; rw [ih h.2 e q]; omega
def kl (k : Nat) (o : Owner) : Owner := if o.ownerId == k then { o with alive := false } else o
theorem ki (k : Nat) (o : Owner) : (kl k o).ownerId = o.ownerId := by unfold kl; split <;> rfl
theorem ho (k j : Nat) (l : List Owner) : hasOwner j (l.map (kl k)) = hasOwner j l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, hasOwner, ki, ih]
theorem nd (k : Nat) (l : List Owner) (h : noDupOwners l) : noDupOwners (l.map (kl k)) := by
  induction l with
  | nil => trivial
  | cons a t ih => simp only [List.map_cons, noDupOwners, ki, ho]; exact ⟨h.1, ih h.2⟩
theorem al (k j : Nat) (n : j ≠ k) (l : List Owner) : isAliveOwner j (l.map (kl k)) = isAliveOwner j l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, isAliveOwner, ki, ih]; split
                   · rename_i c; unfold kl; rw [if_neg]; simp at c ⊢; omega
                   · rfl
theorem ak (k : Nat) (l : List Owner) : isAliveOwner k (l.map (kl k)) = false := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, isAliveOwner, ki, ih]; split
                   · rename_i c; unfold kl; rw [if_pos c]
                   · rfl
theorem un (l : List StorageElem) (h : PK l) (x y : StorageElem) (hx : x ∈ l) (hy : y ∈ l) (e : x.ownerId = y.ownerId) (f : x.mapId = y.mapId) : x = y := by
  unfold PK at h; induction l with
  | nil => cases hx
  | cons a t ih =>
    rw [List.pairwise_cons] at h; rcases List.mem_cons.1 hx with g | g <;> rcases List.mem_cons.1 hy with k | k
    · rw [g, k]
    · rw [g] at e f; exact absurd ⟨e.symm, f.symm⟩ (h.1 y k)
    · rw [k] at e f; exact absurd ⟨e, f⟩ (h.1 x g)
    · exact ih h.2 g k
theorem sk (k : Nat) (l : List StorageElem) : sumElemSizes l = sumElemSizes (l.filter (fun e => e.ownerId == k)) + sumElemSizes (l.filter (fun e => e.ownerId != k)) := sf _ _ (fun _ => rfl) l
--nohint hk
--nohint PK
--nohint uk
--nohint ui
--nohint up
--nohint sf
--nohint fd
--nohint kl
--nohint ki
--nohint ho
--nohint nd
--nohint al
--nohint ak
--nohint un
--nohint sk

set_option maxHeartbeats 0 in
theorem step_ok (s : LocalStorageSys) (op : LsOp) (h : ValidLs s) : ValidLs (stepLs s op) := by
  simp only [ValidLs] at h
  cases op <;> (try simp only [stepLs]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidLs]); (repeat' apply And.intro)))
  · grind [hasOwner, hasOwner_ex_ownerId, hasOwner_gx, hasOwner_app_or]
  · grind [hasOwner, noDupOwners, hasOwner_ex_ownerId, hasOwner_gx, hasOwner_app_or, noDupOwners_ap_id]
  · grind [hasOwner, uniqueOwnerMapKeys, hasOwner_ex_ownerId, hasOwner_gx, hasOwner_app_or]
  · omega
  · omega
  · omega
  · grind [hasOwner, isAliveOwner, hasOwner_ex_ownerId, hasOwner_gx, hasOwner_app_or]
  · grind [isAliveOwner, hasKey, noDupOwners, hasKey_gx, hasKey_app_or, noDupOwners_ap_id]
  · exact (uk _).2 (up _ _ _ _ ((uk _).1 h.2.1))
  · grind [isAliveOwner, hasKey, updateInPlace, sumElemSizes, sumElemSizes_append, updateInPlace_len_le, updateInPlace_len_eq, sumElemSizes_updateInPlace_eq, sumElemSizes_updateInPlace_le, hasKey_gx, hasKey_app_or, sumElemSizes_app_add]
  · omega
  · omega
  · intro e he; obtain ⟨x, x1, x2, _⟩ := ui _ _ _ _ e he; rw [x2]; exact h.2.2.2.2.2 x x1
  · grind [isAliveOwner, hasKey, noDupOwners, hasKey_gx, hasKey_app_or, noDupOwners_ap_id]
  · grind [isAliveOwner, hasKey, hasKey_gx, hasKey_app_or]
  · grind [isAliveOwner, hasKey, uniqueOwnerMapKeys, hasKey_gx, hasKey_app_or]
  · grind [isAliveOwner, hasKey, sumElemSizes, sumElemSizes_append, hasKey_gx, hasKey_app_or, sumElemSizes_app_add]
  · grind [isAliveOwner, hasKey, hasKey_gx, hasKey_app_or]
  · omega
  · grind [isAliveOwner, hasKey, hasKey_gx, hasKey_app_or]
  · grind [findElem, noDupOwners, findElem_gs, findElem_gn, noDupOwners_ap_id, findElem_pk]
  · exact (uk _).2 (List.Pairwise.filter _ ((uk _).1 h.2.1))
  · have q := fd _ _ _ ((uk _).1 h.2.1) _ (by assumption); have a := h.2.2.1; omega
  · omega
  · grind [findElem, sumElemSizes, findElem_gs, findElem_gn, findElem_pk]
  · grind [isAliveOwner, findElem, findElem_gs, findElem_gn, findElem_pk]
  · exact nd _ _ h.1
  · exact (uk _).2 (List.Pairwise.filter _ ((uk _).1 h.2.1))
  · rename_i k; have q := sk k s.elems; have a := h.2.2.1; omega
  · omega
  · rename_i k; have q := sk k s.elems; have a := h.2.2.1; have b := h.2.2.2.2.1; omega
  · rename_i k; intro e he; have z := List.mem_filter.1 he; exact (al k _ (by simpa using z.2) s.owners).trans (h.2.2.2.2.2 e z.1)
theorem run_ok (ops : List LsOp) : ∀ s, ValidLs s → ValidLs (runLs s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (limit : Nat) : ValidLs (initLs limit) := by
  first | (simp [ValidLs, initLs, hasOwner, isAliveOwner, hasKey, findElem, updateInPlace, sumElemSizes, noDupOwners, uniqueOwnerMapKeys, sumElemSizes_append, updateInPlace_len_le, updateInPlace_len_eq, sumElemSizes_updateInPlace_eq, sumElemSizes_updateInPlace_le, hasOwner_ex_ownerId, hasOwner_gx, hasKey_gx, findElem_gs, findElem_gn, hasOwner_app_or, hasKey_app_or, sumElemSizes_app_add, noDupOwners_ap_id, findElem_pk]; done) | grind [ValidLs, initLs, hasOwner, isAliveOwner, hasKey, findElem, updateInPlace, sumElemSizes, noDupOwners, uniqueOwnerMapKeys, sumElemSizes_append, updateInPlace_len_le, updateInPlace_len_eq, sumElemSizes_updateInPlace_eq, sumElemSizes_updateInPlace_le, hasOwner_ex_ownerId, hasOwner_gx, hasKey_gx, findElem_gs, findElem_gn, hasOwner_app_or, hasKey_app_or, sumElemSizes_app_add, noDupOwners_ap_id, findElem_pk] | (simp [ValidLs, initLs, hasOwner, isAliveOwner, hasKey, findElem, updateInPlace, sumElemSizes, noDupOwners, uniqueOwnerMapKeys, sumElemSizes_append, updateInPlace_len_le, updateInPlace_len_eq, sumElemSizes_updateInPlace_eq, sumElemSizes_updateInPlace_le, hasOwner_ex_ownerId, hasOwner_gx, hasKey_gx, findElem_gs, findElem_gn, hasOwner_app_or, hasKey_app_or, sumElemSizes_app_add, noDupOwners_ap_id, findElem_pk]; omega)
theorem reach_ok (limit : Nat) (ops : List LsOp) : ValidLs (runLs (initLs limit) ops) := run_ok ops _ (init_ok limit)
grind_pattern reach_ok => runLs (initLs limit) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidLs, initLs, hasOwner, isAliveOwner, hasKey, findElem, updateInPlace, sumElemSizes, noDupOwners, uniqueOwnerMapKeys, sumElemSizes_append, updateInPlace_len_le, updateInPlace_len_eq, sumElemSizes_updateInPlace_eq, sumElemSizes_updateInPlace_le, hasOwner_ex_ownerId, hasOwner_gx, hasKey_gx, findElem_gs, findElem_gn, hasOwner_app_or, hasKey_app_or, sumElemSizes_app_add, noDupOwners_ap_id, findElem_pk]; done) | grind [ValidLs, initLs, hasOwner, isAliveOwner, hasKey, findElem, updateInPlace, sumElemSizes, noDupOwners, uniqueOwnerMapKeys, sumElemSizes_append, updateInPlace_len_le, updateInPlace_len_eq, sumElemSizes_updateInPlace_eq, sumElemSizes_updateInPlace_le, hasOwner_ex_ownerId, hasOwner_gx, hasKey_gx, findElem_gs, findElem_gn, hasOwner_app_or, hasKey_app_or, sumElemSizes_app_add, noDupOwners_ap_id, findElem_pk] | (simp [ValidLs, initLs, hasOwner, isAliveOwner, hasKey, findElem, updateInPlace, sumElemSizes, noDupOwners, uniqueOwnerMapKeys, sumElemSizes_append, updateInPlace_len_le, updateInPlace_len_eq, sumElemSizes_updateInPlace_eq, sumElemSizes_updateInPlace_le, hasOwner_ex_ownerId, hasOwner_gx, hasKey_gx, findElem_gs, findElem_gn, hasOwner_app_or, hasKey_app_or, sumElemSizes_app_add, noDupOwners_ap_id, findElem_pk]; omega))
  · rename_i s a b h i j k l; exact un _ ((uk _).1 h.2.1) _ _ i j k l
  · grind [ValidLs, stepLs, hasOwner, isAliveOwner, hasKey, findElem, updateInPlace, sumElemSizes, noDupOwners, uniqueOwnerMapKeys, sumElemSizes_append, updateInPlace_len_le, updateInPlace_len_eq, sumElemSizes_updateInPlace_eq, sumElemSizes_updateInPlace_le, hasOwner_ex_ownerId, hasOwner_gx, hasKey_gx, findElem_gs, findElem_gn, hasOwner_app_or, hasKey_app_or, sumElemSizes_app_add, noDupOwners_ap_id, findElem_pk]
  · (simp_all [hasOwner, isAliveOwner, hasKey, findElem, updateInPlace, sumElemSizes, initLs, stepLs, runLs, noDupOwners, uniqueOwnerMapKeys, ValidLs, wLsOps, sumElemSizes_append, updateInPlace_len_le, updateInPlace_len_eq, sumElemSizes_updateInPlace_eq, sumElemSizes_updateInPlace_le, hasOwner_ex_ownerId, hasOwner_gx, hasKey_gx, findElem_gs, findElem_gn, hasOwner_app_or, hasKey_app_or, sumElemSizes_app_add, noDupOwners_ap_id, findElem_pk]; done)
  · rename_i s k h; have q := sk k s.elems; have a := h.2.2.1; simp only [stepLs]; omega
  · rename_i s k m v z h _; have q : isAliveOwner k (stepLs s (.freeOwner k)).owners = false := ak k s.owners
    rw [stepLs, if_pos (by rw [q]; rfl)]
  · (with_reducible apply run_ok; first | (simp [ValidLs, initLs, hasOwner, isAliveOwner, hasKey, findElem, updateInPlace, sumElemSizes, noDupOwners, uniqueOwnerMapKeys, sumElemSizes_append, updateInPlace_len_le, updateInPlace_len_eq, sumElemSizes_updateInPlace_eq, sumElemSizes_updateInPlace_le, hasOwner_ex_ownerId, hasOwner_gx, hasKey_gx, findElem_gs, findElem_gn, hasOwner_app_or, hasKey_app_or, sumElemSizes_app_add, noDupOwners_ap_id, findElem_pk]; done) | grind [ValidLs, initLs, hasOwner, isAliveOwner, hasKey, findElem, updateInPlace, sumElemSizes, noDupOwners, uniqueOwnerMapKeys, sumElemSizes_append, updateInPlace_len_le, updateInPlace_len_eq, sumElemSizes_updateInPlace_eq, sumElemSizes_updateInPlace_le, hasOwner_ex_ownerId, hasOwner_gx, hasKey_gx, findElem_gs, findElem_gn, hasOwner_app_or, hasKey_app_or, sumElemSizes_app_add, noDupOwners_ap_id, findElem_pk] | (simp [ValidLs, initLs, hasOwner, isAliveOwner, hasKey, findElem, updateInPlace, sumElemSizes, noDupOwners, uniqueOwnerMapKeys, sumElemSizes_append, updateInPlace_len_le, updateInPlace_len_eq, sumElemSizes_updateInPlace_eq, sumElemSizes_updateInPlace_le, hasOwner_ex_ownerId, hasOwner_gx, hasKey_gx, findElem_gs, findElem_gn, hasOwner_app_or, hasKey_app_or, sumElemSizes_app_add, noDupOwners_ap_id, findElem_pk]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidLs, initLs, hasOwner, isAliveOwner, hasKey, findElem, updateInPlace, sumElemSizes, noDupOwners, uniqueOwnerMapKeys, sumElemSizes_append, updateInPlace_len_le, updateInPlace_len_eq, sumElemSizes_updateInPlace_eq, sumElemSizes_updateInPlace_le, hasOwner_ex_ownerId, hasOwner_gx, hasKey_gx, findElem_gs, findElem_gn, hasOwner_app_or, hasKey_app_or, sumElemSizes_app_add, noDupOwners_ap_id, findElem_pk]; done) | grind [ValidLs, initLs, hasOwner, isAliveOwner, hasKey, findElem, updateInPlace, sumElemSizes, noDupOwners, uniqueOwnerMapKeys, sumElemSizes_append, updateInPlace_len_le, updateInPlace_len_eq, sumElemSizes_updateInPlace_eq, sumElemSizes_updateInPlace_le, hasOwner_ex_ownerId, hasOwner_gx, hasKey_gx, findElem_gs, findElem_gn, hasOwner_app_or, hasKey_app_or, sumElemSizes_app_add, noDupOwners_ap_id, findElem_pk] | (simp [ValidLs, initLs, hasOwner, isAliveOwner, hasKey, findElem, updateInPlace, sumElemSizes, noDupOwners, uniqueOwnerMapKeys, sumElemSizes_append, updateInPlace_len_le, updateInPlace_len_eq, sumElemSizes_updateInPlace_eq, sumElemSizes_updateInPlace_le, hasOwner_ex_ownerId, hasOwner_gx, hasKey_gx, findElem_gs, findElem_gn, hasOwner_app_or, hasKey_app_or, sumElemSizes_app_add, noDupOwners_ap_id, findElem_pk]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
