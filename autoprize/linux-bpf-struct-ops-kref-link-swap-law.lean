/-
  AutoPrize (autoprize.org), problem linux-bpf-struct-ops-kref-link-swap-law
  Accepted 2026-12-31, proof id 60078, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findMap_mem (k : Nat) (l : List StructOpsMap) (e : StructOpsMap) (h : findMap k l = some e) : e ∈ l ∧ e.mapId = k := by
  induction l <;> first | grind [findMap] | grind (splits := 20) [findMap, Option.isSome]
theorem findMap_none (k : Nat) (l : List StructOpsMap) (h : findMap k l = none) : ∀ e ∈ l, e.mapId ≠ k := by
  induction l <;> first | grind [findMap] | grind (splits := 20) [findMap, Option.isSome]
theorem findMap_isNone (k : Nat) (l : List StructOpsMap) (h : (findMap k l).isSome = false) : findMap k l = none := by
  induction l <;> first | grind [findMap, Option.isSome] | grind (splits := 20) [findMap, Option.isSome, Option.isSome]
theorem mapUpdate_len_le (mid : Nat) (f : StructOpsMap → StructOpsMap) (l : List StructOpsMap) : (mapUpdate mid f l).length ≤ l.length := by
  induction l <;> first | grind [mapUpdate] | grind (splits := 20) [mapUpdate, Option.isSome]
theorem mapUpdate_len_eq (mid : Nat) (f : StructOpsMap → StructOpsMap) (l : List StructOpsMap) : (mapUpdate mid f l).length = l.length := by
  induction l <;> first | grind [mapUpdate] | grind (splits := 20) [mapUpdate, Option.isSome]
theorem findMap_gs (mid : Nat) (l : List StructOpsMap) (x : StructOpsMap) (h : findMap mid l = some x) : x ∈ l ∧ (x.mapId == mid) := by
  induction l <;> first | grind [findMap] | grind (splits := 20) [findMap, Option.isSome]
theorem findMap_gn (mid : Nat) (l : List StructOpsMap) (h : findMap mid l = none) : ∀ x ∈ l, ¬(x.mapId == mid) := by
  induction l <;> first | grind [findMap] | grind (splits := 20) [findMap, Option.isSome]
theorem findMap_m_hh (k : Nat) (l : List StructOpsMap) : findMap k l = none ↔ ∀ e ∈ l, e.mapId ≠ k := by
  induction l with
  | nil => simp [findMap]
  | cons a0 t ih => simp only [findMap]; first | grind | (split <;> grind)
theorem noDupMapIds_n_hh (l : List StructOpsMap) : (noDupMapIds l) ↔ (l.map (·.mapId)).Nodup := by
  induction l with
  | nil => simp [noDupMapIds]
  | cons a0 t ih => simp only [noDupMapIds, List.map_cons, List.nodup_cons, List.mem_map, ih, findMap_m_hh]; first | done | grind
theorem noDupMapIds_ap_id (a : StructOpsMap) (l : List StructOpsMap) (h : noDupMapIds l) (h2 : ∀ x ∈ l, x.mapId ≠ a.mapId) : noDupMapIds (l ++ [a]) := by
  rw [noDupMapIds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem mapUpdate_mapId_s_hh (mid : Nat) (f : StructOpsMap → StructOpsMap) (l : List StructOpsMap) (hf_f : ∀ x, (f x).mapId = x.mapId) : ((mapUpdate mid f l).map (·.mapId)).Sublist (l.map (·.mapId)) := by
  induction l with
  | nil => simp [mapUpdate]
  | cons a0 t ih =>
    simp only [mapUpdate, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupMapIds_mapUpdate_id (mid : Nat) (f : StructOpsMap → StructOpsMap) (l : List StructOpsMap) (hf_f : ∀ x, (f x).mapId = x.mapId) (h : noDupMapIds l) : noDupMapIds (mapUpdate mid f l) := by
  rw [noDupMapIds_n_hh] at h ⊢; exact h.sublist (mapUpdate_mapId_s_hh mid f l hf_f)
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
theorem noDupMapIds_StructOpsMap_mapId_uq_hh (l : List StructOpsMap) (hn : noDupMapIds l) (x y : StructOpsMap) (hx : x ∈ l) (hy : y ∈ l) (e : x.mapId = y.mapId) : x = y := by
  rw [noDupMapIds_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem mapUpdate_yw (mid0 : Nat) (f0 : StructOpsMap → StructOpsMap) (l : List StructOpsMap) (x : StructOpsMap) (h : x ∈ mapUpdate mid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.mapId = mid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [mapUpdate] at h
  | cons a0 t ih => simp only [mapUpdate] at h; grind
theorem mapUpdate_yz_hh (mid0 : Nat) (f0 : StructOpsMap → StructOpsMap) (l : List StructOpsMap) (h : ∀ y ∈ l, y.mapId ≠ mid0) : mapUpdate mid0 f0 l = l := by
  induction l with
  | nil => simp [mapUpdate]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [mapUpdate, *]
theorem mapUpdate_mapId_yk_hh (mid0 : Nat) (f0 : StructOpsMap → StructOpsMap) (l : List StructOpsMap) (hf : ∀ y, (f0 y).mapId = y.mapId) (hn : (l.map (·.mapId)).Nodup) (x : StructOpsMap) (h : x ∈ mapUpdate mid0 f0 l) : (x ∈ l ∧ x.mapId ≠ mid0) ∨ ∃ y ∈ l, y.mapId = mid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [mapUpdate] at h
  | cons a0 t ih => have hz := mapUpdate_yz_hh mid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [mapUpdate] at h; grind
theorem mapUpdate_findMap_fs (mid0 : Nat) (f0 : StructOpsMap → StructOpsMap) (l : List StructOpsMap) (hf : ∀ y, (f0 y).mapId = y.mapId) : findMap mid0 (mapUpdate mid0 f0 l) = (findMap mid0 l).map f0 := by
  induction l with
  | nil => simp [mapUpdate, findMap]
  | cons a0 t ih => by_cases c : a0.mapId = mid0 <;> simp [mapUpdate, findMap, c, hf, ih]
theorem mapUpdate_findMap_fo (mid0 : Nat) (f0 : StructOpsMap → StructOpsMap) (l : List StructOpsMap) (j : Nat) (hf : ∀ y, (f0 y).mapId = y.mapId) (hj : j ≠ mid0) : findMap j (mapUpdate mid0 f0 l) = findMap j l := by
  induction l with
  | nil => simp [mapUpdate, findMap]
  | cons a0 t ih => by_cases c : a0.mapId = mid0 <;> by_cases c2 : a0.mapId = j <;> first | (simp [mapUpdate, findMap, c, c2, hf, ih]; done) | (simp [mapUpdate, findMap, c, c2, hf, ih] <;> simp_all; done) | grind [mapUpdate, findMap]
theorem mapUpdate_noDupMapIds_yi_hh (mid0 : Nat) (f0 : StructOpsMap → StructOpsMap) (l : List StructOpsMap) (y : StructOpsMap) (hn : noDupMapIds l) (h : y ∈ l) : (y ∈ mapUpdate mid0 f0 l ∧ y.mapId ≠ mid0) ∨ (f0 y ∈ mapUpdate mid0 f0 l ∧ y.mapId = mid0) := by
  rw [noDupMapIds_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := mapUpdate_yz_hh mid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.mapId = mid0
      · exact Or.inr ⟨by simp [mapUpdate, c], c⟩
      · exact Or.inl ⟨by simp [mapUpdate, c], c⟩
    · by_cases c : a0.mapId = mid0
      · have e : y.mapId ≠ mid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [mapUpdate, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [mapUpdate, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [mapUpdate, c, q.1], q.2⟩
grind_pattern mapUpdate_noDupMapIds_yi_hh => mapUpdate mid0 f0 l, y ∈ l
theorem mapUpdate_noDupMapIds_ye_hh (mid0 : Nat) (f0 : StructOpsMap → StructOpsMap) (l : List StructOpsMap) (e x : StructOpsMap) (hf : ∀ y, (f0 y).mapId = y.mapId) (hn : noDupMapIds l) (hm : e ∈ l) (hk : e.mapId = mid0) (h : x ∈ mapUpdate mid0 f0 l) : (x ∈ l ∧ x.mapId ≠ mid0) ∨ x = f0 e := by
  have q := hn; rw [noDupMapIds_n_hh] at q
  rcases mapUpdate_mapId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, noDupMapIds_StructOpsMap_mapId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern mapUpdate_noDupMapIds_ye_hh => x ∈ mapUpdate mid0 f0 l, e ∈ l
theorem mapUpdate_noDupMapIds_yk (mid0 : Nat) (f0 : StructOpsMap → StructOpsMap) (l : List StructOpsMap) (hf : ∀ y, (f0 y).mapId = y.mapId) (hn : noDupMapIds l) (x : StructOpsMap) (h : x ∈ mapUpdate mid0 f0 l) : (x ∈ l ∧ x.mapId ≠ mid0) ∨ ∃ y ∈ l, y.mapId = mid0 ∧ x = f0 y := by
  rw [noDupMapIds_n_hh] at hn; exact mapUpdate_mapId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findMap_pk_hh (mid0 : Nat) (l : List StructOpsMap) (e : StructOpsMap) (h : findMap mid0 l = some e) : e ∈ l ∧ (e.mapId == mid0) := by
  induction l generalizing e with
  | nil => simp [findMap] at h
  | cons a0 t ih => first | grind [findMap] | (simp only [findMap] at h; (repeat' split at h) <;> grind)
grind_pattern findMap_pk_hh => findMap mid0 l, some e
theorem findMap_pk (mid0 : Nat) (l : List StructOpsMap) (e : StructOpsMap) (h : findMap mid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findMap] at h
  | cons a0 t ih => first | grind [findMap] | (simp only [findMap] at h; (repeat' split at h) <;> grind)
theorem mapUpdate_mp_hh (mid0 : Nat) (f0 : StructOpsMap → StructOpsMap) (l : List StructOpsMap) : mapUpdate mid0 f0 l = l.map (fun y => (if y.mapId == mid0 then f0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [mapUpdate, List.map_cons, ih]
theorem mapUpdate_mp_e_hh (mid0 : Nat) (f0 : StructOpsMap → StructOpsMap) (l : List StructOpsMap) (x : StructOpsMap) (h : x ∈ mapUpdate mid0 f0 l) : ∃ y ∈ l, x = (if y.mapId == mid0 then f0 y else y) := by
  rw [mapUpdate_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern mapUpdate_mp_e_hh => x ∈ mapUpdate mid0 f0 l
--auto
--inv V2
def V2 (s : StructOpsSys) : Prop :=
  noDupMapIds s.maps ∧
  (∀ m, m ∈ s.maps →
    m.kref = (if m.hasUserRef then 1 else 0) + (if m.state == .inuse then 1 else 0) + m.activeCalls ∧
    (m.state = .init → m.activeCalls = 0) ∧
    (m.state = .inuse ↔ s.linkedMap = some m.mapId)) ∧
  (s.moduleLoaded = false → s.linkedMap = none ∧ ∀ m, m ∈ s.maps → m.state = .tobefree ∧ m.kref = 0) ∧
  (∀ k, s.linkedMap = some k → findMap k s.maps ≠ none)
theorem v2 (s : StructOpsSys) (h : V2 s) : ValidSys s := ⟨h.1, h.2.1, h.2.2.1⟩
theorem fi (k j : Nat) (f : StructOpsMap → StructOpsMap) (hf : ∀ m, (f m).mapId = m.mapId) (l : List StructOpsMap) : findMap k (mapUpdate j f l) = (findMap k l).map (fun m => if m.mapId == j then f m else m) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [mapUpdate, findMap, ih]; have := hf a; (repeat' split) <;> simp_all
theorem um (j : Nat) (f : StructOpsMap → StructOpsMap) (l : List StructOpsMap) (x : StructOpsMap) (h : x ∈ mapUpdate j f l) : ∃ y ∈ l, (y.mapId = j ∧ x = f y) ∨ (y.mapId ≠ j ∧ x = y) := by
  induction l with
  | nil => simp [mapUpdate] at h
  | cons a t ih =>
    simp only [mapUpdate, List.mem_cons] at h; rcases h with g | g
    · refine ⟨a, by simp, ?_⟩; split at g <;> simp_all
    · obtain ⟨y, h1, h2⟩ := ih g; exact ⟨y, by simp [h1], h2⟩
theorem fk (k : Nat) (l : List StructOpsMap) (m : StructOpsMap) (h : findMap k l = some m) : m.mapId = k ∧ m ∈ l := by
  induction l with
  | nil => simp [findMap] at h
  | cons a t ih => simp only [findMap] at h; grind
theorem fq (l : List StructOpsMap) (hn : noDupMapIds l) (y m : StructOpsMap) (h : y ∈ l) (e : findMap y.mapId l = some m) : y = m := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [noDupMapIds] at hn; simp only [findMap] at e
    rcases List.mem_cons.1 h with g | g
    · subst g; simp at e; exact e
    · split at e
      · rename_i c; exfalso; have : ∀ u : List StructOpsMap, y ∈ u → findMap y.mapId u ≠ none := by
          intro u hu; induction u with
          | nil => simp at hu
          | cons b v iv => simp only [findMap]; grind
        apply this t g; rw [← (by simpa using c : a.mapId = y.mapId)]; exact hn.1
      · exact ih hn.2 g e
theorem sr (s : StructOpsSys) (op : StructOpsOp) (k : Nat) (m m' : StructOpsMap) (h : findMap k s.maps = some m) (h' : findMap k (stepSys s op).maps = some m') : stateRank m.state ≤ stateRank m'.state := by
  have i := (fk _ _ _ h).1; subst i
  have r2 : ∀ x : StructOpsState, stateRank x ≤ 2 := by intro x; cases x <;> simp [stateRank]
  have r0 : stateRank StructOpsState.init = 0 := rfl
  have rt : stateRank StructOpsState.tobefree = 2 := rfl
  cases op with
  | createMap a => simp only [stepSys] at h'; split at h'
                   · rename_i c; simp only [findMap] at h'; split at h'
                     · rename_i d; simp at c d; rw [d, h] at c; simp at c
                     · rw [h] at h'; cases h'; exact Nat.le_refl _
                   · rw [h] at h'; cases h'; exact Nat.le_refl _
  | linkSwap a =>
    simp only [stepSys] at h'; split at h'
    · rename_i o n e1 e2; split at h'
      · rename_i c; simp at c
        simp only [fi, h, implies_true, Option.map_some, Option.some.injEq] at h'; subst h'
        by_cases p : m.mapId = o
        · have p2 : ¬ m.mapId = a := fun e => c.1 (by rw [← p, e]); simp [p, c.1]; have := r2 m.state; omega
        · by_cases q : m.mapId = a
          · rw [q] at h; rw [e2] at h; cases h; rw [c.2]; omega
          · simp [p, q]
      · rw [h] at h'; cases h'; exact Nat.le_refl _
    · rw [h] at h'; cases h'; exact Nat.le_refl _
  | detachLink =>
    simp only [stepSys] at h'; split at h'
    · simp only [fi, h, implies_true, Option.map_some, Option.some.injEq] at h'; subst h'; split
      · exact r2 _
      · exact Nat.le_refl _
    · rw [h] at h'; cases h'; exact Nat.le_refl _
  | attachLink a =>
    simp only [stepSys] at h'; split at h'
    · rename_i n e1 e2; split at h'
      · rename_i c; simp at c; simp only [fi, h, implies_true, Option.map_some, Option.some.injEq] at h'; subst h'
        by_cases q : m.mapId = a
        · rw [q] at h; rw [e2] at h; cases h; rw [c]; omega
        · simp [q]
      · rw [h] at h'; cases h'; exact Nat.le_refl _
    · rw [h] at h'; cases h'; exact Nat.le_refl _
  | unloadModule => simp only [stepSys] at h'; split at h' <;> (simp only [h, Option.some.injEq] at h'; subst h'; exact Nat.le_refl _)
  | _ a =>
    simp only [stepSys] at h'; (repeat' split at h') <;> first
    | (rw [h] at h'; cases h'; exact Nat.le_refl _)
    | (simp only [fi, h, implies_true, Option.map_some, Option.some.injEq] at h'; subst h'; split <;> exact Nat.le_refl _)
--nohint v2
--nohint fi
--nohint um
--nohint fk
--nohint fq
--nohint sr
--stepalt (intro k; have q := h.2.2.2 k; simp only [fi, implies_true]; grind)

set_option maxHeartbeats 0 in
theorem step_ok (s : StructOpsSys) (op : StructOpsOp) (h : V2 s) : V2 (stepSys s op) := by
  have hv0 := h
  simp only [V2] at h
  cases op <;> (try simp only [stepSys]) <;> (repeat' split) <;> (first | exact h | ((try simp only [V2]); (repeat' apply And.intro)))
  · (simp only [List.append_nil, List.nil_append]; first | assumption | (simp_all; done) | grind [findMap, findMap_mem, findMap_none, findMap_isNone, findMap_gs, findMap_gn, findMap_pk])
  · grind [findMap, noDupMapIds, findMap_mem, findMap_none, findMap_isNone, findMap_gs, findMap_gn, noDupMapIds_ap_id, findMap_pk]
  · intro m hm; rcases List.mem_cons.1 hm with g | g
    · subst g; have q := h.2.2.2; simp; intro c; have r := q _ c; simp_all
    · exact h.2.1 m g
  · grind [findMap, findMap_mem, findMap_none, findMap_isNone, findMap_gs, findMap_gn, findMap_pk]
  · grind [findMap, findMap_mem, findMap_none, findMap_isNone, findMap_gs, findMap_gn, findMap_pk]
  · grind [findMap, mapUpdate, noDupMapIds, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, noDupMapIds_ap_id, noDupMapIds_mapUpdate_id, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, mapUpdate_noDupMapIds_yk, findMap_pk]
  · grind [findMap, mapUpdate, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, findMap_pk]
  · grind [findMap, mapUpdate, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, findMap_pk]
  · ((intro k; have q := h.2.2.2 k; simp only [fi, implies_true]; grind))
  · grind [findMap, mapUpdate, noDupMapIds, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, noDupMapIds_ap_id, noDupMapIds_mapUpdate_id, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, mapUpdate_noDupMapIds_yk, findMap_pk]
  · intro m hm; obtain ⟨y, hy, q⟩ := um _ _ _ _ hm; obtain ⟨z, hz, r⟩ := um _ _ _ _ hy
    have a := h.2.1 z hz; have b := fq _ h.1 z; have c := ‹s.linkedMap = some _›; have d := ‹(_ != _ && _) = true›; simp at d
    rcases r with ⟨r1, r⟩ | ⟨r1, r⟩ <;> subst r <;> rcases q with ⟨q1, q⟩ | ⟨q1, q⟩ <;> subst q <;> (try simp only at *) <;> grind
  · grind [findMap, mapUpdate, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, findMap_pk]
  · ((intro k; have q := h.2.2.2 k; simp only [fi, implies_true]; grind))
  · grind [mapUpdate, noDupMapIds, mapUpdate_len_le, mapUpdate_len_eq, noDupMapIds_ap_id, noDupMapIds_mapUpdate_id, mapUpdate_yw, mapUpdate_noDupMapIds_yk]
  · grind [mapUpdate, mapUpdate_len_le, mapUpdate_len_eq, mapUpdate_yw]
  · grind [mapUpdate, mapUpdate_len_le, mapUpdate_len_eq, mapUpdate_yw]
  · ((intro k; have q := h.2.2.2 k; simp only [fi, implies_true]; grind))
  · grind [findMap, mapUpdate, noDupMapIds, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, noDupMapIds_ap_id, noDupMapIds_mapUpdate_id, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, mapUpdate_noDupMapIds_yk, findMap_pk]
  · grind [findMap, mapUpdate, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, findMap_pk]
  · grind [findMap, mapUpdate, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, findMap_pk]
  · ((intro k; have q := h.2.2.2 k; simp only [fi, implies_true]; grind))
  · grind [findMap, mapUpdate, noDupMapIds, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, noDupMapIds_ap_id, noDupMapIds_mapUpdate_id, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, mapUpdate_noDupMapIds_yk, findMap_pk]
  · grind [findMap, mapUpdate, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, findMap_pk]
  · grind [findMap, mapUpdate, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, findMap_pk]
  · grind [findMap, mapUpdate, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, findMap_pk]
  · grind [findMap, mapUpdate, noDupMapIds, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, noDupMapIds_ap_id, noDupMapIds_mapUpdate_id, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, mapUpdate_noDupMapIds_yk, findMap_pk]
  · grind [findMap, mapUpdate, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, findMap_pk]
  · grind [findMap, mapUpdate, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, findMap_pk]
  · grind [findMap, mapUpdate, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, findMap_pk]
  · grind [noDupMapIds, noDupMapIds_ap_id]
  · grind []
  · (simp_all [Option.isSome]; done)
  · grind [findMap, findMap_mem, findMap_none, findMap_isNone, findMap_gs, findMap_gn, findMap_pk]
theorem run_ok (ops : List StructOpsOp) : ∀ s, V2 s → V2 (runSys s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : V2 (initSys ) := by
  first | (simp [V2, initSys, stateRank, findMap, mapUpdate, noDupMapIds, ValidSys, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, noDupMapIds_ap_id, noDupMapIds_mapUpdate_id, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, mapUpdate_noDupMapIds_yk, findMap_pk]; done) | grind [V2, initSys, stateRank, findMap, mapUpdate, noDupMapIds, ValidSys, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, noDupMapIds_ap_id, noDupMapIds_mapUpdate_id, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, mapUpdate_noDupMapIds_yk, findMap_pk] | (simp [V2, initSys, stateRank, findMap, mapUpdate, noDupMapIds, ValidSys, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, noDupMapIds_ap_id, noDupMapIds_mapUpdate_id, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, mapUpdate_noDupMapIds_yk, findMap_pk]; omega)
theorem reach_ok  (ops : List StructOpsOp) : V2 (runSys (initSys ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runSys (initSys ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · grind [V2, stepSys, stateRank, findMap, mapUpdate, noDupMapIds, ValidSys, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, noDupMapIds_ap_id, noDupMapIds_mapUpdate_id, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, mapUpdate_noDupMapIds_yk, findMap_pk]
  · grind [V2, stepSys, stateRank, findMap, mapUpdate, noDupMapIds, ValidSys, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, noDupMapIds_ap_id, noDupMapIds_mapUpdate_id, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, mapUpdate_noDupMapIds_yk, findMap_pk]
  · grind [V2, stepSys, stateRank, findMap, mapUpdate, noDupMapIds, ValidSys, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, noDupMapIds_ap_id, noDupMapIds_mapUpdate_id, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, mapUpdate_noDupMapIds_yk, findMap_pk]
  · grind [V2, stepSys, stateRank, findMap, mapUpdate, noDupMapIds, ValidSys, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, noDupMapIds_ap_id, noDupMapIds_mapUpdate_id, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, mapUpdate_noDupMapIds_yk, findMap_pk]
  · grind [V2, stepSys, stateRank, findMap, mapUpdate, noDupMapIds, ValidSys, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, noDupMapIds_ap_id, noDupMapIds_mapUpdate_id, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, mapUpdate_noDupMapIds_yk, findMap_pk]
  · grind [V2, stepSys, stateRank, findMap, mapUpdate, noDupMapIds, ValidSys, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, noDupMapIds_ap_id, noDupMapIds_mapUpdate_id, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, mapUpdate_noDupMapIds_yk, findMap_pk]
  · grind [V2, stepSys, stateRank, findMap, mapUpdate, noDupMapIds, ValidSys, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, noDupMapIds_ap_id, noDupMapIds_mapUpdate_id, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, mapUpdate_noDupMapIds_yk, findMap_pk]
  · exact sr _ _ _ _ _ (by assumption) (by assumption)
  · (simp_all [stateRank, findMap, mapUpdate, initSys, stepSys, runSys, noDupMapIds, ValidSys, wOps, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, noDupMapIds_ap_id, noDupMapIds_mapUpdate_id, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, mapUpdate_noDupMapIds_yk, findMap_pk]; done)
  · grind [V2, stepSys, stateRank, findMap, mapUpdate, noDupMapIds, ValidSys, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, noDupMapIds_ap_id, noDupMapIds_mapUpdate_id, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, mapUpdate_noDupMapIds_yk, findMap_pk]
  · decide +kernel
  · decide +kernel
  · (simp_all [stateRank, findMap, mapUpdate, initSys, stepSys, runSys, noDupMapIds, ValidSys, wOps, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, noDupMapIds_ap_id, noDupMapIds_mapUpdate_id, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, mapUpdate_noDupMapIds_yk, findMap_pk]; done)
  · grind [V2, stepSys, stateRank, findMap, mapUpdate, noDupMapIds, ValidSys, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, noDupMapIds_ap_id, noDupMapIds_mapUpdate_id, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, mapUpdate_noDupMapIds_yk, findMap_pk]
  · grind [V2, stepSys, stateRank, findMap, mapUpdate, noDupMapIds, ValidSys, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, noDupMapIds_ap_id, noDupMapIds_mapUpdate_id, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, mapUpdate_noDupMapIds_yk, findMap_pk]
  · grind [V2, stepSys, stateRank, findMap, mapUpdate, noDupMapIds, ValidSys, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, noDupMapIds_ap_id, noDupMapIds_mapUpdate_id, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, mapUpdate_noDupMapIds_yk, findMap_pk]
  · (simp_all [stateRank, findMap, mapUpdate, initSys, stepSys, runSys, noDupMapIds, ValidSys, wOps, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, noDupMapIds_ap_id, noDupMapIds_mapUpdate_id, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, mapUpdate_noDupMapIds_yk, findMap_pk]; done)
  · (simp_all [stateRank, findMap, mapUpdate, initSys, stepSys, runSys, noDupMapIds, ValidSys, wOps, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, noDupMapIds_ap_id, noDupMapIds_mapUpdate_id, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, mapUpdate_noDupMapIds_yk, findMap_pk]; done)
  · (simp_all [stateRank, findMap, mapUpdate, initSys, stepSys, runSys, noDupMapIds, ValidSys, wOps, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, noDupMapIds_ap_id, noDupMapIds_mapUpdate_id, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, mapUpdate_noDupMapIds_yk, findMap_pk]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (simp_all [stateRank, findMap, mapUpdate, initSys, stepSys, runSys, noDupMapIds, ValidSys, wOps, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, noDupMapIds_ap_id, noDupMapIds_mapUpdate_id, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, mapUpdate_noDupMapIds_yk, findMap_pk]; done)
  · grind [V2, stepSys, stateRank, findMap, mapUpdate, noDupMapIds, ValidSys, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, noDupMapIds_ap_id, noDupMapIds_mapUpdate_id, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, mapUpdate_noDupMapIds_yk, findMap_pk]
  · grind [V2, stepSys, stateRank, findMap, mapUpdate, noDupMapIds, ValidSys, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, noDupMapIds_ap_id, noDupMapIds_mapUpdate_id, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, mapUpdate_noDupMapIds_yk, findMap_pk]
  · grind [V2, stepSys, stateRank, findMap, mapUpdate, noDupMapIds, ValidSys, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, noDupMapIds_ap_id, noDupMapIds_mapUpdate_id, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, mapUpdate_noDupMapIds_yk, findMap_pk]
  · decide +kernel
  · grind [V2, stepSys, stateRank, findMap, mapUpdate, noDupMapIds, ValidSys, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, noDupMapIds_ap_id, noDupMapIds_mapUpdate_id, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, mapUpdate_noDupMapIds_yk, findMap_pk]
  · grind [V2, stepSys, stateRank, findMap, mapUpdate, noDupMapIds, ValidSys, findMap_mem, findMap_none, findMap_isNone, mapUpdate_len_le, mapUpdate_len_eq, findMap_gs, findMap_gn, noDupMapIds_ap_id, noDupMapIds_mapUpdate_id, mapUpdate_yw, mapUpdate_findMap_fs, mapUpdate_findMap_fo, mapUpdate_noDupMapIds_yk, findMap_pk]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
