/-
  AutoPrize (autoprize.org), problem linux-bpf-map-in-map-nest-rcu-swap-law
  Accepted 2026-12-31, proof id 60110, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findObj_mem (k : Nat) (l : List BpfMapObj) (e : BpfMapObj) (h : findObj k l = some e) : e ∈ l ∧ e.mapId = k := by
  induction l <;> first | grind [findObj] | grind (splits := 20) [findObj, Option.isSome]
theorem findObj_none (k : Nat) (l : List BpfMapObj) (h : findObj k l = none) : ∀ e ∈ l, e.mapId ≠ k := by
  induction l <;> first | grind [findObj] | grind (splits := 20) [findObj, Option.isSome]
theorem findObj_isNone (k : Nat) (l : List BpfMapObj) (h : (findObj k l).isSome = false) : findObj k l = none := by
  induction l <;> first | grind [findObj, Option.isSome] | grind (splits := 20) [findObj, Option.isSome, Option.isSome]
theorem updateObj_len_le (mid : Nat) (f : BpfMapObj → BpfMapObj) (l : List BpfMapObj) : (updateObj mid f l).length ≤ l.length := by
  induction l <;> first | grind [updateObj] | grind (splits := 20) [updateObj, Option.isSome]
theorem updateObj_len_eq (mid : Nat) (f : BpfMapObj → BpfMapObj) (l : List BpfMapObj) : (updateObj mid f l).length = l.length := by
  induction l <;> first | grind [updateObj] | grind (splits := 20) [updateObj, Option.isSome]
theorem findObj_gs (mid : Nat) (l : List BpfMapObj) (x : BpfMapObj) (h : findObj mid l = some x) : x ∈ l ∧ (x.mapId == mid) := by
  induction l <;> first | grind [findObj] | grind (splits := 20) [findObj, Option.isSome]
theorem findObj_gn (mid : Nat) (l : List BpfMapObj) (h : findObj mid l = none) : ∀ x ∈ l, ¬(x.mapId == mid) := by
  induction l <;> first | grind [findObj] | grind (splits := 20) [findObj, Option.isSome]
theorem countInList_app_add (mid : Nat) (l m : List Nat) : countInList mid (l ++ m) = countInList mid l + countInList mid m := by
  induction l <;> first | grind [countInList] | grind (splits := 20) [countInList, Option.isSome]
theorem findObj_m_hh (k : Nat) (l : List BpfMapObj) : findObj k l = none ↔ ∀ e ∈ l, e.mapId ≠ k := by
  induction l with
  | nil => simp [findObj]
  | cons a0 t ih => simp only [findObj]; first | grind | (split <;> grind)
theorem noDupObjs_n_hh (l : List BpfMapObj) : (noDupObjs l) ↔ (l.map (·.mapId)).Nodup := by
  induction l with
  | nil => simp [noDupObjs]
  | cons a0 t ih => simp only [noDupObjs, List.map_cons, List.nodup_cons, List.mem_map, ih, findObj_m_hh]; first | done | grind
theorem noDupObjs_ap_id (a : BpfMapObj) (l : List BpfMapObj) (h : noDupObjs l) (h2 : ∀ x ∈ l, x.mapId ≠ a.mapId) : noDupObjs (l ++ [a]) := by
  rw [noDupObjs_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateObj_mapId_s_hh (mid : Nat) (f : BpfMapObj → BpfMapObj) (l : List BpfMapObj) (hf_f : ∀ x, (f x).mapId = x.mapId) : ((updateObj mid f l).map (·.mapId)).Sublist (l.map (·.mapId)) := by
  induction l with
  | nil => simp [updateObj]
  | cons a0 t ih =>
    simp only [updateObj, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupObjs_updateObj_id (mid : Nat) (f : BpfMapObj → BpfMapObj) (l : List BpfMapObj) (hf_f : ∀ x, (f x).mapId = x.mapId) (h : noDupObjs l) : noDupObjs (updateObj mid f l) := by
  rw [noDupObjs_n_hh] at h ⊢; exact h.sublist (updateObj_mapId_s_hh mid f l hf_f)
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
theorem noDupObjs_BpfMapObj_mapId_uq_hh (l : List BpfMapObj) (hn : noDupObjs l) (x y : BpfMapObj) (hx : x ∈ l) (hy : y ∈ l) (e : x.mapId = y.mapId) : x = y := by
  rw [noDupObjs_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updateObj_yw (mid0 : Nat) (f0 : BpfMapObj → BpfMapObj) (l : List BpfMapObj) (x : BpfMapObj) (h : x ∈ updateObj mid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.mapId = mid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateObj] at h
  | cons a0 t ih => simp only [updateObj] at h; grind
theorem updateObj_yz_hh (mid0 : Nat) (f0 : BpfMapObj → BpfMapObj) (l : List BpfMapObj) (h : ∀ y ∈ l, y.mapId ≠ mid0) : updateObj mid0 f0 l = l := by
  induction l with
  | nil => simp [updateObj]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateObj, *]
theorem updateObj_mapId_yk_hh (mid0 : Nat) (f0 : BpfMapObj → BpfMapObj) (l : List BpfMapObj) (hf : ∀ y, (f0 y).mapId = y.mapId) (hn : (l.map (·.mapId)).Nodup) (x : BpfMapObj) (h : x ∈ updateObj mid0 f0 l) : (x ∈ l ∧ x.mapId ≠ mid0) ∨ ∃ y ∈ l, y.mapId = mid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateObj] at h
  | cons a0 t ih => have hz := updateObj_yz_hh mid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateObj] at h; grind
theorem updateObj_findObj_fs (mid0 : Nat) (f0 : BpfMapObj → BpfMapObj) (l : List BpfMapObj) (hf : ∀ y, (f0 y).mapId = y.mapId) : findObj mid0 (updateObj mid0 f0 l) = (findObj mid0 l).map f0 := by
  induction l with
  | nil => simp [updateObj, findObj]
  | cons a0 t ih => by_cases c : a0.mapId = mid0 <;> simp [updateObj, findObj, c, hf, ih]
theorem updateObj_findObj_fo (mid0 : Nat) (f0 : BpfMapObj → BpfMapObj) (l : List BpfMapObj) (j : Nat) (hf : ∀ y, (f0 y).mapId = y.mapId) (hj : j ≠ mid0) : findObj j (updateObj mid0 f0 l) = findObj j l := by
  induction l with
  | nil => simp [updateObj, findObj]
  | cons a0 t ih => by_cases c : a0.mapId = mid0 <;> by_cases c2 : a0.mapId = j <;> first | (simp [updateObj, findObj, c, c2, hf, ih]; done) | (simp [updateObj, findObj, c, c2, hf, ih] <;> simp_all; done) | grind [updateObj, findObj]
theorem updateObj_noDupObjs_yi_hh (mid0 : Nat) (f0 : BpfMapObj → BpfMapObj) (l : List BpfMapObj) (y : BpfMapObj) (hn : noDupObjs l) (h : y ∈ l) : (y ∈ updateObj mid0 f0 l ∧ y.mapId ≠ mid0) ∨ (f0 y ∈ updateObj mid0 f0 l ∧ y.mapId = mid0) := by
  rw [noDupObjs_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateObj_yz_hh mid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.mapId = mid0
      · exact Or.inr ⟨by simp [updateObj, c], c⟩
      · exact Or.inl ⟨by simp [updateObj, c], c⟩
    · by_cases c : a0.mapId = mid0
      · have e : y.mapId ≠ mid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateObj, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateObj, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateObj, c, q.1], q.2⟩
grind_pattern updateObj_noDupObjs_yi_hh => updateObj mid0 f0 l, y ∈ l
theorem updateObj_noDupObjs_ye_hh (mid0 : Nat) (f0 : BpfMapObj → BpfMapObj) (l : List BpfMapObj) (e x : BpfMapObj) (hf : ∀ y, (f0 y).mapId = y.mapId) (hn : noDupObjs l) (hm : e ∈ l) (hk : e.mapId = mid0) (h : x ∈ updateObj mid0 f0 l) : (x ∈ l ∧ x.mapId ≠ mid0) ∨ x = f0 e := by
  have q := hn; rw [noDupObjs_n_hh] at q
  rcases updateObj_mapId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, noDupObjs_BpfMapObj_mapId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateObj_noDupObjs_ye_hh => x ∈ updateObj mid0 f0 l, e ∈ l
theorem updateObj_noDupObjs_yk (mid0 : Nat) (f0 : BpfMapObj → BpfMapObj) (l : List BpfMapObj) (hf : ∀ y, (f0 y).mapId = y.mapId) (hn : noDupObjs l) (x : BpfMapObj) (h : x ∈ updateObj mid0 f0 l) : (x ∈ l ∧ x.mapId ≠ mid0) ∨ ∃ y ∈ l, y.mapId = mid0 ∧ x = f0 y := by
  rw [noDupObjs_n_hh] at hn; exact updateObj_mapId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findObj_pk_hh (mid0 : Nat) (l : List BpfMapObj) (e : BpfMapObj) (h : findObj mid0 l = some e) : e ∈ l ∧ (e.mapId == mid0) := by
  induction l generalizing e with
  | nil => simp [findObj] at h
  | cons a0 t ih => first | grind [findObj] | (simp only [findObj] at h; (repeat' split at h) <;> grind)
grind_pattern findObj_pk_hh => findObj mid0 l, some e
theorem findObj_pk (mid0 : Nat) (l : List BpfMapObj) (e : BpfMapObj) (h : findObj mid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findObj] at h
  | cons a0 t ih => first | grind [findObj] | (simp only [findObj] at h; (repeat' split at h) <;> grind)
theorem updateObj_mp_hh (mid0 : Nat) (f0 : BpfMapObj → BpfMapObj) (l : List BpfMapObj) : updateObj mid0 f0 l = l.map (fun y => (if y.mapId == mid0 then f0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updateObj, List.map_cons, ih]
theorem updateObj_mp_e_hh (mid0 : Nat) (f0 : BpfMapObj → BpfMapObj) (l : List BpfMapObj) (x : BpfMapObj) (h : x ∈ updateObj mid0 f0 l) : ∃ y ∈ l, x = (if y.mapId == mid0 then f0 y else y) := by
  rw [updateObj_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern updateObj_mp_e_hh => x ∈ updateObj mid0 f0 l
--auto
def o1 (k : Nat) : Option Nat → Nat | none => 0 | some x => if x == k then 1 else 0
theorem fn (k : Nat) (l : List BpfMapObj) : findObj k l = none ↔ ∀ x ∈ l, x.mapId ≠ k := by
  induction l with
  | nil => simp [findObj]
  | cons a t ih => simp only [findObj]; split
                   · rename_i d; simp at d; simp [d]
                   · rename_i d; simp at d; rw [ih]; simp [d]
theorem fs (k : Nat) (l : List BpfMapObj) (m : BpfMapObj) (h : findObj k l = some m) : m ∈ l ∧ m.mapId = k := by
  induction l with
  | nil => simp [findObj] at h
  | cons a t ih => simp only [findObj] at h; split at h
                   · cases h; rename_i d; simp at d; simp [d]
                   · have := ih h; simp [this]
theorem nm (f : BpfMapObj → BpfMapObj) (hf : ∀ x, (f x).mapId = x.mapId) (l : List BpfMapObj) (h : noDupObjs l) : noDupObjs (l.map f) := by
  induction l with
  | nil => exact h
  | cons a t ih => refine ⟨?_, ih h.2⟩; rw [hf, fn]; intro x hx; obtain ⟨y, h1, h2⟩ := List.mem_map.1 hx; rw [← h2, hf]; exact (fn _ _).1 h.1 y h1
theorem ue (k : Nat) (f : BpfMapObj → BpfMapObj) (l : List BpfMapObj) : updateObj k f l = l.map (fun m => if m.mapId == k then f m else m) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updateObj, List.map_cons, ih]
theorem cs (k : Nat) (l : List (Option Nat)) (i : Nat) (v : Option Nat) (h : i < l.length) : countSlotRefs k (l.set i v) + o1 k l[i] = countSlotRefs k l + o1 k v := by
  have c : ∀ (a : Option Nat) t, countSlotRefs k (a :: t) = o1 k a + countSlotRefs k t := by intro a t; cases a <;> simp [countSlotRefs, o1]
  induction l generalizing i with
  | nil => simp at h
  | cons a t ih => cases i with
    | zero => simp only [List.set_cons_zero, c, List.getElem_cons_zero]; omega
    | succ n => simp only [List.set_cons_succ, c, List.getElem_cons_succ]; have := ih n (by simpa using h); omega
theorem cp (k : Nat) (l : List (Option Nat)) : some k ∈ l ↔ 0 < countSlotRefs k l := by
  induction l with
  | nil => simp [countSlotRefs]
  | cons a t ih => cases a with
    | none => simp [countSlotRefs, ih]
    | some x => simp only [countSlotRefs, List.mem_cons, Option.some.injEq, ih]; by_cases d : x = k
                · simp [d]; omega
                · simp [d, Ne.symm d]
theorem dp (k : Nat) (l : List Nat) : k ∈ l ↔ 0 < countInList k l := by
  induction l with
  | nil => simp [countInList]
  | cons x t ih => simp only [countInList, List.mem_cons, ih]; by_cases d : x = k
                   · simp [d]; omega
                   · simp [d, Ne.symm d]
def V2 (s : OuterMapState) : Prop := ValidMim s ∧ ∀ k ∈ s.rcuDeferred, ∃ m ∈ s.maps, m.mapId = k
theorem us (s : OuterMapState) (h : V2 s) (i k : Nat) (hi : i < s.slots.length) (m : BpfMapObj) (e : findObj k s.maps = some m) (c1 : k ≠ s.outerId) (c2 : metaCompatible s.innerMeta m.mapMeta = true) (d : List Nat) (hd : ∀ j, countInList j d = countInList j s.rcuDeferred + o1 j s.slots[i]) (sw : Nat) :
    V2 { s with slots := s.slots.set i (some k), rcuDeferred := d, maps := updateObj k (fun x => { x with refcnt := x.refcnt + 1 }) s.maps, swapsDone := sw } := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := h; have em := fs _ _ _ e
  have mm : ∀ y ∈ s.maps, ∃ z ∈ updateObj k (fun x => { x with refcnt := x.refcnt + 1 }) s.maps, z.mapId = y.mapId ∧ z.mapMeta = y.mapMeta := by
    intro y hy; rw [ue]; refine ⟨_, List.mem_map_of_mem hy, ?_⟩; split <;> exact ⟨rfl, rfl⟩
  have c3 : isOuterMapType m.mapMeta.mapType = false := by simp only [metaCompatible, Bool.and_eq_true] at c2; simpa using c2.2
  refine ⟨⟨h1, h2, ?_, fun x hx => ?_, fun j hj => ?_⟩, fun j hj => ?_⟩
  · simp only [ue]; exact nm _ (by intro x; split <;> rfl) _ h3
  · simp only [ue] at hx; obtain ⟨y, y1, y2⟩ := List.mem_map.1 hx; have v := h4 y y1; have q := cs y.mapId s.slots i (some k) hi; have r := hd y.mapId
    subst y2; split
    · rename_i g; simp at g; simp only; refine ⟨v.1, ?_⟩; simp only [o1, g, beq_self_eq_true, if_true] at q r v ⊢; omega
    · rename_i g; simp at g; simp only; refine ⟨v.1, ?_⟩; have : (k == y.mapId) = false := by simpa using Ne.symm g
      simp only [o1, this] at q; simp only [Bool.false_eq_true, if_false] at q; unfold o1 at r; omega
  · rcases List.mem_or_eq_of_mem_set hj with g | g
    · obtain ⟨p, y, y1, y2, y3⟩ := h5 j g; obtain ⟨z, z1, z2, z3⟩ := mm y y1; exact ⟨p, z, z1, by rw [z2]; exact y2, by rw [z3]; exact y3⟩
    · cases g; obtain ⟨z, z1, z2, z3⟩ := mm m em.1; exact ⟨c1, z, z1, by rw [z2]; exact em.2, by rw [z3]; exact ⟨c2, c3⟩⟩
  · have r := (dp _ _).1 hj; have r2 := hd j; simp only at r; rw [r2] at r
    have : ∃ y ∈ s.maps, y.mapId = j := by
      by_cases g : 0 < countInList j s.rcuDeferred
      · exact h6 j ((dp _ _).2 g)
      · cases u : s.slots[i] with
        | none => rw [u] at r; simp only [o1] at r; omega
        | some x => rw [u] at r; by_cases w : x = j
                    · subst w; obtain ⟨_, y, y1, y2, _⟩ := h5 x (by rw [← u]; exact List.getElem_mem hi); exact ⟨y, y1, y2⟩
                    · simp only [o1] at r; rw [if_neg (by simpa using w)] at r; omega
    obtain ⟨y, y1, y2⟩ := this; obtain ⟨z, z1, z2, _⟩ := mm y y1; exact ⟨z, z1, by rw [z2]; exact y2⟩
theorem ds (s : OuterMapState) (h : V2 s) (i k : Nat) (hi : i < s.slots.length) (e : s.slots[i] = some k) :
    V2 { s with slots := s.slots.set i none, rcuDeferred := k :: s.rcuDeferred } := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := h; have me : some k ∈ s.slots := by rw [← e]; exact List.getElem_mem hi
  refine ⟨⟨h1, h2, h3, fun x hx => ?_, fun j hj => ?_⟩, fun j hj => ?_⟩
  · have v := h4 x hx; have q := cs x.mapId s.slots i none hi; rw [e] at q; refine ⟨v.1, ?_⟩; simp only [o1] at q; simp only [countInList]; omega
  · rcases List.mem_or_eq_of_mem_set hj with g | g
    · exact h5 j g
    · cases g
  · rcases List.mem_cons.1 hj with g | g
    · subst g; obtain ⟨_, y, y1, y2, _⟩ := h5 _ me; exact ⟨y, y1, y2⟩
    · exact h6 j g
theorem cr (s : OuterMapState) (h : V2 s) (k : Nat) (mm : InnerMeta) (c : k ≠ s.outerId) (e : findObj k s.maps = none) : V2 { s with maps := { mapId := k, mapMeta := mm, hasFd := true, refcnt := 1 } :: s.maps } := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := h; have n := (fn _ _).1 e
  refine ⟨⟨h1, h2, ⟨e, h3⟩, fun x hx => ?_, fun j hj => ?_⟩, fun j hj => ?_⟩
  · rcases List.mem_cons.1 hx with g | g
    · subst g; refine ⟨c, ?_⟩
      have a : countSlotRefs k s.slots = 0 := by
        cases z : countSlotRefs k s.slots with
        | zero => rfl
        | succ q => obtain ⟨_, y, y1, y2, _⟩ := h5 k ((cp _ _).2 (by omega)); exact absurd y2 (n y y1)
      have b : countInList k s.rcuDeferred = 0 := by
        cases z : countInList k s.rcuDeferred with
        | zero => rfl
        | succ q => obtain ⟨y, y1, y2⟩ := h6 k ((dp _ _).2 (by omega)); exact absurd y2 (n y y1)
      simp only [a, b]; rfl
    · exact h4 x g
  · obtain ⟨p, y, y1, y2⟩ := h5 j hj; exact ⟨p, y, by simp [y1], y2⟩
  · obtain ⟨y, y1, y2⟩ := h6 j hj; exact ⟨y, by simp [y1], y2⟩
theorem cf (s : OuterMapState) (h : V2 s) (k : Nat) (m : BpfMapObj) (e : findObj k s.maps = some m) (c : m.hasFd = true) : V2 { s with maps := updateObj k (fun x => { x with hasFd := false, refcnt := x.refcnt - 1 }) s.maps } := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := h; have em := fs _ _ _ e
  have un : ∀ l : List BpfMapObj, noDupObjs l → findObj k l = some m → ∀ y ∈ l, y.mapId = k → y = m := by
    intro l; induction l with
    | nil => intro _ _ y hy; simp at hy
    | cons a t ih => intro n f y hy z; simp only [findObj] at f; split at f
                     · cases f; rcases List.mem_cons.1 hy with g | g
                       · exact g
                       · rename_i d; simp at d; exact absurd (by rw [z, d]) ((fn _ _).1 n.1 y g)
                     · rename_i d; simp at d; rcases List.mem_cons.1 hy with g | g
                       · subst g; exact absurd z d
                       · exact ih n.2 f y g z
  have mm : ∀ y ∈ s.maps, ∃ z ∈ updateObj k (fun x => { x with hasFd := false, refcnt := x.refcnt - 1 }) s.maps, z.mapId = y.mapId ∧ z.mapMeta = y.mapMeta := by
    intro y hy; rw [ue]; refine ⟨_, List.mem_map_of_mem hy, ?_⟩; split <;> exact ⟨rfl, rfl⟩
  refine ⟨⟨h1, h2, ?_, fun x hx => ?_, fun j hj => ?_⟩, fun j hj => ?_⟩
  · simp only [ue]; exact nm _ (by intro x; split <;> rfl) _ h3
  · simp only [ue] at hx; obtain ⟨y, y1, y2⟩ := List.mem_map.1 hx; have v := h4 y y1; subst y2; split
    · rename_i g; simp at g; have := un _ h3 e y y1 g; subst this; refine ⟨v.1, ?_⟩; rw [if_pos c] at v; simp only [Bool.false_eq_true, if_false]; omega
    · exact v
  · obtain ⟨p, y, y1, y2, y3⟩ := h5 j hj; obtain ⟨z, z1, z2, z3⟩ := mm y y1; exact ⟨p, z, z1, by rw [z2]; exact y2, by rw [z3]; exact y3⟩
  · obtain ⟨y, y1, y2⟩ := h6 j hj; obtain ⟨z, z1, z2, _⟩ := mm y y1; exact ⟨z, z1, by rw [z2]; exact y2⟩
theorem gp (s : OuterMapState) (h : V2 s) : V2 { s with rcuDeferred := [], maps := s.maps.map (fun m => { m with refcnt := m.refcnt - countInList m.mapId s.rcuDeferred }) } := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := h
  refine ⟨⟨h1, h2, nm (fun m => { m with refcnt := m.refcnt - countInList m.mapId s.rcuDeferred }) (fun _ => rfl) _ h3, fun x hx => ?_, fun j hj => ?_⟩, fun j hj => by simp at hj⟩
  · obtain ⟨y, y1, y2⟩ := List.mem_map.1 hx; have v := h4 y y1; subst y2; refine ⟨v.1, ?_⟩; simp only [countInList]; omega
  · obtain ⟨p, y, y1, y2⟩ := h5 j hj; exact ⟨p, _, List.mem_map_of_mem y1, y2⟩
theorem step_ok (s : OuterMapState) (op : MimOp) (h : V2 s) : V2 (stepMim s op) := by
  cases op with
  | createInner k mm => simp only [stepMim]; split
                        · rename_i c; simp at c; exact cr s h k mm c.1 c.2
                        · exact h
  | updateSlot i k => simp only [stepMim]; split
                      · rename_i hi; split
                        · rename_i m e; split
                          · rename_i c; simp only [Bool.and_eq_true] at c
                            refine us s h i k hi m e (by simpa using c.1.1) c.2 _ (fun j => ?_) _
                            split
                            · rename_i u; rw [u]; simp only [countInList, o1]; omega
                            · rename_i u; rw [u]; rfl
                          · exact h
                        · exact h
                      · exact h
  | deleteSlot i => simp only [stepMim]; split
                    · rename_i hi; split
                      · rename_i u; exact ds s h i _ hi u
                      · exact h
                    · exact h
  | closeFd k => simp only [stepMim]; split
                 · rename_i m e; split
                   · rename_i c; exact cf s h k m e c
                   · exact h
                 · exact h
  | rcuReadLock => exact h
  | rcuReadUnlock => simp only [stepMim]; split <;> exact h
  | rcuGracePeriod => simp only [stepMim]; split
                      · exact gp s h
                      · exact h
theorem iv (ot : BpfMapType) (a b : Nat) (t : InnerMeta) : V2 (initOuter ot a b t) := by
  refine ⟨⟨?_, ?_, trivial, by simp [initOuter], fun j hj => ?_⟩, by simp [initOuter]⟩
  · simp only [initOuter]; split
    · assumption
    · rfl
  · simp only [initOuter]; split
    · rfl
    · rename_i c; simpa using c
  · have := List.eq_of_mem_replicate hj; cases this
--nohint o1
--nohint fn
--nohint fs
--nohint nm
--nohint ue
--nohint cs
--nohint cp
--nohint dp
--nohint V2
--nohint us
--nohint ds
--nohint cr
--nohint cf
--nohint gp
--nohint iv
--inv V2



theorem run_ok (ops : List MimOp) : ∀ s, V2 s → V2 (runMim s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (ot : BpfMapType) (oid numSlots : Nat) (tmpl : InnerMeta) : V2 (initOuter ot oid numSlots tmpl) := by
  first | (simp [V2, initOuter, isOuterMapType, metaCompatible, findObj, updateObj, countSlotRefs, countInList, noDupObjs, wTmpl, wBadMeta, wNestMeta, ValidMim, findObj_mem, findObj_none, findObj_isNone, updateObj_len_le, updateObj_len_eq, findObj_gs, findObj_gn, countInList_app_add, noDupObjs_ap_id, noDupObjs_updateObj_id, updateObj_yw, updateObj_findObj_fs, updateObj_findObj_fo, updateObj_noDupObjs_yk, findObj_pk]; done) | grind [V2, initOuter, isOuterMapType, metaCompatible, findObj, updateObj, countSlotRefs, countInList, noDupObjs, wTmpl, wBadMeta, wNestMeta, ValidMim, findObj_mem, findObj_none, findObj_isNone, updateObj_len_le, updateObj_len_eq, findObj_gs, findObj_gn, countInList_app_add, noDupObjs_ap_id, noDupObjs_updateObj_id, updateObj_yw, updateObj_findObj_fs, updateObj_findObj_fo, updateObj_noDupObjs_yk, findObj_pk] | (simp [V2, initOuter, isOuterMapType, metaCompatible, findObj, updateObj, countSlotRefs, countInList, noDupObjs, wTmpl, wBadMeta, wNestMeta, ValidMim, findObj_mem, findObj_none, findObj_isNone, updateObj_len_le, updateObj_len_eq, findObj_gs, findObj_gn, countInList_app_add, noDupObjs_ap_id, noDupObjs_updateObj_id, updateObj_yw, updateObj_findObj_fs, updateObj_findObj_fo, updateObj_noDupObjs_yk, findObj_pk]; omega)
theorem reach_ok (ot : BpfMapType) (oid numSlots : Nat) (tmpl : InnerMeta) (ops : List MimOp) : V2 (runMim (initOuter ot oid numSlots tmpl) ops) := run_ok ops _ (init_ok ot oid numSlots tmpl)
grind_pattern reach_ok => runMim (initOuter ot oid numSlots tmpl) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · grind [V2, stepMim, isOuterMapType, metaCompatible, findObj, updateObj, countSlotRefs, countInList, noDupObjs, wTmpl, wBadMeta, wNestMeta, ValidMim, findObj_mem, findObj_none, findObj_isNone, updateObj_len_le, updateObj_len_eq, findObj_gs, findObj_gn, countInList_app_add, noDupObjs_ap_id, noDupObjs_updateObj_id, updateObj_yw, updateObj_findObj_fs, updateObj_findObj_fo, updateObj_noDupObjs_yk, findObj_pk]
  · grind [V2, stepMim, isOuterMapType, metaCompatible, findObj, updateObj, countSlotRefs, countInList, noDupObjs, wTmpl, wBadMeta, wNestMeta, ValidMim, findObj_mem, findObj_none, findObj_isNone, updateObj_len_le, updateObj_len_eq, findObj_gs, findObj_gn, countInList_app_add, noDupObjs_ap_id, noDupObjs_updateObj_id, updateObj_yw, updateObj_findObj_fs, updateObj_findObj_fo, updateObj_noDupObjs_yk, findObj_pk]
  · grind [V2, stepMim, isOuterMapType, metaCompatible, findObj, updateObj, countSlotRefs, countInList, noDupObjs, wTmpl, wBadMeta, wNestMeta, ValidMim, findObj_mem, findObj_none, findObj_isNone, updateObj_len_le, updateObj_len_eq, findObj_gs, findObj_gn, countInList_app_add, noDupObjs_ap_id, noDupObjs_updateObj_id, updateObj_yw, updateObj_findObj_fs, updateObj_findObj_fo, updateObj_noDupObjs_yk, findObj_pk]
  · grind [V2, stepMim, isOuterMapType, metaCompatible, findObj, updateObj, countSlotRefs, countInList, noDupObjs, wTmpl, wBadMeta, wNestMeta, ValidMim, findObj_mem, findObj_none, findObj_isNone, updateObj_len_le, updateObj_len_eq, findObj_gs, findObj_gn, countInList_app_add, noDupObjs_ap_id, noDupObjs_updateObj_id, updateObj_yw, updateObj_findObj_fs, updateObj_findObj_fo, updateObj_noDupObjs_yk, findObj_pk]
  · grind [V2, stepMim, isOuterMapType, metaCompatible, findObj, updateObj, countSlotRefs, countInList, noDupObjs, wTmpl, wBadMeta, wNestMeta, ValidMim, findObj_mem, findObj_none, findObj_isNone, updateObj_len_le, updateObj_len_eq, findObj_gs, findObj_gn, countInList_app_add, noDupObjs_ap_id, noDupObjs_updateObj_id, updateObj_yw, updateObj_findObj_fs, updateObj_findObj_fo, updateObj_noDupObjs_yk, findObj_pk]
  · grind [V2, stepMim, isOuterMapType, metaCompatible, findObj, updateObj, countSlotRefs, countInList, noDupObjs, wTmpl, wBadMeta, wNestMeta, ValidMim, findObj_mem, findObj_none, findObj_isNone, updateObj_len_le, updateObj_len_eq, findObj_gs, findObj_gn, countInList_app_add, noDupObjs_ap_id, noDupObjs_updateObj_id, updateObj_yw, updateObj_findObj_fs, updateObj_findObj_fo, updateObj_noDupObjs_yk, findObj_pk]
  · grind [V2, stepMim, isOuterMapType, metaCompatible, findObj, updateObj, countSlotRefs, countInList, noDupObjs, wTmpl, wBadMeta, wNestMeta, ValidMim, findObj_mem, findObj_none, findObj_isNone, updateObj_len_le, updateObj_len_eq, findObj_gs, findObj_gn, countInList_app_add, noDupObjs_ap_id, noDupObjs_updateObj_id, updateObj_yw, updateObj_findObj_fs, updateObj_findObj_fo, updateObj_noDupObjs_yk, findObj_pk]
  · grind [V2, stepMim, isOuterMapType, metaCompatible, findObj, updateObj, countSlotRefs, countInList, noDupObjs, wTmpl, wBadMeta, wNestMeta, ValidMim, findObj_mem, findObj_none, findObj_isNone, updateObj_len_le, updateObj_len_eq, findObj_gs, findObj_gn, countInList_app_add, noDupObjs_ap_id, noDupObjs_updateObj_id, updateObj_yw, updateObj_findObj_fs, updateObj_findObj_fo, updateObj_noDupObjs_yk, findObj_pk]
  · grind [V2, stepMim, isOuterMapType, metaCompatible, findObj, updateObj, countSlotRefs, countInList, noDupObjs, wTmpl, wBadMeta, wNestMeta, ValidMim, findObj_mem, findObj_none, findObj_isNone, updateObj_len_le, updateObj_len_eq, findObj_gs, findObj_gn, countInList_app_add, noDupObjs_ap_id, noDupObjs_updateObj_id, updateObj_yw, updateObj_findObj_fs, updateObj_findObj_fo, updateObj_noDupObjs_yk, findObj_pk]
  · rename_i s k v me m m1 m2
    obtain ⟨_, y, y1, y2, _, y3⟩ := v.2.2.2.2 k me
    have un : ∀ l : List BpfMapObj, noDupObjs l → m ∈ l → y ∈ l → m = y := by
      intro l; induction l with
      | nil => intro _ hy; simp at hy
      | cons a t ih => intro n p q; have z := (fn _ _).1 n.1; rcases List.mem_cons.1 p with g | g <;> rcases List.mem_cons.1 q with g2 | g2
                       · rw [g, g2]
                       · subst g; exact absurd (by rw [y2, m2]) (z y g2)
                       · subst g2; exact absurd (by rw [y2, m2]) (z m g)
                       · exact ih n.2 g g2
    rw [un _ v.2.2.1 m1 y1]; exact y3
  · grind [V2, stepMim, isOuterMapType, metaCompatible, findObj, updateObj, countSlotRefs, countInList, noDupObjs, wTmpl, wBadMeta, wNestMeta, ValidMim, findObj_mem, findObj_none, findObj_isNone, updateObj_len_le, updateObj_len_eq, findObj_gs, findObj_gn, countInList_app_add, noDupObjs_ap_id, noDupObjs_updateObj_id, updateObj_yw, updateObj_findObj_fs, updateObj_findObj_fo, updateObj_noDupObjs_yk, findObj_pk]
  · rename_i s m v m1 c
    have q := (v.2.2.2.1 m m1).2
    rcases c with c | c
    · have := (cp _ _).1 c; omega
    · have := (dp _ _).1 c; omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (simp_all [isOuterMapType, metaCompatible, findObj, updateObj, countSlotRefs, countInList, initOuter, stepMim, runMim, noDupObjs, ValidMim, wTmpl, wBadMeta, wNestMeta, wMimOps, findObj_mem, findObj_none, findObj_isNone, updateObj_len_le, updateObj_len_eq, findObj_gs, findObj_gn, countInList_app_add, noDupObjs_ap_id, noDupObjs_updateObj_id, updateObj_yw, updateObj_findObj_fs, updateObj_findObj_fo, updateObj_noDupObjs_yk, findObj_pk]; done)
  · grind [V2, stepMim, isOuterMapType, metaCompatible, findObj, updateObj, countSlotRefs, countInList, noDupObjs, wTmpl, wBadMeta, wNestMeta, ValidMim, findObj_mem, findObj_none, findObj_isNone, updateObj_len_le, updateObj_len_eq, findObj_gs, findObj_gn, countInList_app_add, noDupObjs_ap_id, noDupObjs_updateObj_id, updateObj_yw, updateObj_findObj_fs, updateObj_findObj_fo, updateObj_noDupObjs_yk, findObj_pk]
  · grind [V2, stepMim, isOuterMapType, metaCompatible, findObj, updateObj, countSlotRefs, countInList, noDupObjs, wTmpl, wBadMeta, wNestMeta, ValidMim, findObj_mem, findObj_none, findObj_isNone, updateObj_len_le, updateObj_len_eq, findObj_gs, findObj_gn, countInList_app_add, noDupObjs_ap_id, noDupObjs_updateObj_id, updateObj_yw, updateObj_findObj_fs, updateObj_findObj_fo, updateObj_noDupObjs_yk, findObj_pk]
  · (simp_all [isOuterMapType, metaCompatible, findObj, updateObj, countSlotRefs, countInList, initOuter, stepMim, runMim, noDupObjs, ValidMim, wTmpl, wBadMeta, wNestMeta, wMimOps, findObj_mem, findObj_none, findObj_isNone, updateObj_len_le, updateObj_len_eq, findObj_gs, findObj_gn, countInList_app_add, noDupObjs_ap_id, noDupObjs_updateObj_id, updateObj_yw, updateObj_findObj_fs, updateObj_findObj_fo, updateObj_noDupObjs_yk, findObj_pk]; done)
  · (simp_all [isOuterMapType, metaCompatible, findObj, updateObj, countSlotRefs, countInList, initOuter, stepMim, runMim, noDupObjs, ValidMim, wTmpl, wBadMeta, wNestMeta, wMimOps, findObj_mem, findObj_none, findObj_isNone, updateObj_len_le, updateObj_len_eq, findObj_gs, findObj_gn, countInList_app_add, noDupObjs_ap_id, noDupObjs_updateObj_id, updateObj_yw, updateObj_findObj_fs, updateObj_findObj_fo, updateObj_noDupObjs_yk, findObj_pk]; done)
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
  · (simp_all [isOuterMapType, metaCompatible, findObj, updateObj, countSlotRefs, countInList, initOuter, stepMim, runMim, noDupObjs, ValidMim, wTmpl, wBadMeta, wNestMeta, wMimOps, findObj_mem, findObj_none, findObj_isNone, updateObj_len_le, updateObj_len_eq, findObj_gs, findObj_gn, countInList_app_add, noDupObjs_ap_id, noDupObjs_updateObj_id, updateObj_yw, updateObj_findObj_fs, updateObj_findObj_fo, updateObj_noDupObjs_yk, findObj_pk]; done)
  · grind [V2, stepMim, isOuterMapType, metaCompatible, findObj, updateObj, countSlotRefs, countInList, noDupObjs, wTmpl, wBadMeta, wNestMeta, ValidMim, findObj_mem, findObj_none, findObj_isNone, updateObj_len_le, updateObj_len_eq, findObj_gs, findObj_gn, countInList_app_add, noDupObjs_ap_id, noDupObjs_updateObj_id, updateObj_yw, updateObj_findObj_fs, updateObj_findObj_fo, updateObj_noDupObjs_yk, findObj_pk]
  · grind [V2, stepMim, isOuterMapType, metaCompatible, findObj, updateObj, countSlotRefs, countInList, noDupObjs, wTmpl, wBadMeta, wNestMeta, ValidMim, findObj_mem, findObj_none, findObj_isNone, updateObj_len_le, updateObj_len_eq, findObj_gs, findObj_gn, countInList_app_add, noDupObjs_ap_id, noDupObjs_updateObj_id, updateObj_yw, updateObj_findObj_fs, updateObj_findObj_fo, updateObj_noDupObjs_yk, findObj_pk]
  · (simp_all [isOuterMapType, metaCompatible, findObj, updateObj, countSlotRefs, countInList, initOuter, stepMim, runMim, noDupObjs, ValidMim, wTmpl, wBadMeta, wNestMeta, wMimOps, findObj_mem, findObj_none, findObj_isNone, updateObj_len_le, updateObj_len_eq, findObj_gs, findObj_gn, countInList_app_add, noDupObjs_ap_id, noDupObjs_updateObj_id, updateObj_yw, updateObj_findObj_fs, updateObj_findObj_fo, updateObj_noDupObjs_yk, findObj_pk]; done)
  · (simp_all [isOuterMapType, metaCompatible, findObj, updateObj, countSlotRefs, countInList, initOuter, stepMim, runMim, noDupObjs, ValidMim, wTmpl, wBadMeta, wNestMeta, wMimOps, findObj_mem, findObj_none, findObj_isNone, updateObj_len_le, updateObj_len_eq, findObj_gs, findObj_gn, countInList_app_add, noDupObjs_ap_id, noDupObjs_updateObj_id, updateObj_yw, updateObj_findObj_fs, updateObj_findObj_fo, updateObj_noDupObjs_yk, findObj_pk]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
