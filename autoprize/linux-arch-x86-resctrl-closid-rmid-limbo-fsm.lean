/-
  AutoPrize (autoprize.org), problem linux-arch-x86-resctrl-closid-rmid-limbo-fsm
  Accepted 2026-12-31, proof id 59963, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findClosid_mem (k : Nat) (l : List ClosidSlot) (e : ClosidSlot) (h : findClosid k l = some e) : e ∈ l ∧ e.cid = k := by
  induction l <;> first | grind [findClosid] | grind (splits := 20) [findClosid, Option.isSome]
theorem findClosid_none (k : Nat) (l : List ClosidSlot) (h : findClosid k l = none) : ∀ e ∈ l, e.cid ≠ k := by
  induction l <;> first | grind [findClosid] | grind (splits := 20) [findClosid, Option.isSome]
theorem findClosid_isNone (k : Nat) (l : List ClosidSlot) (h : (findClosid k l).isSome = false) : findClosid k l = none := by
  induction l <;> first | grind [findClosid, Option.isSome] | grind (splits := 20) [findClosid, Option.isSome, Option.isSome]
theorem findClosid_uniq (l : List ClosidSlot) (e : ClosidSlot) (hn : NoDupClosid l) (h : e ∈ l) : findClosid e.cid l = some e := by
  induction l <;> first | grind [findClosid, NoDupClosid] | grind (splits := 20) [findClosid, NoDupClosid, Option.isSome]
theorem findRmid_mem (k : Nat) (l : List RmidSlot) (e : RmidSlot) (h : findRmid k l = some e) : e ∈ l ∧ e.rid = k := by
  induction l <;> first | grind [findRmid] | grind (splits := 20) [findRmid, Option.isSome]
theorem findRmid_none (k : Nat) (l : List RmidSlot) (h : findRmid k l = none) : ∀ e ∈ l, e.rid ≠ k := by
  induction l <;> first | grind [findRmid] | grind (splits := 20) [findRmid, Option.isSome]
theorem findRmid_isNone (k : Nat) (l : List RmidSlot) (h : (findRmid k l).isSome = false) : findRmid k l = none := by
  induction l <;> first | grind [findRmid, Option.isSome] | grind (splits := 20) [findRmid, Option.isSome, Option.isSome]
theorem findRmid_uniq (l : List RmidSlot) (e : RmidSlot) (hn : NoDupRmid l) (h : e ∈ l) : findRmid e.rid l = some e := by
  induction l <;> first | grind [findRmid, NoDupRmid] | grind (splits := 20) [findRmid, NoDupRmid, Option.isSome]
theorem NoDupClosid_append (l : List ClosidSlot) (a : ClosidSlot) (h : NoDupClosid l) (h2 : ∀ x ∈ l, x.cid ≠ a.cid) : NoDupClosid (l ++ [a]) := by
  induction l <;> first | grind [NoDupClosid] | grind (splits := 20) [NoDupClosid, Option.isSome]
theorem NoDupRmid_append (l : List RmidSlot) (a : RmidSlot) (h : NoDupRmid l) (h2 : ∀ x ∈ l, x.rid ≠ a.rid) : NoDupRmid (l ++ [a]) := by
  induction l <;> first | grind [NoDupRmid] | grind (splits := 20) [NoDupRmid, Option.isSome]
theorem updateClosid_len_le (cid : Nat) (st : ClosidState) (l : List ClosidSlot) : (updateClosid cid st l).length ≤ l.length := by
  induction l <;> first | grind [updateClosid] | grind (splits := 20) [updateClosid, Option.isSome]
theorem updateClosid_len_eq (cid : Nat) (st : ClosidState) (l : List ClosidSlot) : (updateClosid cid st l).length = l.length := by
  induction l <;> first | grind [updateClosid] | grind (splits := 20) [updateClosid, Option.isSome]
theorem updateClosid_key (cid : Nat) (st : ClosidState) (l : List ClosidSlot) (x : ClosidSlot) (h : x ∈ updateClosid cid st l) : ∃ y ∈ l, y.cid = x.cid := by
  induction l <;> first | grind [updateClosid] | grind (splits := 20) [updateClosid, Option.isSome]
theorem NoDupClosid_updateClosid_p (cid : Nat) (st : ClosidState) (l : List ClosidSlot) (h : NoDupClosid l) : NoDupClosid (updateClosid cid st l) := by
  induction l <;> first | grind [updateClosid, NoDupClosid, updateClosid_key] | grind (splits := 20) [updateClosid, NoDupClosid, updateClosid_key, Option.isSome]
theorem updateRmid_len_le (rid : Nat) (st : RmidState) (l : List RmidSlot) : (updateRmid rid st l).length ≤ l.length := by
  induction l <;> first | grind [updateRmid] | grind (splits := 20) [updateRmid, Option.isSome]
theorem updateRmid_len_eq (rid : Nat) (st : RmidState) (l : List RmidSlot) : (updateRmid rid st l).length = l.length := by
  induction l <;> first | grind [updateRmid] | grind (splits := 20) [updateRmid, Option.isSome]
theorem updateRmid_key (rid : Nat) (st : RmidState) (l : List RmidSlot) (x : RmidSlot) (h : x ∈ updateRmid rid st l) : ∃ y ∈ l, y.rid = x.rid := by
  induction l <;> first | grind [updateRmid] | grind (splits := 20) [updateRmid, Option.isSome]
theorem NoDupRmid_updateRmid_p (rid : Nat) (st : RmidState) (l : List RmidSlot) (h : NoDupRmid l) : NoDupRmid (updateRmid rid st l) := by
  induction l <;> first | grind [updateRmid, NoDupRmid, updateRmid_key] | grind (splits := 20) [updateRmid, NoDupRmid, updateRmid_key, Option.isSome]
theorem NoDupClosid_cat_cid (l m : List ClosidSlot) : NoDupClosid (l ++ m) ↔ NoDupClosid l ∧ NoDupClosid m ∧ ∀ x ∈ l, ∀ y ∈ m, x.cid ≠ y.cid := by
  induction l <;> first | grind [NoDupClosid] | grind (splits := 20) [NoDupClosid, Option.isSome]
theorem NoDupRmid_cat_rid (l m : List RmidSlot) : NoDupRmid (l ++ m) ↔ NoDupRmid l ∧ NoDupRmid m ∧ ∀ x ∈ l, ∀ y ∈ m, x.rid ≠ y.rid := by
  induction l <;> first | grind [NoDupRmid] | grind (splits := 20) [NoDupRmid, Option.isSome]
theorem findClosid_gs (cid : Nat) (l : List ClosidSlot) (x : ClosidSlot) (h : findClosid cid l = some x) : x ∈ l ∧ (x.cid == cid) := by
  induction l <;> first | grind [findClosid] | grind (splits := 20) [findClosid, Option.isSome]
theorem findClosid_gn (cid : Nat) (l : List ClosidSlot) (h : findClosid cid l = none) : ∀ x ∈ l, ¬(x.cid == cid) := by
  induction l <;> first | grind [findClosid] | grind (splits := 20) [findClosid, Option.isSome]
theorem findRmid_gs (rid : Nat) (l : List RmidSlot) (x : RmidSlot) (h : findRmid rid l = some x) : x ∈ l ∧ (x.rid == rid) := by
  induction l <;> first | grind [findRmid] | grind (splits := 20) [findRmid, Option.isSome]
theorem findRmid_gn (rid : Nat) (l : List RmidSlot) (h : findRmid rid l = none) : ∀ x ∈ l, ¬(x.rid == rid) := by
  induction l <;> first | grind [findRmid] | grind (splits := 20) [findRmid, Option.isSome]
theorem countClosidState_app_add (st : ClosidState) (l m : List ClosidSlot) : countClosidState st (l ++ m) = countClosidState st l + countClosidState st m := by
  induction l <;> first | grind [countClosidState] | grind (splits := 20) [countClosidState, Option.isSome]
theorem countRmidState_app_add (st : RmidState) (l m : List RmidSlot) : countRmidState st (l ++ m) = countRmidState st l + countRmidState st m := by
  induction l <;> first | grind [countRmidState] | grind (splits := 20) [countRmidState, Option.isSome]
theorem countClosidState_findClosid_ge (st : ClosidState) (k : Nat) (l : List ClosidSlot) (e : ClosidSlot) (h : findClosid k l = some e) : ((if e.state == st then 1 else 0)) ≤ countClosidState st l := by
  induction l <;> first | grind [findClosid, countClosidState] | grind (splits := 20) [findClosid, countClosidState, Option.isSome]
theorem countRmidState_findRmid_ge (st : RmidState) (k : Nat) (l : List RmidSlot) (e : RmidSlot) (h : findRmid k l = some e) : ((if e.state == st then 1 else 0)) ≤ countRmidState st l := by
  induction l <;> first | grind [findRmid, countRmidState] | grind (splits := 20) [findRmid, countRmidState, Option.isSome]
theorem NoDupClosid_n_hh (l : List ClosidSlot) : (NoDupClosid l) ↔ (l.map (·.cid)).Nodup := by
  induction l with
  | nil => simp [NoDupClosid]
  | cons a0 t ih => simp only [NoDupClosid, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupRmid_n_hh (l : List RmidSlot) : (NoDupRmid l) ↔ (l.map (·.rid)).Nodup := by
  induction l with
  | nil => simp [NoDupRmid]
  | cons a0 t ih => simp only [NoDupRmid, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupClosid_ap_id (a : ClosidSlot) (l : List ClosidSlot) (h : NoDupClosid l) (h2 : ∀ x ∈ l, x.cid ≠ a.cid) : NoDupClosid (l ++ [a]) := by
  rw [NoDupClosid_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateClosid_cid_s_hh (cid : Nat) (st : ClosidState) (l : List ClosidSlot) : ((updateClosid cid st l).map (·.cid)).Sublist (l.map (·.cid)) := by
  induction l with
  | nil => simp [updateClosid]
  | cons a0 t ih =>
    simp only [updateClosid, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupClosid_updateClosid_id (cid : Nat) (st : ClosidState) (l : List ClosidSlot) (h : NoDupClosid l) : NoDupClosid (updateClosid cid st l) := by
  rw [NoDupClosid_n_hh] at h ⊢; exact h.sublist (updateClosid_cid_s_hh cid st l)
theorem NoDupRmid_ap_id (a : RmidSlot) (l : List RmidSlot) (h : NoDupRmid l) (h2 : ∀ x ∈ l, x.rid ≠ a.rid) : NoDupRmid (l ++ [a]) := by
  rw [NoDupRmid_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateRmid_rid_s_hh (rid : Nat) (st : RmidState) (l : List RmidSlot) : ((updateRmid rid st l).map (·.rid)).Sublist (l.map (·.rid)) := by
  induction l with
  | nil => simp [updateRmid]
  | cons a0 t ih =>
    simp only [updateRmid, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupRmid_updateRmid_id (rid : Nat) (st : RmidState) (l : List RmidSlot) (h : NoDupRmid l) : NoDupRmid (updateRmid rid st l) := by
  rw [NoDupRmid_n_hh] at h ⊢; exact h.sublist (updateRmid_rid_s_hh rid st l)
theorem countClosidState_findClosid_fle (st : ClosidState) (k0 : Nat) (l0 : List ClosidSlot) (e0 : ClosidSlot) (h : findClosid k0 l0 = some e0) : (if e0.state == st then 1 else 0) ≤ countClosidState st l0 := by
  induction l0 with
  | nil => simp [findClosid] at h
  | cons a0 t0 ih =>
    simp only [findClosid] at h; split at h
    · cases h; simp only [countClosidState]; omega
    · have := ih h; simp only [countClosidState]; omega
theorem countRmidState_findRmid_fle (st : RmidState) (k0 : Nat) (l0 : List RmidSlot) (e0 : RmidSlot) (h : findRmid k0 l0 = some e0) : (if e0.state == st then 1 else 0) ≤ countRmidState st l0 := by
  induction l0 with
  | nil => simp [findRmid] at h
  | cons a0 t0 ih =>
    simp only [findRmid] at h; split at h
    · cases h; simp only [countRmidState]; omega
    · have := ih h; simp only [countRmidState]; omega
--w143
def cct (b : ClosidState) (x : ClosidSlot) : Nat := if x.state == b then 1 else 0
theorem cfm (k : Nat) (l : List ClosidSlot) (x : ClosidSlot) (h : findClosid k l = some x) : x ∈ l ∧ x.cid = k := by
  induction l with
  | nil => simp [findClosid] at h
  | cons a t ih => simp only [findClosid] at h; split at h
                   · rename_i c; simp at c; cases h; exact ⟨by simp, c⟩
                   · have := ih h; exact ⟨by simp [this.1], this.2⟩
theorem cc1 (b : ClosidState) (l : List ClosidSlot) (x : ClosidSlot) (h : x ∈ l) (e : x.state = b) : 1 ≤ countClosidState b l := by
  induction l with
  | nil => simp at h
  | cons a t ih => simp only [countClosidState]; rcases List.mem_cons.1 h with g | g
                   · rw [← g]; simp [e]
                   · have := ih g; omega
theorem cuu (k : Nat) (v : ClosidState) (l : List ClosidSlot) (t : ClosidSlot) (h : findClosid k l = some t) : (updateClosid k v l).length = l.length ∧ (∀ b, countClosidState b (updateClosid k v l) + cct b t = countClosidState b l + cct b { t with state := v }) ∧ (∀ x ∈ updateClosid k v l, ∃ y ∈ l, x.cid = y.cid) ∧ (NoDupClosid l → NoDupClosid (updateClosid k v l)) ∧ ∀ j, j ≠ k → findClosid j (updateClosid k v l) = findClosid j l := by
  induction l with
  | nil => simp [findClosid] at h
  | cons a r ih => simp only [findClosid] at h; simp only [updateClosid]; split at h
                   · rename_i c; rw [if_pos c]; cases h; refine ⟨rfl, fun b => by simp only [countClosidState, cct]; omega, fun x hx => ?_, fun hn => ⟨hn.1, hn.2⟩, fun j hj => ?_⟩
                     · rcases List.mem_cons.1 hx with g | g
                       · exact ⟨t, by simp, by rw [g]⟩
                       · exact ⟨x, by simp [g], rfl⟩
                     · simp at c; simp [findClosid, c, Ne.symm hj]
                   · rename_i c; rw [if_neg c]; obtain ⟨a1, a2, a3, a4, a5⟩ := ih h; refine ⟨by simp [a1], fun b => by have := a2 b; simp only [countClosidState]; omega, fun x hx => ?_, fun hn => ⟨fun x hx => ?_, a4 hn.2⟩, fun j hj => ?_⟩
                     · rcases List.mem_cons.1 hx with g | g
                       · exact ⟨a, by simp, by rw [g]⟩
                       · obtain ⟨y, y1, y2⟩ := a3 x g; exact ⟨y, by simp [y1], y2⟩
                     · obtain ⟨y, y1, y2⟩ := a3 x hx; rw [y2]; exact hn.1 y y1
                     · simp only [findClosid, a5 j hj]

def rct (b : RmidState) (x : RmidSlot) : Nat := if x.state == b then 1 else 0
theorem rfm' (k : Nat) (l : List RmidSlot) (x : RmidSlot) (h : findRmid k l = some x) : x ∈ l ∧ x.rid = k := by
  induction l with
  | nil => simp [findRmid] at h
  | cons a t ih => simp only [findRmid] at h; split at h
                   · rename_i c; simp at c; cases h; exact ⟨by simp, c⟩
                   · have := ih h; exact ⟨by simp [this.1], this.2⟩
theorem rc1 (b : RmidState) (l : List RmidSlot) (x : RmidSlot) (h : x ∈ l) (e : x.state = b) : 1 ≤ countRmidState b l := by
  induction l with
  | nil => simp at h
  | cons a t ih => simp only [countRmidState]; rcases List.mem_cons.1 h with g | g
                   · rw [← g]; simp [e]
                   · have := ih g; omega
theorem ruu (k : Nat) (v : RmidState) (l : List RmidSlot) (t : RmidSlot) (h : findRmid k l = some t) : (updateRmid k v l).length = l.length ∧ (∀ b, countRmidState b (updateRmid k v l) + rct b t = countRmidState b l + rct b { t with state := v }) ∧ (∀ x ∈ updateRmid k v l, ∃ y ∈ l, x.rid = y.rid) ∧ (NoDupRmid l → NoDupRmid (updateRmid k v l)) ∧ ∀ j, j ≠ k → findRmid j (updateRmid k v l) = findRmid j l := by
  induction l with
  | nil => simp [findRmid] at h
  | cons a r ih => simp only [findRmid] at h; simp only [updateRmid]; split at h
                   · rename_i c; rw [if_pos c]; cases h; refine ⟨rfl, fun b => by simp only [countRmidState, rct]; omega, fun x hx => ?_, fun hn => ⟨hn.1, hn.2⟩, fun j hj => ?_⟩
                     · rcases List.mem_cons.1 hx with g | g
                       · exact ⟨t, by simp, by rw [g]⟩
                       · exact ⟨x, by simp [g], rfl⟩
                     · simp at c; simp [findRmid, c, Ne.symm hj]
                   · rename_i c; rw [if_neg c]; obtain ⟨a1, a2, a3, a4, a5⟩ := ih h; refine ⟨by simp [a1], fun b => by have := a2 b; simp only [countRmidState]; omega, fun x hx => ?_, fun hn => ⟨fun x hx => ?_, a4 hn.2⟩, fun j hj => ?_⟩
                     · rcases List.mem_cons.1 hx with g | g
                       · exact ⟨a, by simp, by rw [g]⟩
                       · obtain ⟨y, y1, y2⟩ := a3 x g; exact ⟨y, by simp [y1], y2⟩
                     · obtain ⟨y, y1, y2⟩ := a3 x hx; rw [y2]; exact hn.1 y y1
                     · simp only [findRmid, a5 j hj]

theorem step_ok (s : ResctrlState) (op : ResctrlOp) (h : ValidResctrl s) : ValidResctrl (stepResctrl s op) := by
  cases op with
  | allocClosid k =>
    simp only [stepResctrl]; split
    · rename_i hk; split
      · rename_i x e; split
        · rename_i c; simp at c; obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩ := h; obtain ⟨a1, a2, a3, a4, a5⟩ := cuu k .active _ x e; have z := a5 0 (by omega); have w := cfm _ _ _ (z.trans b5); have w := cc1 .active _ _ w.1 rfl
          have q1 := a2 .free; have q2 := a2 .active; simp [cct, c] at q1 q2
          exact ⟨by dsimp only; omega, b2, a4 b3, b4, z.trans b5, b6, by dsimp only; omega, by dsimp only; omega, b9, b10, b11, by dsimp only; omega, b13⟩
        · exact h
      · exact h
    · exact h
  | freeClosid k =>
    simp only [stepResctrl]; split
    · rename_i hk; split
      · rename_i x e; split
        · rename_i c; simp at c; obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩ := h; obtain ⟨a1, a2, a3, a4, a5⟩ := cuu k .free _ x e; have z := a5 0 (by omega); have w := cfm _ _ _ (z.trans b5); have w := cc1 .active _ _ w.1 rfl
          have q1 := a2 .free; have q2 := a2 .active; simp [cct, c] at q1 q2
          exact ⟨by dsimp only; omega, b2, a4 b3, b4, z.trans b5, b6, by dsimp only; omega, by dsimp only; omega, b9, b10, b11, by dsimp only; omega, b13⟩
        · exact h
      · exact h
    · exact h
  | allocRmid k =>
    simp only [stepResctrl]; split
    · rename_i hk; split
      · rename_i x e; split
        · rename_i c; simp at c; obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩ := h; obtain ⟨a1, a2, a3, a4, a5⟩ := ruu k .active _ x e; have z := a5 0 (by omega); have w := rfm' _ _ _ (z.trans b6); have w := rc1 .active _ _ w.1 rfl
          have q1 := a2 .free; have q2 := a2 .active; have q3 := a2 .limbo; simp [rct, c] at q1 q2 q3
          exact ⟨b1, by dsimp only; omega, b3, a4 b4, b5, z.trans b6, b7, b8, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, b12, by dsimp only; omega⟩
        · exact h
      · exact h
    · exact h
  | retireRmid k =>
    simp only [stepResctrl]; split
    · rename_i hk; split
      · rename_i x e; split
        · rename_i c; simp at c; obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩ := h; obtain ⟨a1, a2, a3, a4, a5⟩ := ruu k .limbo _ x e; have z := a5 0 (by omega); have w := rfm' _ _ _ (z.trans b6); have w := rc1 .active _ _ w.1 rfl
          have q1 := a2 .free; have q2 := a2 .active; have q3 := a2 .limbo; simp [rct, c] at q1 q2 q3
          exact ⟨b1, by dsimp only; omega, b3, a4 b4, b5, z.trans b6, b7, b8, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, b12, by dsimp only; omega⟩
        · exact h
      · exact h
    · exact h
  | drainLimbo k =>
    simp only [stepResctrl]; split
    · rename_i hk; split
      · rename_i x e; split
        · rename_i c; simp at c; obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩ := h; obtain ⟨a1, a2, a3, a4, a5⟩ := ruu k .free _ x e; have z := a5 0 (by omega); have w := rfm' _ _ _ (z.trans b6); have w := rc1 .active _ _ w.1 rfl
          have q1 := a2 .free; have q2 := a2 .active; have q3 := a2 .limbo; simp [rct, c] at q1 q2 q3
          exact ⟨b1, by dsimp only; omega, b3, a4 b4, b5, z.trans b6, b7, b8, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, b12, by dsimp only; omega⟩
        · exact h
      · exact h
    · exact h
theorem zcul (k : Nat) (v : ClosidState) (l : List ClosidSlot) : (updateClosid k v l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updateClosid]; split <;> simp [ih]
theorem zcca (b : ClosidState) (l : List ClosidSlot) (a : ClosidSlot) : countClosidState b (l ++ [a]) = countClosidState b l + (if a.state == b then 1 else 0) := by
  induction l with
  | nil => simp [countClosidState]
  | cons x t ih => simp only [List.cons_append, countClosidState, ih]; omega
theorem zcfa (k : Nat) (l : List ClosidSlot) (a v : ClosidSlot) (h : findClosid k l = some v) : findClosid k (l ++ [a]) = some v := by
  induction l with
  | nil => simp [findClosid] at h
  | cons b t ih => simp only [List.cons_append, findClosid] at h ⊢; split at h
                   · rename_i c; rw [if_pos c]; exact h
                   · rename_i c; rw [if_neg c]; exact ih h

theorem zcmk : ∀ n, (∀ c ∈ mkClosids n, c.cid < n ∧ True) ∧ NoDupClosid (mkClosids n) ∧ (mkClosids n).length = n := by
  have ap : ∀ (l : List ClosidSlot) (a : ClosidSlot), (∀ x ∈ l, x.cid ≠ a.cid) → NoDupClosid l → NoDupClosid (l ++ [a]) := by
    intro l a; induction l with
    | nil => intro _ _; exact ⟨by simp, trivial⟩
    | cons b t ih => intro h1 h2; refine ⟨fun x hx => ?_, ih (fun x hx => h1 x (by simp [hx])) h2.2⟩
                     rcases List.mem_append.1 hx with g | g
                     · exact h2.1 x g
                     · simp at g; rw [g]; exact h1 b (by simp)
  intro n; induction n with
  | zero => exact ⟨by simp [mkClosids], trivial, rfl⟩
  | succ n ih => refine ⟨fun c hc => ?_, ap _ _ (fun x hx => Nat.ne_of_lt (ih.1 x hx).1) ih.2.1, by simp [mkClosids, ih.2.2]⟩
                 rcases List.mem_append.1 hc with g | g
                 · have := ih.1 c g; exact ⟨by omega, this.2⟩
                 · simp only [List.mem_singleton] at g; rw [g]; exact ⟨by simp, trivial⟩

theorem zcin (n : Nat) : findClosid 0 (mkClosids (n+1)) = some { cid := 0, state := .active } ∧ countClosidState .active (mkClosids (n+1)) = 1 ∧ countClosidState .free (mkClosids (n+1)) = n := by
  induction n with
  | zero => simp [mkClosids, findClosid, countClosidState]
  | succ n ih => rw [mkClosids]; refine ⟨zcfa _ _ _ _ ih.1, ?_, ?_⟩ <;> rw [zcca] <;> simp [ih]
--nohint zcul
--nohint zcca
--nohint zcfa
--nohint zcmk
--nohint zcin

theorem zrul (k : Nat) (v : RmidState) (l : List RmidSlot) : (updateRmid k v l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updateRmid]; split <;> simp [ih]
theorem zrca (b : RmidState) (l : List RmidSlot) (a : RmidSlot) : countRmidState b (l ++ [a]) = countRmidState b l + (if a.state == b then 1 else 0) := by
  induction l with
  | nil => simp [countRmidState]
  | cons x t ih => simp only [List.cons_append, countRmidState, ih]; omega
theorem zrfa (k : Nat) (l : List RmidSlot) (a v : RmidSlot) (h : findRmid k l = some v) : findRmid k (l ++ [a]) = some v := by
  induction l with
  | nil => simp [findRmid] at h
  | cons b t ih => simp only [List.cons_append, findRmid] at h ⊢; split at h
                   · rename_i c; rw [if_pos c]; exact h
                   · rename_i c; rw [if_neg c]; exact ih h

theorem zrmk : ∀ n, (∀ c ∈ mkRmids n, c.rid < n ∧ True) ∧ NoDupRmid (mkRmids n) ∧ (mkRmids n).length = n := by
  have ap : ∀ (l : List RmidSlot) (a : RmidSlot), (∀ x ∈ l, x.rid ≠ a.rid) → NoDupRmid l → NoDupRmid (l ++ [a]) := by
    intro l a; induction l with
    | nil => intro _ _; exact ⟨by simp, trivial⟩
    | cons b t ih => intro h1 h2; refine ⟨fun x hx => ?_, ih (fun x hx => h1 x (by simp [hx])) h2.2⟩
                     rcases List.mem_append.1 hx with g | g
                     · exact h2.1 x g
                     · simp at g; rw [g]; exact h1 b (by simp)
  intro n; induction n with
  | zero => exact ⟨by simp [mkRmids], trivial, rfl⟩
  | succ n ih => refine ⟨fun c hc => ?_, ap _ _ (fun x hx => Nat.ne_of_lt (ih.1 x hx).1) ih.2.1, by simp [mkRmids, ih.2.2]⟩
                 rcases List.mem_append.1 hc with g | g
                 · have := ih.1 c g; exact ⟨by omega, this.2⟩
                 · simp only [List.mem_singleton] at g; rw [g]; exact ⟨by simp, trivial⟩

theorem zrin (n : Nat) : findRmid 0 (mkRmids (n+1)) = some { rid := 0, state := .active } ∧ countRmidState .active (mkRmids (n+1)) = 1 ∧ countRmidState .free (mkRmids (n+1)) = n ∧ countRmidState .limbo (mkRmids (n+1)) = 0 := by
  induction n with
  | zero => simp [mkRmids, findRmid, countRmidState]
  | succ n ih => rw [mkRmids]; refine ⟨zrfa _ _ _ _ ih.1, ?_, ?_, ?_⟩ <;> rw [zrca] <;> simp [ih]
--nohint zrul
--nohint zrca
--nohint zrfa
--nohint zrmk
--nohint zrin

theorem zcls (s : ResctrlState) (op : ResctrlOp) : (stepResctrl s op).closids.length = s.closids.length := by
  cases op <;> simp only [stepResctrl] <;> (repeat' split) <;> first | rfl | exact zcul _ _ _
theorem zclr (ops : List ResctrlOp) : ∀ s, (runResctrl s ops).closids.length = s.closids.length := by
  induction ops with
  | nil => intro s; rfl
  | cons o r ih => intro s; exact (ih _).trans (zcls s o)

theorem zrls (s : ResctrlState) (op : ResctrlOp) : (stepResctrl s op).rmids.length = s.rmids.length := by
  cases op <;> simp only [stepResctrl] <;> (repeat' split) <;> first | rfl | exact zrul _ _ _
theorem zrlr (ops : List ResctrlOp) : ∀ s, (runResctrl s ops).rmids.length = s.rmids.length := by
  induction ops with
  | nil => intro s; rfl
  | cons o r ih => intro s; exact (ih _).trans (zrls s o)

theorem iz (a b : Nat) : ValidResctrl (initResctrl a b) := by
  obtain ⟨c, hc⟩ : ∃ c, (if a < 2 then 2 else a) = c + 1 + 1 := ⟨(if a < 2 then 2 else a) - 2, by split <;> omega⟩
  obtain ⟨d, hd⟩ : ∃ d, (if b < 2 then 2 else b) = d + 1 + 1 := ⟨(if b < 2 then 2 else b) - 2, by split <;> omega⟩
  simp only [initResctrl, hc, hd]
  obtain ⟨_, p2, p3⟩ := zcmk (c+1+1); obtain ⟨_, q2, q3⟩ := zrmk (d+1+1)
  obtain ⟨p4, p5, p6⟩ := zcin (c+1); obtain ⟨q4, q5, q6, q7⟩ := zrin (d+1)
  refine ⟨?_, ?_, p2, q2, p4, q4, p5.symm, ?_, q5.symm, q7.symm, ?_, Nat.le_refl _, Nat.le_refl _⟩ <;> simp only [p3, q3, p5, p6, q5, q6, q7] <;> omega
--nohint zcls
--nohint zclr
--nohint zrls
--nohint zrlr
--nohint iz


theorem run_ok (ops : List ResctrlOp) : ∀ s, ValidResctrl s → ValidResctrl (runResctrl s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

theorem rz (ops : List ResctrlOp) : ∀ s : ResctrlState, ValidResctrl s → ValidResctrl (runResctrl s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons o r ih => intro s h; exact ih _ (step_ok s o h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i a b ops
    exact rz ops _ (iz a b)
  · rename_i a b ops
    exact zclr ops _
  · rename_i a b ops
    exact zrlr ops _
  · rename_i a b ops
    exact (rz ops _ (iz a b)).2.2.2.2.1
  · rename_i a b ops
    exact (rz ops _ (iz a b)).2.2.2.2.2.1
  · rfl
  · rfl
  · rfl
  · rfl
  · (simp_all [findClosid, updateClosid, findRmid, updateRmid, countClosidState, countRmidState, mkClosids, mkRmids, initResctrl, stepResctrl, runResctrl, NoDupClosid, NoDupRmid, ValidResctrl, resctrlWitnessTrace, findClosid_mem, findClosid_none, findClosid_isNone, findClosid_uniq, findRmid_mem, findRmid_none, findRmid_isNone, findRmid_uniq, NoDupClosid_append, NoDupRmid_append, updateClosid_len_le, updateClosid_len_eq, updateClosid_key, NoDupClosid_updateClosid_p, updateRmid_len_le, updateRmid_len_eq, updateRmid_key, NoDupRmid_updateRmid_p, NoDupClosid_cat_cid, NoDupRmid_cat_rid, findClosid_gs, findClosid_gn, findRmid_gs, findRmid_gn, countClosidState_app_add, countRmidState_app_add, countClosidState_findClosid_ge, countRmidState_findRmid_ge, NoDupClosid_ap_id, NoDupClosid_updateClosid_id, NoDupRmid_ap_id, NoDupRmid_updateRmid_id, countClosidState_findClosid_fle, countRmidState_findRmid_fle, cfm, cc1, cuu, rc1, ruu]; done)
  · (simp_all [findClosid, updateClosid, findRmid, updateRmid, countClosidState, countRmidState, mkClosids, mkRmids, initResctrl, stepResctrl, runResctrl, NoDupClosid, NoDupRmid, ValidResctrl, resctrlWitnessTrace, findClosid_mem, findClosid_none, findClosid_isNone, findClosid_uniq, findRmid_mem, findRmid_none, findRmid_isNone, findRmid_uniq, NoDupClosid_append, NoDupRmid_append, updateClosid_len_le, updateClosid_len_eq, updateClosid_key, NoDupClosid_updateClosid_p, updateRmid_len_le, updateRmid_len_eq, updateRmid_key, NoDupRmid_updateRmid_p, NoDupClosid_cat_cid, NoDupRmid_cat_rid, findClosid_gs, findClosid_gn, findRmid_gs, findRmid_gn, countClosidState_app_add, countRmidState_app_add, countClosidState_findClosid_ge, countRmidState_findRmid_ge, NoDupClosid_ap_id, NoDupClosid_updateClosid_id, NoDupRmid_ap_id, NoDupRmid_updateRmid_id, countClosidState_findClosid_fle, countRmidState_findRmid_fle, cfm, cc1, cuu, rc1, ruu]; done)
  · (simp_all [findClosid, updateClosid, findRmid, updateRmid, countClosidState, countRmidState, mkClosids, mkRmids, initResctrl, stepResctrl, runResctrl, NoDupClosid, NoDupRmid, ValidResctrl, resctrlWitnessTrace, findClosid_mem, findClosid_none, findClosid_isNone, findClosid_uniq, findRmid_mem, findRmid_none, findRmid_isNone, findRmid_uniq, NoDupClosid_append, NoDupRmid_append, updateClosid_len_le, updateClosid_len_eq, updateClosid_key, NoDupClosid_updateClosid_p, updateRmid_len_le, updateRmid_len_eq, updateRmid_key, NoDupRmid_updateRmid_p, NoDupClosid_cat_cid, NoDupRmid_cat_rid, findClosid_gs, findClosid_gn, findRmid_gs, findRmid_gn, countClosidState_app_add, countRmidState_app_add, countClosidState_findClosid_ge, countRmidState_findRmid_ge, NoDupClosid_ap_id, NoDupClosid_updateClosid_id, NoDupRmid_ap_id, NoDupRmid_updateRmid_id, countClosidState_findClosid_fle, countRmidState_findRmid_fle, cfm, cc1, cuu, rc1, ruu]; done)
  · grind [ValidResctrl, stepResctrl, findClosid, updateClosid, findRmid, updateRmid, countClosidState, countRmidState, mkClosids, mkRmids, NoDupClosid, NoDupRmid, findClosid_mem, findClosid_none, findClosid_isNone, findClosid_uniq, findRmid_mem, findRmid_none, findRmid_isNone, findRmid_uniq, NoDupClosid_append, NoDupRmid_append, updateClosid_len_le, updateClosid_len_eq, updateClosid_key, NoDupClosid_updateClosid_p, updateRmid_len_le, updateRmid_len_eq, updateRmid_key, NoDupRmid_updateRmid_p, NoDupClosid_cat_cid, NoDupRmid_cat_rid, findClosid_gs, findClosid_gn, findRmid_gs, findRmid_gn, countClosidState_app_add, countRmidState_app_add, countClosidState_findClosid_ge, countRmidState_findRmid_ge, NoDupClosid_ap_id, NoDupClosid_updateClosid_id, NoDupRmid_ap_id, NoDupRmid_updateRmid_id, countClosidState_findClosid_fle, countRmidState_findRmid_fle, cfm, cc1, cuu, rc1, ruu]
  · (simp_all [findClosid, updateClosid, findRmid, updateRmid, countClosidState, countRmidState, mkClosids, mkRmids, initResctrl, stepResctrl, runResctrl, NoDupClosid, NoDupRmid, ValidResctrl, resctrlWitnessTrace, findClosid_mem, findClosid_none, findClosid_isNone, findClosid_uniq, findRmid_mem, findRmid_none, findRmid_isNone, findRmid_uniq, NoDupClosid_append, NoDupRmid_append, updateClosid_len_le, updateClosid_len_eq, updateClosid_key, NoDupClosid_updateClosid_p, updateRmid_len_le, updateRmid_len_eq, updateRmid_key, NoDupRmid_updateRmid_p, NoDupClosid_cat_cid, NoDupRmid_cat_rid, findClosid_gs, findClosid_gn, findRmid_gs, findRmid_gn, countClosidState_app_add, countRmidState_app_add, countClosidState_findClosid_ge, countRmidState_findRmid_ge, NoDupClosid_ap_id, NoDupClosid_updateClosid_id, NoDupRmid_ap_id, NoDupRmid_updateRmid_id, countClosidState_findClosid_fle, countRmidState_findRmid_fle, cfm, cc1, cuu, rc1, ruu]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
