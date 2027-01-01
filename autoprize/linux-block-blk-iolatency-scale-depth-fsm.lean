/-
  AutoPrize (autoprize.org), problem linux-block-blk-iolatency-scale-depth-fsm
  Accepted 2026-12-31, proof id 60075, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findGrp_mem (k : Nat) (l : List LatencyGrp) (e : LatencyGrp) (h : findGrp k l = some e) : e ∈ l ∧ e.grpId = k := by
  induction l <;> first | grind [findGrp] | grind (splits := 20) [findGrp, Option.isSome]
theorem findGrp_none (k : Nat) (l : List LatencyGrp) (h : findGrp k l = none) : ∀ e ∈ l, e.grpId ≠ k := by
  induction l <;> first | grind [findGrp] | grind (splits := 20) [findGrp, Option.isSome]
theorem findGrp_isNone (k : Nat) (l : List LatencyGrp) (h : (findGrp k l).isSome = false) : findGrp k l = none := by
  induction l <;> first | grind [findGrp, Option.isSome] | grind (splits := 20) [findGrp, Option.isSome, Option.isSome]
theorem findGrp_uniq (l : List LatencyGrp) (e : LatencyGrp) (hn : NoDupGrpId l) (h : e ∈ l) : findGrp e.grpId l = some e := by
  induction l <;> first | grind [findGrp, NoDupGrpId] | grind (splits := 20) [findGrp, NoDupGrpId, Option.isSome]
theorem updateGrp_mem (k : Nat) (fn : LatencyGrp → LatencyGrp) (l : List LatencyGrp) (x : LatencyGrp) (h : x ∈ updateGrp k fn l) : x ∈ l ∨ ∃ e, findGrp k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findGrp, updateGrp] | grind (splits := 20) [findGrp, updateGrp, Option.isSome]
theorem updateGrp_same (k : Nat) (fn : LatencyGrp → LatencyGrp) (l : List LatencyGrp) (hf : ∀ e, (fn e).grpId = e.grpId) : findGrp k (updateGrp k fn l) = (findGrp k l).map fn := by
  induction l <;> first | grind [findGrp, updateGrp] | grind (splits := 20) [findGrp, updateGrp, Option.isSome]
theorem updateGrp_other (k j : Nat) (fn : LatencyGrp → LatencyGrp) (l : List LatencyGrp) (hf : ∀ e, (fn e).grpId = e.grpId) (h : j ≠ k) : findGrp j (updateGrp k fn l) = findGrp j l := by
  induction l <;> first | grind [findGrp, updateGrp] | grind (splits := 20) [findGrp, updateGrp, Option.isSome]
theorem updateGrp_memk (k : Nat) (fn : LatencyGrp → LatencyGrp) (l : List LatencyGrp) (x : LatencyGrp) (hf : ∀ e, (fn e).grpId = e.grpId) (hn : NoDupGrpId l) (h : x ∈ updateGrp k fn l) : (x ∈ l ∧ x.grpId ≠ k) ∨ ∃ e, findGrp k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findGrp, updateGrp, NoDupGrpId, updateGrp_mem, findGrp_mem] | grind (splits := 20) [findGrp, updateGrp, NoDupGrpId, updateGrp_mem, findGrp_mem, Option.isSome]
theorem sumInflight_updateGrp (k : Nat) (fn : LatencyGrp → LatencyGrp) (l : List LatencyGrp) (e : LatencyGrp) (h : findGrp k l = some e) : sumInflight (updateGrp k fn l) + (e.inflight) = sumInflight l + ((fn e).inflight) := by
  induction l <;> first | grind [findGrp, updateGrp, sumInflight] | grind (splits := 20) [findGrp, updateGrp, sumInflight, Option.isSome]
theorem sumInflight_findGrp_le (k : Nat) (l : List LatencyGrp) (e : LatencyGrp) (h : findGrp k l = some e) : (e.inflight) ≤ sumInflight l := by
  induction l <;> first | grind [findGrp, sumInflight] | grind (splits := 20) [findGrp, sumInflight, Option.isSome]
theorem updateGrp_length (k : Nat) (fn : LatencyGrp → LatencyGrp) (l : List LatencyGrp) : (updateGrp k fn l).length = l.length := by
  induction l <;> first | grind [updateGrp] | grind (splits := 20) [updateGrp, Option.isSome]
theorem NoDupGrpId_updateGrp (k : Nat) (fn : LatencyGrp → LatencyGrp) (l : List LatencyGrp) (hf : ∀ e, (fn e).grpId = e.grpId) (h : NoDupGrpId l) : NoDupGrpId (updateGrp k fn l) := by
  induction l <;> first | grind [updateGrp, NoDupGrpId, findGrp_mem, updateGrp_mem] | grind (splits := 20) [updateGrp, NoDupGrpId, findGrp_mem, updateGrp_mem, Option.isSome]
theorem sumInflight_append (l m : List LatencyGrp) : sumInflight (l ++ m) = sumInflight l + sumInflight m := by
  induction l <;> first | grind [sumInflight] | grind (splits := 20) [sumInflight, Option.isSome]
theorem NoDupGrpId_append (l : List LatencyGrp) (a : LatencyGrp) (h : NoDupGrpId l) (h2 : ∀ x ∈ l, x.grpId ≠ a.grpId) : NoDupGrpId (l ++ [a]) := by
  induction l <;> first | grind [NoDupGrpId] | grind (splits := 20) [NoDupGrpId, Option.isSome]
theorem scaleDownPeers_len_le (victimId newCookie : Nat) (l : List LatencyGrp) : (scaleDownPeers victimId newCookie l).length ≤ l.length := by
  induction l <;> first | grind [scaleDownPeers] | grind (splits := 20) [scaleDownPeers, Option.isSome]
theorem scaleDownPeers_len_eq (victimId newCookie : Nat) (l : List LatencyGrp) : (scaleDownPeers victimId newCookie l).length = l.length := by
  induction l <;> first | grind [scaleDownPeers] | grind (splits := 20) [scaleDownPeers, Option.isSome]
theorem sumInflight_scaleDownPeers_eq (victimId newCookie : Nat) (l : List LatencyGrp) : sumInflight (scaleDownPeers victimId newCookie l) = sumInflight l := by
  induction l <;> first | grind [scaleDownPeers, sumInflight] | grind (splits := 20) [scaleDownPeers, sumInflight, Option.isSome]
theorem sumInflight_scaleDownPeers_le (victimId newCookie : Nat) (l : List LatencyGrp) : sumInflight (scaleDownPeers victimId newCookie l) ≤ sumInflight l := by
  induction l <;> first | grind [scaleDownPeers, sumInflight] | grind (splits := 20) [scaleDownPeers, sumInflight, Option.isSome]
theorem scaleDownPeers_key (victimId newCookie : Nat) (l : List LatencyGrp) (x : LatencyGrp) (h : x ∈ scaleDownPeers victimId newCookie l) : ∃ y ∈ l, y.grpId = x.grpId := by
  induction l <;> first | grind [scaleDownPeers] | grind (splits := 20) [scaleDownPeers, Option.isSome]
theorem NoDupGrpId_scaleDownPeers_p (victimId newCookie : Nat) (l : List LatencyGrp) (h : NoDupGrpId l) : NoDupGrpId (scaleDownPeers victimId newCookie l) := by
  induction l <;> first | grind [scaleDownPeers, NoDupGrpId, scaleDownPeers_key] | grind (splits := 20) [scaleDownPeers, NoDupGrpId, scaleDownPeers_key, Option.isSome]
theorem NoDupGrpId_cat_grpId (l m : List LatencyGrp) : NoDupGrpId (l ++ m) ↔ NoDupGrpId l ∧ NoDupGrpId m ∧ ∀ x ∈ l, ∀ y ∈ m, x.grpId ≠ y.grpId := by
  induction l <;> first | grind [NoDupGrpId] | grind (splits := 20) [NoDupGrpId, Option.isSome]
theorem findGrp_gs (grpId : Nat) (l : List LatencyGrp) (x : LatencyGrp) (h : findGrp grpId l = some x) : x ∈ l ∧ (x.grpId == grpId) := by
  induction l <;> first | grind [findGrp] | grind (splits := 20) [findGrp, Option.isSome]
theorem findGrp_gn (grpId : Nat) (l : List LatencyGrp) (h : findGrp grpId l = none) : ∀ x ∈ l, ¬(x.grpId == grpId) := by
  induction l <;> first | grind [findGrp] | grind (splits := 20) [findGrp, Option.isSome]
theorem sumInflight_app_add  (l m : List LatencyGrp) : sumInflight  (l ++ m) = sumInflight  l + sumInflight  m := by
  induction l <;> first | grind [sumInflight] | grind (splits := 20) [sumInflight, Option.isSome]
theorem NoDupGrpId_n_hh (l : List LatencyGrp) : (NoDupGrpId l) ↔ (l.map (·.grpId)).Nodup := by
  induction l with
  | nil => simp [NoDupGrpId]
  | cons a0 t ih => simp only [NoDupGrpId, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupGrpId_ap_id (a : LatencyGrp) (l : List LatencyGrp) (h : NoDupGrpId l) (h2 : ∀ x ∈ l, x.grpId ≠ a.grpId) : NoDupGrpId (l ++ [a]) := by
  rw [NoDupGrpId_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateGrp_grpId_s_hh (grpId : Nat) (f : LatencyGrp → LatencyGrp) (l : List LatencyGrp) (hf_f : ∀ x, (f x).grpId = x.grpId) : ((updateGrp grpId f l).map (·.grpId)).Sublist (l.map (·.grpId)) := by
  induction l with
  | nil => simp [updateGrp]
  | cons a0 t ih =>
    simp only [updateGrp, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupGrpId_updateGrp_id (grpId : Nat) (f : LatencyGrp → LatencyGrp) (l : List LatencyGrp) (hf_f : ∀ x, (f x).grpId = x.grpId) (h : NoDupGrpId l) : NoDupGrpId (updateGrp grpId f l) := by
  rw [NoDupGrpId_n_hh] at h ⊢; exact h.sublist (updateGrp_grpId_s_hh grpId f l hf_f)
theorem scaleDownPeers_grpId_s_hh (victimId newCookie : Nat) (l : List LatencyGrp) : ((scaleDownPeers victimId newCookie l).map (·.grpId)).Sublist (l.map (·.grpId)) := by
  induction l with
  | nil => simp [scaleDownPeers]
  | cons a0 t ih =>
    simp only [scaleDownPeers, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupGrpId_scaleDownPeers_id (victimId newCookie : Nat) (l : List LatencyGrp) (h : NoDupGrpId l) : NoDupGrpId (scaleDownPeers victimId newCookie l) := by
  rw [NoDupGrpId_n_hh] at h ⊢; exact h.sublist (scaleDownPeers_grpId_s_hh victimId newCookie l)
theorem sumInflight_findGrp_fle  (k0 : Nat) (l0 : List LatencyGrp) (e0 : LatencyGrp) (h : findGrp k0 l0 = some e0) : e0.inflight ≤ sumInflight l0 := by
  induction l0 with
  | nil => simp [findGrp] at h
  | cons a0 t0 ih =>
    simp only [findGrp] at h; split at h
    · cases h; simp only [sumInflight]; omega
    · have := ih h; simp only [sumInflight]; omega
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
theorem NoDupGrpId_LatencyGrp_grpId_uq_hh (l : List LatencyGrp) (hn : NoDupGrpId l) (x y : LatencyGrp) (hx : x ∈ l) (hy : y ∈ l) (e : x.grpId = y.grpId) : x = y := by
  rw [NoDupGrpId_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updateGrp_yw (grpId0 : Nat) (f0 : LatencyGrp → LatencyGrp) (l : List LatencyGrp) (x : LatencyGrp) (h : x ∈ updateGrp grpId0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.grpId = grpId0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateGrp] at h
  | cons a0 t ih => simp only [updateGrp] at h; grind
theorem updateGrp_yz_hh (grpId0 : Nat) (f0 : LatencyGrp → LatencyGrp) (l : List LatencyGrp) (h : ∀ y ∈ l, y.grpId ≠ grpId0) : updateGrp grpId0 f0 l = l := by
  induction l with
  | nil => simp [updateGrp]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateGrp, *]
theorem updateGrp_grpId_yk_hh (grpId0 : Nat) (f0 : LatencyGrp → LatencyGrp) (l : List LatencyGrp) (hf : ∀ y, (f0 y).grpId = y.grpId) (hn : (l.map (·.grpId)).Nodup) (x : LatencyGrp) (h : x ∈ updateGrp grpId0 f0 l) : (x ∈ l ∧ x.grpId ≠ grpId0) ∨ ∃ y ∈ l, y.grpId = grpId0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateGrp] at h
  | cons a0 t ih => have hz := updateGrp_yz_hh grpId0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateGrp] at h; grind
theorem sumInflight_updateGrp_ym_hh  (grpId0 : Nat) (f0 : LatencyGrp → LatencyGrp) (l : List LatencyGrp) (e : LatencyGrp) (hn : (l.map (·.grpId)).Nodup) (hm : e ∈ l) (hk : e.grpId = grpId0) : sumInflight  (updateGrp grpId0 f0 l) + sumInflight  [e] = sumInflight  l + sumInflight  [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateGrp_yz_hh grpId0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateGrp, sumInflight, w, hk]; try omega
    · have := i g; have c : ¬ (a0.grpId = grpId0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateGrp, sumInflight, c] at *; omega
theorem sumInflight_updateGrp_NoDupGrpId_yp_hh  (grpId0 : Nat) (f0 : LatencyGrp → LatencyGrp) (l : List LatencyGrp) (e : LatencyGrp) (hn : NoDupGrpId l) (hm : e ∈ l) (hk : e.grpId = grpId0) : sumInflight  (updateGrp grpId0 f0 l) + sumInflight  [e] = sumInflight  l + sumInflight  [f0 e] := by
  rw [NoDupGrpId_n_hh] at hn; exact sumInflight_updateGrp_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumInflight_updateGrp_NoDupGrpId_yp_hh => sumInflight  (updateGrp grpId0 f0 l), e ∈ l
theorem updateGrp_findGrp_fs (grpId0 : Nat) (f0 : LatencyGrp → LatencyGrp) (l : List LatencyGrp) (hf : ∀ y, (f0 y).grpId = y.grpId) : findGrp grpId0 (updateGrp grpId0 f0 l) = (findGrp grpId0 l).map f0 := by
  induction l with
  | nil => simp [updateGrp, findGrp]
  | cons a0 t ih => by_cases c : a0.grpId = grpId0 <;> simp [updateGrp, findGrp, c, hf, ih]
theorem updateGrp_findGrp_fo (grpId0 : Nat) (f0 : LatencyGrp → LatencyGrp) (l : List LatencyGrp) (j : Nat) (hf : ∀ y, (f0 y).grpId = y.grpId) (hj : j ≠ grpId0) : findGrp j (updateGrp grpId0 f0 l) = findGrp j l := by
  induction l with
  | nil => simp [updateGrp, findGrp]
  | cons a0 t ih => by_cases c : a0.grpId = grpId0 <;> by_cases c2 : a0.grpId = j <;> first | (simp [updateGrp, findGrp, c, c2, hf, ih]; done) | (simp [updateGrp, findGrp, c, c2, hf, ih] <;> simp_all; done) | grind [updateGrp, findGrp]
theorem updateGrp_NoDupGrpId_yi_hh (grpId0 : Nat) (f0 : LatencyGrp → LatencyGrp) (l : List LatencyGrp) (y : LatencyGrp) (hn : NoDupGrpId l) (h : y ∈ l) : (y ∈ updateGrp grpId0 f0 l ∧ y.grpId ≠ grpId0) ∨ (f0 y ∈ updateGrp grpId0 f0 l ∧ y.grpId = grpId0) := by
  rw [NoDupGrpId_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateGrp_yz_hh grpId0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.grpId = grpId0
      · exact Or.inr ⟨by simp [updateGrp, c], c⟩
      · exact Or.inl ⟨by simp [updateGrp, c], c⟩
    · by_cases c : a0.grpId = grpId0
      · have e : y.grpId ≠ grpId0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateGrp, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateGrp, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateGrp, c, q.1], q.2⟩
grind_pattern updateGrp_NoDupGrpId_yi_hh => updateGrp grpId0 f0 l, y ∈ l
theorem updateGrp_NoDupGrpId_ye_hh (grpId0 : Nat) (f0 : LatencyGrp → LatencyGrp) (l : List LatencyGrp) (e x : LatencyGrp) (hf : ∀ y, (f0 y).grpId = y.grpId) (hn : NoDupGrpId l) (hm : e ∈ l) (hk : e.grpId = grpId0) (h : x ∈ updateGrp grpId0 f0 l) : (x ∈ l ∧ x.grpId ≠ grpId0) ∨ x = f0 e := by
  have q := hn; rw [NoDupGrpId_n_hh] at q
  rcases updateGrp_grpId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupGrpId_LatencyGrp_grpId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateGrp_NoDupGrpId_ye_hh => x ∈ updateGrp grpId0 f0 l, e ∈ l
theorem updateGrp_NoDupGrpId_yk (grpId0 : Nat) (f0 : LatencyGrp → LatencyGrp) (l : List LatencyGrp) (hf : ∀ y, (f0 y).grpId = y.grpId) (hn : NoDupGrpId l) (x : LatencyGrp) (h : x ∈ updateGrp grpId0 f0 l) : (x ∈ l ∧ x.grpId ≠ grpId0) ∨ ∃ y ∈ l, y.grpId = grpId0 ∧ x = f0 y := by
  rw [NoDupGrpId_n_hh] at hn; exact updateGrp_grpId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findGrp_pk_hh (grpId0 : Nat) (l : List LatencyGrp) (e : LatencyGrp) (h : findGrp grpId0 l = some e) : e ∈ l ∧ (e.grpId == grpId0) := by
  induction l generalizing e with
  | nil => simp [findGrp] at h
  | cons a0 t ih => first | grind [findGrp] | (simp only [findGrp] at h; (repeat' split at h) <;> grind)
grind_pattern findGrp_pk_hh => findGrp grpId0 l, some e
theorem findGrp_pk (grpId0 : Nat) (l : List LatencyGrp) (e : LatencyGrp) (h : findGrp grpId0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findGrp] at h
  | cons a0 t ih => first | grind [findGrp] | (simp only [findGrp] at h; (repeat' split at h) <;> grind)
theorem sumInflight_ml_hh  (l : List LatencyGrp) (e : LatencyGrp) (h : e ∈ l) : sumInflight  [e] ≤ sumInflight  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumInflight]; omega
                    · have := ih g; simp only [sumInflight] at *; omega
grind_pattern sumInflight_ml_hh => sumInflight  l, e ∈ l
theorem sumInflight_scaleDownPeers_lx_hh  (victimId0 newCookie0 : Nat) (l : List LatencyGrp) : sumInflight  (scaleDownPeers victimId0 newCookie0 l) ≤ sumInflight  l := by
  induction l with
  | nil => simp [scaleDownPeers, sumInflight]
  | cons a0 t ih => simp only [scaleDownPeers, sumInflight]; (repeat' split) <;> simp_all [sumInflight] <;> omega
grind_pattern sumInflight_scaleDownPeers_lx_hh => sumInflight  (scaleDownPeers victimId0 newCookie0 l)
theorem NoDupGrpId_pw_hh (l : List LatencyGrp) : NoDupGrpId l ↔ l.Pairwise (fun uu vv => uu.grpId ≠ vv.grpId) := by
  induction l with
  | nil => simp [NoDupGrpId]
  | cons a t ih => first | (simp only [NoDupGrpId, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupGrpId]
    | cons c u =>
      simp only [NoDupGrpId] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupGrpId_sl_hh (l m : List LatencyGrp) (h : m.Sublist l) (h2 : NoDupGrpId l) : NoDupGrpId m := by
  rw [NoDupGrpId_pw_hh] at *; exact h2.sublist h
theorem NoDupGrpId_tail_sq (l : List LatencyGrp) (h : NoDupGrpId l) : NoDupGrpId l.tail := NoDupGrpId_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupGrpId_dropLast_sq (l : List LatencyGrp) (h : NoDupGrpId l) : NoDupGrpId l.dropLast := NoDupGrpId_sl_hh _ _ (List.dropLast_sublist _) h
--auto
theorem sp (k c : Nat) (l : List LatencyGrp) (x : LatencyGrp) (h : x ∈ scaleDownPeers k c l) : ∃ y ∈ l, x.inflight = y.inflight ∧ x.scaleCookie = c ∧ (x.maxDepth = y.maxDepth ∨ x.maxDepth = max 1 (y.maxDepth / 2)) := by
  induction l with
  | nil => simp [scaleDownPeers] at h
  | cons a t ih =>
    simp only [scaleDownPeers, List.mem_cons] at h; rcases h with g | g
    · refine ⟨a, by simp, ?_⟩; split at g <;> subst g <;> simp
    · obtain ⟨y, h1, h2⟩ := ih g; exact ⟨y, by simp [h1], h2⟩
theorem sf (k c : Nat) (l : List LatencyGrp) (g : LatencyGrp) (h : findGrp k l = some g) : ∃ g', findGrp k (scaleDownPeers k c l) = some g' ∧ g'.maxDepth = g.maxDepth := by
  induction l with
  | nil => simp [findGrp] at h
  | cons a t ih =>
    by_cases e : a.grpId = k
    · simp [findGrp, e] at h; subst h; simp [scaleDownPeers, findGrp, e]
    · simp [findGrp, e] at h; simp [scaleDownPeers, findGrp, e]; exact ih h
--nohint sp
--nohint sf

set_option maxHeartbeats 0 in
theorem step_ok (s : IoLatState) (op : IoLatOp) (h : ValidIoLat s) : ValidIoLat (stepIoLat s op) := by
  simp only [ValidIoLat] at h
  cases op <;> (try simp only [stepIoLat]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidIoLat]); (repeat' apply And.intro)))
  · omega
  · grind [findGrp, NoDupGrpId, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_uniq, NoDupGrpId_append, NoDupGrpId_cat_grpId, findGrp_gs, findGrp_gn, NoDupGrpId_ap_id, findGrp_pk, NoDupGrpId_tail_sq, NoDupGrpId_dropLast_sq]
  · grind [findGrp, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_gs, findGrp_gn, findGrp_pk]
  · grind [findGrp, sumInflight, findGrp_mem, findGrp_none, findGrp_isNone, sumInflight_findGrp_le, sumInflight_append, findGrp_gs, findGrp_gn, sumInflight_app_add, sumInflight_findGrp_fle, findGrp_pk]
  · omega
  · grind [findGrp, updateGrp, NoDupGrpId, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_uniq, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_memk, updateGrp_length, NoDupGrpId_updateGrp, NoDupGrpId_append, NoDupGrpId_cat_grpId, findGrp_gs, findGrp_gn, NoDupGrpId_ap_id, NoDupGrpId_updateGrp_id, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_NoDupGrpId_yk, findGrp_pk, NoDupGrpId_tail_sq, NoDupGrpId_dropLast_sq]
  · grind [findGrp, updateGrp, findGrp_mem, findGrp_none, findGrp_isNone, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_length, findGrp_gs, findGrp_gn, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, findGrp_pk]
  · grind [findGrp, updateGrp, sumInflight, findGrp_mem, findGrp_none, findGrp_isNone, updateGrp_mem, updateGrp_same, updateGrp_other, sumInflight_updateGrp, sumInflight_findGrp_le, updateGrp_length, sumInflight_append, findGrp_gs, findGrp_gn, sumInflight_app_add, sumInflight_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, findGrp_pk]
  · omega
  · grind [findGrp, updateGrp, NoDupGrpId, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_uniq, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_memk, updateGrp_length, NoDupGrpId_updateGrp, NoDupGrpId_append, NoDupGrpId_cat_grpId, findGrp_gs, findGrp_gn, NoDupGrpId_ap_id, NoDupGrpId_updateGrp_id, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_NoDupGrpId_yk, findGrp_pk, NoDupGrpId_tail_sq, NoDupGrpId_dropLast_sq]
  · grind [findGrp, updateGrp, findGrp_mem, findGrp_none, findGrp_isNone, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_length, findGrp_gs, findGrp_gn, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, findGrp_pk]
  · grind [findGrp, updateGrp, sumInflight, findGrp_mem, findGrp_none, findGrp_isNone, updateGrp_mem, updateGrp_same, updateGrp_other, sumInflight_updateGrp, sumInflight_findGrp_le, updateGrp_length, sumInflight_append, findGrp_gs, findGrp_gn, sumInflight_app_add, sumInflight_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, findGrp_pk]
  · omega
  · grind [findGrp, scaleDownPeers, NoDupGrpId, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_uniq, NoDupGrpId_append, scaleDownPeers_len_le, scaleDownPeers_len_eq, scaleDownPeers_key, NoDupGrpId_scaleDownPeers_p, NoDupGrpId_cat_grpId, findGrp_gs, findGrp_gn, NoDupGrpId_ap_id, NoDupGrpId_scaleDownPeers_id, findGrp_pk, NoDupGrpId_tail_sq, NoDupGrpId_dropLast_sq]
  · intro x hx; obtain ⟨y, hy, a, b, c⟩ := sp _ _ _ _ hx; have q := h.2.2.1 y hy; have := h.1; rw [a, b]; rcases c with c | c <;> rw [c] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · grind [findGrp, scaleDownPeers, sumInflight, findGrp_mem, findGrp_none, findGrp_isNone, sumInflight_findGrp_le, sumInflight_append, scaleDownPeers_len_le, scaleDownPeers_len_eq, sumInflight_scaleDownPeers_eq, sumInflight_scaleDownPeers_le, scaleDownPeers_key, findGrp_gs, findGrp_gn, sumInflight_app_add, sumInflight_findGrp_fle, findGrp_pk]
  · omega
  · grind [findGrp, updateGrp, NoDupGrpId, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_uniq, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_memk, updateGrp_length, NoDupGrpId_updateGrp, NoDupGrpId_append, NoDupGrpId_cat_grpId, findGrp_gs, findGrp_gn, NoDupGrpId_ap_id, NoDupGrpId_updateGrp_id, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_NoDupGrpId_yk, findGrp_pk, NoDupGrpId_tail_sq, NoDupGrpId_dropLast_sq]
  · grind [findGrp, updateGrp, findGrp_mem, findGrp_none, findGrp_isNone, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_length, findGrp_gs, findGrp_gn, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, findGrp_pk]
  · grind [findGrp, updateGrp, sumInflight, findGrp_mem, findGrp_none, findGrp_isNone, updateGrp_mem, updateGrp_same, updateGrp_other, sumInflight_updateGrp, sumInflight_findGrp_le, updateGrp_length, sumInflight_append, findGrp_gs, findGrp_gn, sumInflight_app_add, sumInflight_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, findGrp_pk]
theorem run_ok (ops : List IoLatOp) : ∀ s, ValidIoLat s → ValidIoLat (runIoLat s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (baseDepth : Nat) : ValidIoLat (initIoLat baseDepth) := by
  first | (simp [ValidIoLat, initIoLat, findGrp, updateGrp, scaleDownPeers, sumInflight, NoDupGrpId, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_uniq, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_memk, sumInflight_updateGrp, sumInflight_findGrp_le, updateGrp_length, NoDupGrpId_updateGrp, sumInflight_append, NoDupGrpId_append, scaleDownPeers_len_le, scaleDownPeers_len_eq, sumInflight_scaleDownPeers_eq, sumInflight_scaleDownPeers_le, scaleDownPeers_key, NoDupGrpId_scaleDownPeers_p, NoDupGrpId_cat_grpId, findGrp_gs, findGrp_gn, sumInflight_app_add, NoDupGrpId_ap_id, NoDupGrpId_updateGrp_id, NoDupGrpId_scaleDownPeers_id, sumInflight_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_NoDupGrpId_yk, findGrp_pk, NoDupGrpId_tail_sq, NoDupGrpId_dropLast_sq]; done) | grind [ValidIoLat, initIoLat, findGrp, updateGrp, scaleDownPeers, sumInflight, NoDupGrpId, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_uniq, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_memk, sumInflight_updateGrp, sumInflight_findGrp_le, updateGrp_length, NoDupGrpId_updateGrp, sumInflight_append, NoDupGrpId_append, scaleDownPeers_len_le, scaleDownPeers_len_eq, sumInflight_scaleDownPeers_eq, sumInflight_scaleDownPeers_le, scaleDownPeers_key, NoDupGrpId_scaleDownPeers_p, NoDupGrpId_cat_grpId, findGrp_gs, findGrp_gn, sumInflight_app_add, NoDupGrpId_ap_id, NoDupGrpId_updateGrp_id, NoDupGrpId_scaleDownPeers_id, sumInflight_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_NoDupGrpId_yk, findGrp_pk, NoDupGrpId_tail_sq, NoDupGrpId_dropLast_sq] | (simp [ValidIoLat, initIoLat, findGrp, updateGrp, scaleDownPeers, sumInflight, NoDupGrpId, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_uniq, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_memk, sumInflight_updateGrp, sumInflight_findGrp_le, updateGrp_length, NoDupGrpId_updateGrp, sumInflight_append, NoDupGrpId_append, scaleDownPeers_len_le, scaleDownPeers_len_eq, sumInflight_scaleDownPeers_eq, sumInflight_scaleDownPeers_le, scaleDownPeers_key, NoDupGrpId_scaleDownPeers_p, NoDupGrpId_cat_grpId, findGrp_gs, findGrp_gn, sumInflight_app_add, NoDupGrpId_ap_id, NoDupGrpId_updateGrp_id, NoDupGrpId_scaleDownPeers_id, sumInflight_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_NoDupGrpId_yk, findGrp_pk, NoDupGrpId_tail_sq, NoDupGrpId_dropLast_sq]; omega)
theorem reach_ok (baseDepth : Nat) (ops : List IoLatOp) : ValidIoLat (runIoLat (initIoLat baseDepth) ops) := run_ok ops _ (init_ok baseDepth)
grind_pattern reach_ok => runIoLat (initIoLat baseDepth) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidIoLat, initIoLat, findGrp, updateGrp, scaleDownPeers, sumInflight, NoDupGrpId, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_uniq, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_memk, sumInflight_updateGrp, sumInflight_findGrp_le, updateGrp_length, NoDupGrpId_updateGrp, sumInflight_append, NoDupGrpId_append, scaleDownPeers_len_le, scaleDownPeers_len_eq, sumInflight_scaleDownPeers_eq, sumInflight_scaleDownPeers_le, scaleDownPeers_key, NoDupGrpId_scaleDownPeers_p, NoDupGrpId_cat_grpId, findGrp_gs, findGrp_gn, sumInflight_app_add, NoDupGrpId_ap_id, NoDupGrpId_updateGrp_id, NoDupGrpId_scaleDownPeers_id, sumInflight_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_NoDupGrpId_yk, findGrp_pk, NoDupGrpId_tail_sq, NoDupGrpId_dropLast_sq]; done) | grind [ValidIoLat, initIoLat, findGrp, updateGrp, scaleDownPeers, sumInflight, NoDupGrpId, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_uniq, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_memk, sumInflight_updateGrp, sumInflight_findGrp_le, updateGrp_length, NoDupGrpId_updateGrp, sumInflight_append, NoDupGrpId_append, scaleDownPeers_len_le, scaleDownPeers_len_eq, sumInflight_scaleDownPeers_eq, sumInflight_scaleDownPeers_le, scaleDownPeers_key, NoDupGrpId_scaleDownPeers_p, NoDupGrpId_cat_grpId, findGrp_gs, findGrp_gn, sumInflight_app_add, NoDupGrpId_ap_id, NoDupGrpId_updateGrp_id, NoDupGrpId_scaleDownPeers_id, sumInflight_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_NoDupGrpId_yk, findGrp_pk, NoDupGrpId_tail_sq, NoDupGrpId_dropLast_sq] | (simp [ValidIoLat, initIoLat, findGrp, updateGrp, scaleDownPeers, sumInflight, NoDupGrpId, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_uniq, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_memk, sumInflight_updateGrp, sumInflight_findGrp_le, updateGrp_length, NoDupGrpId_updateGrp, sumInflight_append, NoDupGrpId_append, scaleDownPeers_len_le, scaleDownPeers_len_eq, sumInflight_scaleDownPeers_eq, sumInflight_scaleDownPeers_le, scaleDownPeers_key, NoDupGrpId_scaleDownPeers_p, NoDupGrpId_cat_grpId, findGrp_gs, findGrp_gn, sumInflight_app_add, NoDupGrpId_ap_id, NoDupGrpId_updateGrp_id, NoDupGrpId_scaleDownPeers_id, sumInflight_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_NoDupGrpId_yk, findGrp_pk, NoDupGrpId_tail_sq, NoDupGrpId_dropLast_sq]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIoLat]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findGrp, updateGrp, scaleDownPeers, sumInflight, NoDupGrpId, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_uniq, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_memk, sumInflight_updateGrp, sumInflight_findGrp_le, updateGrp_length, NoDupGrpId_updateGrp, sumInflight_append, NoDupGrpId_append, scaleDownPeers_len_le, scaleDownPeers_len_eq, sumInflight_scaleDownPeers_eq, sumInflight_scaleDownPeers_le, scaleDownPeers_key, NoDupGrpId_scaleDownPeers_p, NoDupGrpId_cat_grpId, findGrp_gs, findGrp_gn, sumInflight_app_add, NoDupGrpId_ap_id, NoDupGrpId_updateGrp_id, NoDupGrpId_scaleDownPeers_id, sumInflight_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_NoDupGrpId_yk, findGrp_pk, NoDupGrpId_tail_sq, NoDupGrpId_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIoLat]) <;> (repeat' split) <;> first | rfl | grind [findGrp, updateGrp, scaleDownPeers, sumInflight, NoDupGrpId, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_uniq, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_memk, sumInflight_updateGrp, sumInflight_findGrp_le, updateGrp_length, NoDupGrpId_updateGrp, sumInflight_append, NoDupGrpId_append, scaleDownPeers_len_le, scaleDownPeers_len_eq, sumInflight_scaleDownPeers_eq, sumInflight_scaleDownPeers_le, scaleDownPeers_key, NoDupGrpId_scaleDownPeers_p, NoDupGrpId_cat_grpId, findGrp_gs, findGrp_gn, sumInflight_app_add, NoDupGrpId_ap_id, NoDupGrpId_updateGrp_id, NoDupGrpId_scaleDownPeers_id, sumInflight_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_NoDupGrpId_yk, findGrp_pk, NoDupGrpId_tail_sq, NoDupGrpId_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIoLat]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findGrp, updateGrp, scaleDownPeers, sumInflight, NoDupGrpId, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_uniq, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_memk, sumInflight_updateGrp, sumInflight_findGrp_le, updateGrp_length, NoDupGrpId_updateGrp, sumInflight_append, NoDupGrpId_append, scaleDownPeers_len_le, scaleDownPeers_len_eq, sumInflight_scaleDownPeers_eq, sumInflight_scaleDownPeers_le, scaleDownPeers_key, NoDupGrpId_scaleDownPeers_p, NoDupGrpId_cat_grpId, findGrp_gs, findGrp_gn, sumInflight_app_add, NoDupGrpId_ap_id, NoDupGrpId_updateGrp_id, NoDupGrpId_scaleDownPeers_id, sumInflight_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_NoDupGrpId_yk, findGrp_pk, NoDupGrpId_tail_sq, NoDupGrpId_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIoLat]) <;> (repeat' split) <;> first | rfl | grind [findGrp, updateGrp, scaleDownPeers, sumInflight, NoDupGrpId, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_uniq, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_memk, sumInflight_updateGrp, sumInflight_findGrp_le, updateGrp_length, NoDupGrpId_updateGrp, sumInflight_append, NoDupGrpId_append, scaleDownPeers_len_le, scaleDownPeers_len_eq, sumInflight_scaleDownPeers_eq, sumInflight_scaleDownPeers_le, scaleDownPeers_key, NoDupGrpId_scaleDownPeers_p, NoDupGrpId_cat_grpId, findGrp_gs, findGrp_gn, sumInflight_app_add, NoDupGrpId_ap_id, NoDupGrpId_updateGrp_id, NoDupGrpId_scaleDownPeers_id, sumInflight_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_NoDupGrpId_yk, findGrp_pk, NoDupGrpId_tail_sq, NoDupGrpId_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIoLat]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findGrp, updateGrp, scaleDownPeers, sumInflight, NoDupGrpId, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_uniq, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_memk, sumInflight_updateGrp, sumInflight_findGrp_le, updateGrp_length, NoDupGrpId_updateGrp, sumInflight_append, NoDupGrpId_append, scaleDownPeers_len_le, scaleDownPeers_len_eq, sumInflight_scaleDownPeers_eq, sumInflight_scaleDownPeers_le, scaleDownPeers_key, NoDupGrpId_scaleDownPeers_p, NoDupGrpId_cat_grpId, findGrp_gs, findGrp_gn, sumInflight_app_add, NoDupGrpId_ap_id, NoDupGrpId_updateGrp_id, NoDupGrpId_scaleDownPeers_id, sumInflight_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_NoDupGrpId_yk, findGrp_pk, NoDupGrpId_tail_sq, NoDupGrpId_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIoLat]) <;> (repeat' split) <;> first | rfl | grind [findGrp, updateGrp, scaleDownPeers, sumInflight, NoDupGrpId, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_uniq, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_memk, sumInflight_updateGrp, sumInflight_findGrp_le, updateGrp_length, NoDupGrpId_updateGrp, sumInflight_append, NoDupGrpId_append, scaleDownPeers_len_le, scaleDownPeers_len_eq, sumInflight_scaleDownPeers_eq, sumInflight_scaleDownPeers_le, scaleDownPeers_key, NoDupGrpId_scaleDownPeers_p, NoDupGrpId_cat_grpId, findGrp_gs, findGrp_gn, sumInflight_app_add, NoDupGrpId_ap_id, NoDupGrpId_updateGrp_id, NoDupGrpId_scaleDownPeers_id, sumInflight_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_NoDupGrpId_yk, findGrp_pk, NoDupGrpId_tail_sq, NoDupGrpId_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIoLat]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findGrp, updateGrp, scaleDownPeers, sumInflight, NoDupGrpId, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_uniq, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_memk, sumInflight_updateGrp, sumInflight_findGrp_le, updateGrp_length, NoDupGrpId_updateGrp, sumInflight_append, NoDupGrpId_append, scaleDownPeers_len_le, scaleDownPeers_len_eq, sumInflight_scaleDownPeers_eq, sumInflight_scaleDownPeers_le, scaleDownPeers_key, NoDupGrpId_scaleDownPeers_p, NoDupGrpId_cat_grpId, findGrp_gs, findGrp_gn, sumInflight_app_add, NoDupGrpId_ap_id, NoDupGrpId_updateGrp_id, NoDupGrpId_scaleDownPeers_id, sumInflight_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_NoDupGrpId_yk, findGrp_pk, NoDupGrpId_tail_sq, NoDupGrpId_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIoLat]) <;> (repeat' split) <;> first | rfl | grind [findGrp, updateGrp, scaleDownPeers, sumInflight, NoDupGrpId, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_uniq, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_memk, sumInflight_updateGrp, sumInflight_findGrp_le, updateGrp_length, NoDupGrpId_updateGrp, sumInflight_append, NoDupGrpId_append, scaleDownPeers_len_le, scaleDownPeers_len_eq, sumInflight_scaleDownPeers_eq, sumInflight_scaleDownPeers_le, scaleDownPeers_key, NoDupGrpId_scaleDownPeers_p, NoDupGrpId_cat_grpId, findGrp_gs, findGrp_gn, sumInflight_app_add, NoDupGrpId_ap_id, NoDupGrpId_updateGrp_id, NoDupGrpId_scaleDownPeers_id, sumInflight_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_NoDupGrpId_yk, findGrp_pk, NoDupGrpId_tail_sq, NoDupGrpId_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIoLat]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findGrp, updateGrp, scaleDownPeers, sumInflight, NoDupGrpId, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_uniq, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_memk, sumInflight_updateGrp, sumInflight_findGrp_le, updateGrp_length, NoDupGrpId_updateGrp, sumInflight_append, NoDupGrpId_append, scaleDownPeers_len_le, scaleDownPeers_len_eq, sumInflight_scaleDownPeers_eq, sumInflight_scaleDownPeers_le, scaleDownPeers_key, NoDupGrpId_scaleDownPeers_p, NoDupGrpId_cat_grpId, findGrp_gs, findGrp_gn, sumInflight_app_add, NoDupGrpId_ap_id, NoDupGrpId_updateGrp_id, NoDupGrpId_scaleDownPeers_id, sumInflight_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_NoDupGrpId_yk, findGrp_pk, NoDupGrpId_tail_sq, NoDupGrpId_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIoLat]) <;> (repeat' split) <;> first | rfl | grind [findGrp, updateGrp, scaleDownPeers, sumInflight, NoDupGrpId, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_uniq, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_memk, sumInflight_updateGrp, sumInflight_findGrp_le, updateGrp_length, NoDupGrpId_updateGrp, sumInflight_append, NoDupGrpId_append, scaleDownPeers_len_le, scaleDownPeers_len_eq, sumInflight_scaleDownPeers_eq, sumInflight_scaleDownPeers_le, scaleDownPeers_key, NoDupGrpId_scaleDownPeers_p, NoDupGrpId_cat_grpId, findGrp_gs, findGrp_gn, sumInflight_app_add, NoDupGrpId_ap_id, NoDupGrpId_updateGrp_id, NoDupGrpId_scaleDownPeers_id, sumInflight_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_NoDupGrpId_yk, findGrp_pk, NoDupGrpId_tail_sq, NoDupGrpId_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIoLat]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findGrp, updateGrp, scaleDownPeers, sumInflight, NoDupGrpId, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_uniq, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_memk, sumInflight_updateGrp, sumInflight_findGrp_le, updateGrp_length, NoDupGrpId_updateGrp, sumInflight_append, NoDupGrpId_append, scaleDownPeers_len_le, scaleDownPeers_len_eq, sumInflight_scaleDownPeers_eq, sumInflight_scaleDownPeers_le, scaleDownPeers_key, NoDupGrpId_scaleDownPeers_p, NoDupGrpId_cat_grpId, findGrp_gs, findGrp_gn, sumInflight_app_add, NoDupGrpId_ap_id, NoDupGrpId_updateGrp_id, NoDupGrpId_scaleDownPeers_id, sumInflight_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_NoDupGrpId_yk, findGrp_pk, NoDupGrpId_tail_sq, NoDupGrpId_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIoLat]) <;> (repeat' split) <;> first | rfl | grind [findGrp, updateGrp, scaleDownPeers, sumInflight, NoDupGrpId, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_uniq, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_memk, sumInflight_updateGrp, sumInflight_findGrp_le, updateGrp_length, NoDupGrpId_updateGrp, sumInflight_append, NoDupGrpId_append, scaleDownPeers_len_le, scaleDownPeers_len_eq, sumInflight_scaleDownPeers_eq, sumInflight_scaleDownPeers_le, scaleDownPeers_key, NoDupGrpId_scaleDownPeers_p, NoDupGrpId_cat_grpId, findGrp_gs, findGrp_gn, sumInflight_app_add, NoDupGrpId_ap_id, NoDupGrpId_updateGrp_id, NoDupGrpId_scaleDownPeers_id, sumInflight_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_NoDupGrpId_yk, findGrp_pk, NoDupGrpId_tail_sq, NoDupGrpId_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIoLat]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findGrp, updateGrp, scaleDownPeers, sumInflight, NoDupGrpId, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_uniq, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_memk, sumInflight_updateGrp, sumInflight_findGrp_le, updateGrp_length, NoDupGrpId_updateGrp, sumInflight_append, NoDupGrpId_append, scaleDownPeers_len_le, scaleDownPeers_len_eq, sumInflight_scaleDownPeers_eq, sumInflight_scaleDownPeers_le, scaleDownPeers_key, NoDupGrpId_scaleDownPeers_p, NoDupGrpId_cat_grpId, findGrp_gs, findGrp_gn, sumInflight_app_add, NoDupGrpId_ap_id, NoDupGrpId_updateGrp_id, NoDupGrpId_scaleDownPeers_id, sumInflight_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_NoDupGrpId_yk, findGrp_pk, NoDupGrpId_tail_sq, NoDupGrpId_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIoLat]) <;> (repeat' split) <;> first | rfl | grind [findGrp, updateGrp, scaleDownPeers, sumInflight, NoDupGrpId, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_uniq, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_memk, sumInflight_updateGrp, sumInflight_findGrp_le, updateGrp_length, NoDupGrpId_updateGrp, sumInflight_append, NoDupGrpId_append, scaleDownPeers_len_le, scaleDownPeers_len_eq, sumInflight_scaleDownPeers_eq, sumInflight_scaleDownPeers_le, scaleDownPeers_key, NoDupGrpId_scaleDownPeers_p, NoDupGrpId_cat_grpId, findGrp_gs, findGrp_gn, sumInflight_app_add, NoDupGrpId_ap_id, NoDupGrpId_updateGrp_id, NoDupGrpId_scaleDownPeers_id, sumInflight_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_NoDupGrpId_yk, findGrp_pk, NoDupGrpId_tail_sq, NoDupGrpId_dropLast_sq]))
  · have q := ‹findGrp _ _ = some _›
    show ∃ g', findGrp _ (stepIoLat _ _).groups = some g' ∧ _
    simp only [stepIoLat, q]; split
    · exact sf _ _ _ _ q
    · exact ⟨_, q, rfl⟩
  · grind [ValidIoLat, stepIoLat, findGrp, updateGrp, scaleDownPeers, sumInflight, NoDupGrpId, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_uniq, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_memk, sumInflight_updateGrp, sumInflight_findGrp_le, updateGrp_length, NoDupGrpId_updateGrp, sumInflight_append, NoDupGrpId_append, scaleDownPeers_len_le, scaleDownPeers_len_eq, sumInflight_scaleDownPeers_eq, sumInflight_scaleDownPeers_le, scaleDownPeers_key, NoDupGrpId_scaleDownPeers_p, NoDupGrpId_cat_grpId, findGrp_gs, findGrp_gn, sumInflight_app_add, NoDupGrpId_ap_id, NoDupGrpId_updateGrp_id, NoDupGrpId_scaleDownPeers_id, sumInflight_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_NoDupGrpId_yk, findGrp_pk, NoDupGrpId_tail_sq, NoDupGrpId_dropLast_sq]
  · grind [ValidIoLat, stepIoLat, findGrp, updateGrp, scaleDownPeers, sumInflight, NoDupGrpId, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_uniq, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_memk, sumInflight_updateGrp, sumInflight_findGrp_le, updateGrp_length, NoDupGrpId_updateGrp, sumInflight_append, NoDupGrpId_append, scaleDownPeers_len_le, scaleDownPeers_len_eq, sumInflight_scaleDownPeers_eq, sumInflight_scaleDownPeers_le, scaleDownPeers_key, NoDupGrpId_scaleDownPeers_p, NoDupGrpId_cat_grpId, findGrp_gs, findGrp_gn, sumInflight_app_add, NoDupGrpId_ap_id, NoDupGrpId_updateGrp_id, NoDupGrpId_scaleDownPeers_id, sumInflight_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_NoDupGrpId_yk, findGrp_pk, NoDupGrpId_tail_sq, NoDupGrpId_dropLast_sq]
  · grind [ValidIoLat, stepIoLat, findGrp, updateGrp, scaleDownPeers, sumInflight, NoDupGrpId, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_uniq, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_memk, sumInflight_updateGrp, sumInflight_findGrp_le, updateGrp_length, NoDupGrpId_updateGrp, sumInflight_append, NoDupGrpId_append, scaleDownPeers_len_le, scaleDownPeers_len_eq, sumInflight_scaleDownPeers_eq, sumInflight_scaleDownPeers_le, scaleDownPeers_key, NoDupGrpId_scaleDownPeers_p, NoDupGrpId_cat_grpId, findGrp_gs, findGrp_gn, sumInflight_app_add, NoDupGrpId_ap_id, NoDupGrpId_updateGrp_id, NoDupGrpId_scaleDownPeers_id, sumInflight_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_NoDupGrpId_yk, findGrp_pk, NoDupGrpId_tail_sq, NoDupGrpId_dropLast_sq]
  · (simp_all [findGrp, updateGrp, scaleDownPeers, sumInflight, NoDupGrpId, initIoLat, stepIoLat, runIoLat, ValidIoLat, ioLatWitnessTrace, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_uniq, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_memk, sumInflight_updateGrp, sumInflight_findGrp_le, updateGrp_length, NoDupGrpId_updateGrp, sumInflight_append, NoDupGrpId_append, scaleDownPeers_len_le, scaleDownPeers_len_eq, sumInflight_scaleDownPeers_eq, sumInflight_scaleDownPeers_le, scaleDownPeers_key, NoDupGrpId_scaleDownPeers_p, NoDupGrpId_cat_grpId, findGrp_gs, findGrp_gn, sumInflight_app_add, NoDupGrpId_ap_id, NoDupGrpId_updateGrp_id, NoDupGrpId_scaleDownPeers_id, sumInflight_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_NoDupGrpId_yk, findGrp_pk, NoDupGrpId_tail_sq, NoDupGrpId_dropLast_sq]; done)
  · (simp_all [findGrp, updateGrp, scaleDownPeers, sumInflight, NoDupGrpId, initIoLat, stepIoLat, runIoLat, ValidIoLat, ioLatWitnessTrace, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_uniq, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_memk, sumInflight_updateGrp, sumInflight_findGrp_le, updateGrp_length, NoDupGrpId_updateGrp, sumInflight_append, NoDupGrpId_append, scaleDownPeers_len_le, scaleDownPeers_len_eq, sumInflight_scaleDownPeers_eq, sumInflight_scaleDownPeers_le, scaleDownPeers_key, NoDupGrpId_scaleDownPeers_p, NoDupGrpId_cat_grpId, findGrp_gs, findGrp_gn, sumInflight_app_add, NoDupGrpId_ap_id, NoDupGrpId_updateGrp_id, NoDupGrpId_scaleDownPeers_id, sumInflight_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_NoDupGrpId_yk, findGrp_pk, NoDupGrpId_tail_sq, NoDupGrpId_dropLast_sq]; done)
  · (simp_all [findGrp, updateGrp, scaleDownPeers, sumInflight, NoDupGrpId, initIoLat, stepIoLat, runIoLat, ValidIoLat, ioLatWitnessTrace, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_uniq, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_memk, sumInflight_updateGrp, sumInflight_findGrp_le, updateGrp_length, NoDupGrpId_updateGrp, sumInflight_append, NoDupGrpId_append, scaleDownPeers_len_le, scaleDownPeers_len_eq, sumInflight_scaleDownPeers_eq, sumInflight_scaleDownPeers_le, scaleDownPeers_key, NoDupGrpId_scaleDownPeers_p, NoDupGrpId_cat_grpId, findGrp_gs, findGrp_gn, sumInflight_app_add, NoDupGrpId_ap_id, NoDupGrpId_updateGrp_id, NoDupGrpId_scaleDownPeers_id, sumInflight_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_NoDupGrpId_yk, findGrp_pk, NoDupGrpId_tail_sq, NoDupGrpId_dropLast_sq]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
