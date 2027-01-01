/-
  AutoPrize (autoprize.org), problem linux-iouring-cmd-multishot-cqe-more-term
  Accepted 2026-12-31, proof id 61227, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getCmd_mem (k : Nat) (l : List CmdReq) (e : CmdReq) (h : getCmd k l = some e) : e ∈ l ∧ e.reqId = k := by
  induction l <;> first | grind [getCmd] | grind (splits := 20) [getCmd, Option.isSome]
theorem getCmd_none (k : Nat) (l : List CmdReq) (h : getCmd k l = none) : ∀ e ∈ l, e.reqId ≠ k := by
  induction l <;> first | grind [getCmd] | grind (splits := 20) [getCmd, Option.isSome]
theorem getCmd_isNone (k : Nat) (l : List CmdReq) (h : (getCmd k l).isSome = false) : getCmd k l = none := by
  induction l <;> first | grind [getCmd, Option.isSome] | grind (splits := 20) [getCmd, Option.isSome, Option.isSome]
theorem updateCmd_mem (k : Nat) (fn : CmdReq → CmdReq) (l : List CmdReq) (x : CmdReq) (h : x ∈ updateCmd k fn l) : x ∈ l ∨ ∃ e, getCmd k l = some e ∧ x = fn e := by
  induction l <;> first | grind [getCmd, updateCmd] | grind (splits := 20) [getCmd, updateCmd, Option.isSome]
theorem updateCmd_same (k : Nat) (fn : CmdReq → CmdReq) (l : List CmdReq) (hf : ∀ e, (fn e).reqId = e.reqId) : getCmd k (updateCmd k fn l) = (getCmd k l).map fn := by
  induction l <;> first | grind [getCmd, updateCmd] | grind (splits := 20) [getCmd, updateCmd, Option.isSome]
theorem updateCmd_other (k j : Nat) (fn : CmdReq → CmdReq) (l : List CmdReq) (hf : ∀ e, (fn e).reqId = e.reqId) (h : j ≠ k) : getCmd j (updateCmd k fn l) = getCmd j l := by
  induction l <;> first | grind [getCmd, updateCmd] | grind (splits := 20) [getCmd, updateCmd, Option.isSome]
theorem sumReqMore_updateCmd (k : Nat) (fn : CmdReq → CmdReq) (l : List CmdReq) (e : CmdReq) (h : getCmd k l = some e) : sumReqMore (updateCmd k fn l) + (e.moreCqeCount) = sumReqMore l + ((fn e).moreCqeCount) := by
  induction l <;> first | grind [getCmd, updateCmd, sumReqMore] | grind (splits := 20) [getCmd, updateCmd, sumReqMore, Option.isSome]
theorem sumReqFinal_updateCmd (k : Nat) (fn : CmdReq → CmdReq) (l : List CmdReq) (e : CmdReq) (h : getCmd k l = some e) : sumReqFinal (updateCmd k fn l) + (e.finalCqeCount) = sumReqFinal l + ((fn e).finalCqeCount) := by
  induction l <;> first | grind [getCmd, updateCmd, sumReqFinal] | grind (splits := 20) [getCmd, updateCmd, sumReqFinal, Option.isSome]
theorem sumReqMore_getCmd_le (k : Nat) (l : List CmdReq) (e : CmdReq) (h : getCmd k l = some e) : (e.moreCqeCount) ≤ sumReqMore l := by
  induction l <;> first | grind [getCmd, sumReqMore] | grind (splits := 20) [getCmd, sumReqMore, Option.isSome]
theorem sumReqFinal_getCmd_le (k : Nat) (l : List CmdReq) (e : CmdReq) (h : getCmd k l = some e) : (e.finalCqeCount) ≤ sumReqFinal l := by
  induction l <;> first | grind [getCmd, sumReqFinal] | grind (splits := 20) [getCmd, sumReqFinal, Option.isSome]
theorem updateCmd_length (k : Nat) (fn : CmdReq → CmdReq) (l : List CmdReq) : (updateCmd k fn l).length = l.length := by
  induction l <;> first | grind [updateCmd] | grind (splits := 20) [updateCmd, Option.isSome]
theorem countMoreCqes_append (l m : List CqeEntry) : countMoreCqes (l ++ m) = countMoreCqes l + countMoreCqes m := by
  induction l <;> first | grind [countMoreCqes] | grind (splits := 20) [countMoreCqes, Option.isSome]
theorem countFinalCqes_append (l m : List CqeEntry) : countFinalCqes (l ++ m) = countFinalCqes l + countFinalCqes m := by
  induction l <;> first | grind [countFinalCqes] | grind (splits := 20) [countFinalCqes, Option.isSome]
theorem sumReqMore_append (l m : List CmdReq) : sumReqMore (l ++ m) = sumReqMore l + sumReqMore m := by
  induction l <;> first | grind [sumReqMore] | grind (splits := 20) [sumReqMore, Option.isSome]
theorem sumReqFinal_append (l m : List CmdReq) : sumReqFinal (l ++ m) = sumReqFinal l + sumReqFinal m := by
  induction l <;> first | grind [sumReqFinal] | grind (splits := 20) [sumReqFinal, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getCmd_gs (rid : Nat) (l : List CmdReq) (x : CmdReq) (h : getCmd rid l = some x) : x ∈ l ∧ (x.reqId == rid) := by
  induction l <;> first | grind [getCmd] | grind (splits := 20) [getCmd, Option.isSome]
theorem getCmd_gn (rid : Nat) (l : List CmdReq) (h : getCmd rid l = none) : ∀ x ∈ l, ¬(x.reqId == rid) := by
  induction l <;> first | grind [getCmd] | grind (splits := 20) [getCmd, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem countMoreCqes_app_add  (l m : List CqeEntry) : countMoreCqes  (l ++ m) = countMoreCqes  l + countMoreCqes  m := by
  induction l <;> first | grind [countMoreCqes] | grind (splits := 20) [countMoreCqes, Option.isSome]
theorem countFinalCqes_app_add  (l m : List CqeEntry) : countFinalCqes  (l ++ m) = countFinalCqes  l + countFinalCqes  m := by
  induction l <;> first | grind [countFinalCqes] | grind (splits := 20) [countFinalCqes, Option.isSome]
theorem sumReqMore_app_add  (l m : List CmdReq) : sumReqMore  (l ++ m) = sumReqMore  l + sumReqMore  m := by
  induction l <;> first | grind [sumReqMore] | grind (splits := 20) [sumReqMore, Option.isSome]
theorem sumReqFinal_app_add  (l m : List CmdReq) : sumReqFinal  (l ++ m) = sumReqFinal  l + sumReqFinal  m := by
  induction l <;> first | grind [sumReqFinal] | grind (splits := 20) [sumReqFinal, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_reqId_ap_id (a : CmdReq) (l : List CmdReq) (h : NoDupNat (l.map (·.reqId))) (h2 : ∀ x ∈ l, x.reqId ≠ a.reqId) : NoDupNat ((l ++ [a]).map (·.reqId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateCmd_reqId_s_hh (rid : Nat) (f : CmdReq → CmdReq) (l : List CmdReq) (hf_f : ∀ x, (f x).reqId = x.reqId) : ((updateCmd rid f l).map (·.reqId)).Sublist (l.map (·.reqId)) := by
  induction l with
  | nil => simp [updateCmd]
  | cons a0 t ih =>
    simp only [updateCmd, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_reqId_updateCmd_id (rid : Nat) (f : CmdReq → CmdReq) (l : List CmdReq) (hf_f : ∀ x, (f x).reqId = x.reqId) (h : NoDupNat (l.map (·.reqId))) : NoDupNat ((updateCmd rid f l).map (·.reqId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateCmd_reqId_s_hh rid f l hf_f)
theorem sumReqMore_getCmd_fle  (k0 : Nat) (l0 : List CmdReq) (e0 : CmdReq) (h : getCmd k0 l0 = some e0) : e0.moreCqeCount ≤ sumReqMore l0 := by
  induction l0 with
  | nil => simp [getCmd] at h
  | cons a0 t0 ih =>
    simp only [getCmd] at h; split at h
    · cases h; simp only [sumReqMore]; omega
    · have := ih h; simp only [sumReqMore]; omega
theorem sumReqFinal_getCmd_fle  (k0 : Nat) (l0 : List CmdReq) (e0 : CmdReq) (h : getCmd k0 l0 = some e0) : e0.finalCqeCount ≤ sumReqFinal l0 := by
  induction l0 with
  | nil => simp [getCmd] at h
  | cons a0 t0 ih =>
    simp only [getCmd] at h; split at h
    · cases h; simp only [sumReqFinal]; omega
    · have := ih h; simp only [sumReqFinal]; omega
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
theorem NoDupNat_CmdReq_reqId_uq_hh (l : List CmdReq) (hn : NoDupNat (l.map (·.reqId))) (x y : CmdReq) (hx : x ∈ l) (hy : y ∈ l) (e : x.reqId = y.reqId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_CmdReq_reqId_ax_hh (l : List CmdReq) (a : CmdReq) (hn : NoDupNat (l.map (·.reqId))) (h : ∀ y ∈ l, y.reqId ≠ a.reqId) : NoDupNat ((l ++ [a]).map (·.reqId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_CqeEntry_reqId_uq_hh (l : List CqeEntry) (hn : NoDupNat (l.map (·.reqId))) (x y : CqeEntry) (hx : x ∈ l) (hy : y ∈ l) (e : x.reqId = y.reqId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_CqeEntry_reqId_ax_hh (l : List CqeEntry) (a : CqeEntry) (hn : NoDupNat (l.map (·.reqId))) (h : ∀ y ∈ l, y.reqId ≠ a.reqId) : NoDupNat ((l ++ [a]).map (·.reqId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updateCmd_yw (rid0 : Nat) (f0 : CmdReq → CmdReq) (l : List CmdReq) (x : CmdReq) (h : x ∈ updateCmd rid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.reqId = rid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateCmd] at h
  | cons a0 t ih => simp only [updateCmd] at h; grind
theorem updateCmd_yz_hh (rid0 : Nat) (f0 : CmdReq → CmdReq) (l : List CmdReq) (h : ∀ y ∈ l, y.reqId ≠ rid0) : updateCmd rid0 f0 l = l := by
  induction l with
  | nil => simp [updateCmd]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateCmd, *]
theorem updateCmd_reqId_yk_hh (rid0 : Nat) (f0 : CmdReq → CmdReq) (l : List CmdReq) (hf : ∀ y, (f0 y).reqId = y.reqId) (hn : (l.map (·.reqId)).Nodup) (x : CmdReq) (h : x ∈ updateCmd rid0 f0 l) : (x ∈ l ∧ x.reqId ≠ rid0) ∨ ∃ y ∈ l, y.reqId = rid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateCmd] at h
  | cons a0 t ih => have hz := updateCmd_yz_hh rid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateCmd] at h; grind
theorem sumReqMore_updateCmd_ym_hh  (rid0 : Nat) (f0 : CmdReq → CmdReq) (l : List CmdReq) (e : CmdReq) (hn : (l.map (·.reqId)).Nodup) (hm : e ∈ l) (hk : e.reqId = rid0) : sumReqMore  (updateCmd rid0 f0 l) + sumReqMore  [e] = sumReqMore  l + sumReqMore  [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateCmd_yz_hh rid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateCmd, sumReqMore, w, hk]; try omega
    · have := i g; have c : ¬ (a0.reqId = rid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateCmd, sumReqMore, c] at *; omega
theorem sumReqMore_updateCmd_NoDupNat_yp_hh  (rid0 : Nat) (f0 : CmdReq → CmdReq) (l : List CmdReq) (e : CmdReq) (hn : NoDupNat (l.map (·.reqId))) (hm : e ∈ l) (hk : e.reqId = rid0) : sumReqMore  (updateCmd rid0 f0 l) + sumReqMore  [e] = sumReqMore  l + sumReqMore  [f0 e] := by
  rw [NoDupNat_n_hh] at hn; exact sumReqMore_updateCmd_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumReqMore_updateCmd_NoDupNat_yp_hh => sumReqMore  (updateCmd rid0 f0 l), e ∈ l
theorem sumReqFinal_updateCmd_ym_hh  (rid0 : Nat) (f0 : CmdReq → CmdReq) (l : List CmdReq) (e : CmdReq) (hn : (l.map (·.reqId)).Nodup) (hm : e ∈ l) (hk : e.reqId = rid0) : sumReqFinal  (updateCmd rid0 f0 l) + sumReqFinal  [e] = sumReqFinal  l + sumReqFinal  [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateCmd_yz_hh rid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateCmd, sumReqFinal, w, hk]; try omega
    · have := i g; have c : ¬ (a0.reqId = rid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateCmd, sumReqFinal, c] at *; omega
theorem sumReqFinal_updateCmd_NoDupNat_yp_hh  (rid0 : Nat) (f0 : CmdReq → CmdReq) (l : List CmdReq) (e : CmdReq) (hn : NoDupNat (l.map (·.reqId))) (hm : e ∈ l) (hk : e.reqId = rid0) : sumReqFinal  (updateCmd rid0 f0 l) + sumReqFinal  [e] = sumReqFinal  l + sumReqFinal  [f0 e] := by
  rw [NoDupNat_n_hh] at hn; exact sumReqFinal_updateCmd_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumReqFinal_updateCmd_NoDupNat_yp_hh => sumReqFinal  (updateCmd rid0 f0 l), e ∈ l
theorem updateCmd_getCmd_fs (rid0 : Nat) (f0 : CmdReq → CmdReq) (l : List CmdReq) (hf : ∀ y, (f0 y).reqId = y.reqId) : getCmd rid0 (updateCmd rid0 f0 l) = (getCmd rid0 l).map f0 := by
  induction l with
  | nil => simp [updateCmd, getCmd]
  | cons a0 t ih => by_cases c : a0.reqId = rid0 <;> simp [updateCmd, getCmd, c, hf, ih]
theorem updateCmd_getCmd_fo (rid0 : Nat) (f0 : CmdReq → CmdReq) (l : List CmdReq) (j : Nat) (hf : ∀ y, (f0 y).reqId = y.reqId) (hj : j ≠ rid0) : getCmd j (updateCmd rid0 f0 l) = getCmd j l := by
  induction l with
  | nil => simp [updateCmd, getCmd]
  | cons a0 t ih => by_cases c : a0.reqId = rid0 <;> by_cases c2 : a0.reqId = j <;> first | (simp [updateCmd, getCmd, c, c2, hf, ih]; done) | (simp [updateCmd, getCmd, c, c2, hf, ih] <;> simp_all; done) | grind [updateCmd, getCmd]
theorem updateCmd_NoDupNat_yi_hh (rid0 : Nat) (f0 : CmdReq → CmdReq) (l : List CmdReq) (y : CmdReq) (hn : NoDupNat (l.map (·.reqId))) (h : y ∈ l) : (y ∈ updateCmd rid0 f0 l ∧ y.reqId ≠ rid0) ∨ (f0 y ∈ updateCmd rid0 f0 l ∧ y.reqId = rid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateCmd_yz_hh rid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.reqId = rid0
      · exact Or.inr ⟨by simp [updateCmd, c], c⟩
      · exact Or.inl ⟨by simp [updateCmd, c], c⟩
    · by_cases c : a0.reqId = rid0
      · have e : y.reqId ≠ rid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateCmd, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateCmd, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateCmd, c, q.1], q.2⟩
grind_pattern updateCmd_NoDupNat_yi_hh => updateCmd rid0 f0 l, y ∈ l
theorem updateCmd_NoDupNat_ye_hh (rid0 : Nat) (f0 : CmdReq → CmdReq) (l : List CmdReq) (e x : CmdReq) (hf : ∀ y, (f0 y).reqId = y.reqId) (hn : NoDupNat (l.map (·.reqId))) (hm : e ∈ l) (hk : e.reqId = rid0) (h : x ∈ updateCmd rid0 f0 l) : (x ∈ l ∧ x.reqId ≠ rid0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateCmd_reqId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_CmdReq_reqId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateCmd_NoDupNat_ye_hh => x ∈ updateCmd rid0 f0 l, e ∈ l
theorem updateCmd_NoDupNat_yk (rid0 : Nat) (f0 : CmdReq → CmdReq) (l : List CmdReq) (hf : ∀ y, (f0 y).reqId = y.reqId) (hn : NoDupNat (l.map (·.reqId))) (x : CmdReq) (h : x ∈ updateCmd rid0 f0 l) : (x ∈ l ∧ x.reqId ≠ rid0) ∨ ∃ y ∈ l, y.reqId = rid0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateCmd_reqId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getCmd_pk_hh (rid0 : Nat) (l : List CmdReq) (e : CmdReq) (h : getCmd rid0 l = some e) : e ∈ l ∧ (e.reqId == rid0) := by
  induction l generalizing e with
  | nil => simp [getCmd] at h
  | cons a0 t ih => first | grind [getCmd] | (simp only [getCmd] at h; (repeat' split at h) <;> grind)
grind_pattern getCmd_pk_hh => getCmd rid0 l, some e
theorem getCmd_pk (rid0 : Nat) (l : List CmdReq) (e : CmdReq) (h : getCmd rid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getCmd] at h
  | cons a0 t ih => first | grind [getCmd] | (simp only [getCmd] at h; (repeat' split at h) <;> grind)
theorem countMoreCqes_ml_hh  (l : List CqeEntry) (e : CqeEntry) (h : e ∈ l) : countMoreCqes  [e] ≤ countMoreCqes  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countMoreCqes]; omega
                    · have := ih g; simp only [countMoreCqes] at *; omega
grind_pattern countMoreCqes_ml_hh => countMoreCqes  l, e ∈ l
theorem countFinalCqes_ml_hh  (l : List CqeEntry) (e : CqeEntry) (h : e ∈ l) : countFinalCqes  [e] ≤ countFinalCqes  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countFinalCqes]; omega
                    · have := ih g; simp only [countFinalCqes] at *; omega
grind_pattern countFinalCqes_ml_hh => countFinalCqes  l, e ∈ l
theorem sumReqMore_ml_hh  (l : List CmdReq) (e : CmdReq) (h : e ∈ l) : sumReqMore  [e] ≤ sumReqMore  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumReqMore]; omega
                    · have := ih g; simp only [sumReqMore] at *; omega
grind_pattern sumReqMore_ml_hh => sumReqMore  l, e ∈ l
theorem sumReqFinal_ml_hh  (l : List CmdReq) (e : CmdReq) (h : e ∈ l) : sumReqFinal  [e] ≤ sumReqFinal  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumReqFinal]; omega
                    · have := ih g; simp only [sumReqFinal] at *; omega
grind_pattern sumReqFinal_ml_hh => sumReqFinal  l, e ∈ l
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
def cn (g : CmdReq → Nat) : List CmdReq → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : CmdReq → Nat) (l : List CmdReq) (x : CmdReq) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem ku (i : Nat) (f : CmdReq → CmdReq) (l : List CmdReq) (p : CmdReq) (h : getCmd i l = some p) (n : NoDupNat (l.map (·.reqId))) (hk : (f p).reqId = p.reqId) : (p ∈ l ∧ p.reqId = i) ∧ (updateCmd i f l).map (·.reqId) = l.map (·.reqId) ∧ (∀ x ∈ updateCmd i f l, x = f p ∨ (x ∈ l ∧ x.reqId ≠ i)) ∧ (∀ g : CmdReq → Nat, cn g (updateCmd i f l) + g p = cn g l + g (f p)) ∧ getCmd i (updateCmd i f l) = some (f p) ∧ f p ∈ updateCmd i f l ∧ ∀ y ∈ l, y.reqId ≠ i → y ∈ updateCmd i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getCmd] at h; simp only [updateCmd]; split at h
    · rename_i z; cases h; have z' : p.reqId = i := by simpa using z
      rw [if_pos z]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [getCmd]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.reqId ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [getCmd]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem gn (i : Nat) (l : List CmdReq) (h : getCmd i l = none) : ∀ r ∈ l, r.reqId ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getCmd] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List CmdReq) (h : getCmd i l = none) : i ∉ l.map (·.reqId) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem mf (l : List CmdReq) (h : NoDupNat (l.map (·.reqId))) (d : CmdReq) (m : d ∈ l) : getCmd d.reqId l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [getCmd]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
theorem s1 (l : List CmdReq) : sumReqMore l = cn (fun x => x.moreCqeCount) l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [sumReqMore, cn, ih]
theorem s2 (l : List CmdReq) : sumReqFinal l = cn (fun x => x.finalCqeCount) l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [sumReqFinal, cn, ih]
theorem bp (a b : CmdPhase) : (a == b) = decide (a = b) := by cases a <;> cases b <;> rfl
theorem k1 (l : List CqeEntry) (c : CqeEntry) : countMoreCqes (l ++ [c]) = countMoreCqes l + (if c.hasMore then 1 else 0) ∧ countFinalCqes (l ++ [c]) = countFinalCqes l + (if !c.hasMore then 1 else 0) := by
  induction l with
  | nil => simp [countMoreCqes, countFinalCqes]
  | cons a t ih => simp only [List.cons_append, countMoreCqes, countFinalCqes, ih.1, ih.2]; omega
def B (r : CmdReq) : Prop := (r.isMultishot = false → r.moreCqeCount = 0) ∧ (r.phase = .terminated ↔ r.finalCqePosted = true) ∧ (r.phase = .terminated → r.finalCqeCount = 1) ∧ (r.phase ≠ .terminated → r.finalCqeCount = 0) ∧ (r.phase = .armed → r.moreCqeCount = 0)
theorem up (s : UringCmdState) (h : ValidUringCmd s) (i : Nat) (p : CmdReq) (e : getCmd i s.reqs = some p) (f : CmdReq → CmdReq) (hk : (f p).reqId = p.reqId) (hm : (f p).isMultishot = p.isMultishot) (x : Nat) (b : Bool) (hb : b = true → p.isMultishot = true) (v : B p → B (f p)) (M F : Nat) (M1 : M = s.moreCqeTotal + if b then 1 else 0) (F1 : F = s.finalCqeTotal + if !b then 1 else 0) (E1 : (f p).moreCqeCount = p.moreCqeCount + if b then 1 else 0) (E2 : (f p).finalCqeCount = p.finalCqeCount + if !b then 1 else 0) (a c : Nat) : ValidUringCmd ⟨updateCmd i f s.reqs, s.cqes ++ [⟨i, x, b⟩], M, F, a, c⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h; obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku i f _ p e h1 hk; rw [s1] at h5; rw [s2] at h6
  have c1 := a4 (fun x => x.moreCqeCount); have c2 := a4 (fun x => x.finalCqeCount); (try dsimp only at c1 c2); have k := k1 s.cqes ⟨i, x, b⟩; (try dsimp only at k)
  refine ⟨by (try dsimp only); rw [a2]; exact h1, by (try dsimp only); rw [k.1]; omega, by (try dsimp only); rw [k.2]; omega, ?_, by (try dsimp only); rw [s1]; omega, by (try dsimp only); rw [s2]; omega, fun y m => (a3 y m).elim (fun q => by rw [q]; exact v (h7 p a1)) fun q => h7 y q.1, fun y m => ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil]; rw [M1, F1]; cases b <;> simp <;> omega
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨r, r1, r2, r3⟩ := h8 y m; by_cases z : r.reqId = i
      · have : getCmd i s.reqs = some r := by rw [← z]; exact mf _ h1 r r1
        rw [e] at this; cases this; exact ⟨_, a6, hk.trans r2, by rw [hm]; exact r3⟩
      · exact ⟨r, a7 r r1 z, r2, r3⟩
    · rw [List.mem_singleton.1 m]; exact ⟨_, a6, hk.trans a0, by rw [hm]; exact hb⟩
theorem step_ok (s : UringCmdState) (o : CmdOp) (h : ValidUringCmd s) : ValidUringCmd (stepUringCmd s o) := by
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have G : ∀ i r, getCmd i s.reqs = some r → B r := fun i r e => h7 r (ku i id _ r e h1 rfl).1.1
  cases o with
  | prepCmd i b =>
    simp only [stepUringCmd]; split
    · exact h
    · rename_i z; refine ⟨by (try dsimp only); rw [List.map_append]; exact na _ _ h1 (gk _ _ (oi _ (Bool.eq_false_iff.2 z))), h2, h3, h4, by (try dsimp only); rw [s1, ca, ← s1]; exact h5, by (try dsimp only); rw [s2, ca, ← s2]; exact h6, fun y m => ?_, fun y m => ?_⟩
      · rcases List.mem_append.1 m with m | m
        · exact h7 y m
        · rw [List.mem_singleton.1 m]; exact ⟨fun _ => rfl, ⟨fun k => (by cases k), fun k => (by cases k)⟩, fun k => (by cases k), fun _ => rfl, fun _ => rfl⟩
      · obtain ⟨r, r1, r2⟩ := h8 y m; exact ⟨r, List.mem_append_left _ r1, r2⟩
  | issueCmd i =>
    simp only [stepUringCmd]; split
    · rename_i r e; split
      · exact h
      · rename_i z; have z : r.phase = .armed := by simpa [bne, bp] using z
        obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku i (fun x => { x with phase := .active }) _ r e h1 rfl
        have c1 := a4 (fun x => x.moreCqeCount); have c2 := a4 (fun x => x.finalCqeCount); (try dsimp only at c1 c2); rw [s1] at h5; rw [s2] at h6
        refine ⟨by (try dsimp only); rw [a2]; exact h1, h2, h3, h4, by (try dsimp only); rw [s1]; omega, by (try dsimp only); rw [s2]; omega, fun y m => ?_, fun y m => ?_⟩
        · rcases a3 y m with q | q
          · obtain ⟨w1, w2, w3, w4, w5⟩ := G i r e; rw [q]; rw [z] at w2 w3 w4; exact ⟨w1, ⟨fun k => (by cases k), fun k => (by have k := w2.2 k; cases k)⟩, fun k => (by cases k), fun _ => w4 (by simp), fun k => (by cases k)⟩
          · exact h7 y q.1
        · obtain ⟨u, r1, r2, r3⟩ := h8 y m; by_cases q : u.reqId = i
          · have : getCmd i s.reqs = some u := by rw [← q]; exact mf _ h1 u r1
            rw [e] at this; cases this; exact ⟨_, a6, r2, r3⟩
          · exact ⟨u, a7 u r1 q, r2, r3⟩
    · exact h
  | postMshotCqe i x =>
    simp only [stepUringCmd]; split
    · rename_i r e; split
      · exact h
      · rename_i z; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at z; have y : r.phase = .active := by simpa [bne, bp] using z.2
        exact up s h i r e _ (by rfl) (by rfl) _ true (fun _ => z.1) (fun w => by obtain ⟨w1, w2, w3, w4, w5⟩ := w; exact ⟨fun k => (by have k : r.isMultishot = false := k; rw [z.1] at k; cases k), w2, w3, w4, fun k => (by have k : r.phase = .armed := k; rw [y] at k; cases k)⟩) _ _ (by rfl) (by rfl) (by rfl) (by rfl) _ _
    · exact h
  | completeCmd i x =>
    simp only [stepUringCmd]; split
    · rename_i r e; split
      · exact h
      · rename_i z; have z : r.phase ≠ .terminated := by have z : r.phase = .active := (by simpa [bne, bp] using z); rw [z]; simp
        exact up s h i r e _ (by rfl) (by rfl) _ false (fun k => (by cases k)) (fun w => by obtain ⟨w1, w2, w3, w4, w5⟩ := w; exact ⟨w1, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => by (try dsimp only); rw [w4 z], fun k => absurd rfl k, fun k => (by cases k)⟩) _ _ (by rfl) (by rfl) (by rfl) (by rfl) _ _
    · exact h
  | cancelCmd i =>
    simp only [stepUringCmd]; split
    · rename_i r e; split
      · exact h
      · rename_i z; have z : r.phase ≠ .terminated := by simpa [bp] using z
        exact up s h i r e _ (by rfl) (by rfl) _ false (fun k => (by cases k)) (fun w => by obtain ⟨w1, w2, w3, w4, w5⟩ := w; exact ⟨w1, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => by (try dsimp only); rw [w4 z], fun k => absurd rfl k, fun k => (by cases k)⟩) _ _ (by rfl) (by rfl) (by rfl) (by rfl) _ _
    · exact h
theorem cA (s : UringCmdState) (r : CmdReq) (x : Nat) (h : ValidUringCmd s) (m : r ∈ s.reqs) (a : r.isMultishot = false) : (stepUringCmd s (.postMshotCqe r.reqId x)).cqes = s.cqes ∧ (stepUringCmd s (.postMshotCqe r.reqId x)).rejectCount = s.rejectCount + 1 := by
  simp only [stepUringCmd, mf _ h.1 r m, a, Bool.not_false, Bool.true_or, if_true]; exact ⟨trivial, trivial⟩
theorem cB (s : UringCmdState) (r : CmdReq) (x : Nat) (h : ValidUringCmd s) (m : r ∈ s.reqs) (a : r.isMultishot = true) (b : r.phase = .active) : (stepUringCmd s (.postMshotCqe r.reqId x)).cqes = s.cqes ++ [⟨r.reqId, x, true⟩] ∧ ∃ y ∈ (stepUringCmd s (.postMshotCqe r.reqId x)).reqs, y.reqId = r.reqId ∧ y.phase = .active ∧ y.finalCqePosted = false := by
  have e := mf _ h.1 r m; have q : (!r.isMultishot || r.phase != .active) = false := by rw [a, b]; rfl
  simp only [stepUringCmd, e, q, Bool.false_eq_true, if_false]
  refine ⟨trivial, _, (ku _ _ _ r e h.1 (by rfl)).2.2.2.2.2.1, rfl, b, ?_⟩
  have w := (h.2.2.2.2.2.2.1 r m).2.1; rw [b] at w; exact Bool.eq_false_iff.2 fun k => by have k := w.2 k; cases k
theorem cC (s : UringCmdState) (r : CmdReq) (x y : Nat) (h : ValidUringCmd s) (m : r ∈ s.reqs) (b : r.phase = .active) : (stepUringCmd s (.completeCmd r.reqId x)).cqes = s.cqes ++ [⟨r.reqId, x, false⟩] ∧ (stepUringCmd (stepUringCmd s (.completeCmd r.reqId x)) (.postMshotCqe r.reqId y)).cqes = (stepUringCmd s (.completeCmd r.reqId x)).cqes ∧ (stepUringCmd (stepUringCmd s (.completeCmd r.reqId x)) (.completeCmd r.reqId y)).cqes = (stepUringCmd s (.completeCmd r.reqId x)).cqes ∧ (stepUringCmd (stepUringCmd s (.completeCmd r.reqId x)) (.cancelCmd r.reqId)).cqes = (stepUringCmd s (.completeCmd r.reqId x)).cqes := by
  have e := mf _ h.1 r m
  have q : stepUringCmd s (.completeCmd r.reqId x) = ⟨updateCmd r.reqId (fun x => { x with phase := .terminated, finalCqePosted := true, finalCqeCount := x.finalCqeCount + 1 }) s.reqs, s.cqes ++ [⟨r.reqId, x, false⟩], s.moreCqeTotal, s.finalCqeTotal + 1, s.cancelCount, s.rejectCount⟩ := by
    simp only [stepUringCmd, e, b]; rfl
  have g := (ku r.reqId (fun x => { x with phase := .terminated, finalCqePosted := true, finalCqeCount := x.finalCqeCount + 1 }) _ r e h.1 rfl).2.2.2.2.1
  rw [q]; refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp only [stepUringCmd, g]
  · rw [if_pos (by rw [show (CmdPhase.terminated != CmdPhase.active) = true from rfl, Bool.or_true])]
  · rfl
  · rfl
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint cn
--nohint ca
--nohint ku
--nohint gn
--nohint gk
--nohint mf
--nohint s1
--nohint s2
--nohint bp
--nohint k1
--nohint B
--nohint up
--nohint cA
--nohint cB
--nohint cC



theorem run_ok (ops : List CmdOp) : ∀ s, ValidUringCmd s → ValidUringCmd (runUringCmd s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidUringCmd (initUringCmd ) := by
  first | (simp [ValidUringCmd, initUringCmd, NoDupNat, getCmd, updateCmd, countMoreCqes, countFinalCqes, sumReqMore, sumReqFinal, getCmd_mem, getCmd_none, getCmd_isNone, updateCmd_mem, updateCmd_same, updateCmd_other, sumReqMore_updateCmd, sumReqFinal_updateCmd, sumReqMore_getCmd_le, sumReqFinal_getCmd_le, updateCmd_length, countMoreCqes_append, countFinalCqes_append, sumReqMore_append, sumReqFinal_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCmd_gs, getCmd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countMoreCqes_app_add, countFinalCqes_app_add, sumReqMore_app_add, sumReqFinal_app_add, NoDupNat_reqId_ap_id, NoDupNat_reqId_updateCmd_id, sumReqMore_getCmd_fle, sumReqFinal_getCmd_fle, updateCmd_yw, updateCmd_getCmd_fs, updateCmd_getCmd_fo, updateCmd_NoDupNat_yk, getCmd_pk]; done) | grind [ValidUringCmd, initUringCmd, NoDupNat, getCmd, updateCmd, countMoreCqes, countFinalCqes, sumReqMore, sumReqFinal, getCmd_mem, getCmd_none, getCmd_isNone, updateCmd_mem, updateCmd_same, updateCmd_other, sumReqMore_updateCmd, sumReqFinal_updateCmd, sumReqMore_getCmd_le, sumReqFinal_getCmd_le, updateCmd_length, countMoreCqes_append, countFinalCqes_append, sumReqMore_append, sumReqFinal_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCmd_gs, getCmd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countMoreCqes_app_add, countFinalCqes_app_add, sumReqMore_app_add, sumReqFinal_app_add, NoDupNat_reqId_ap_id, NoDupNat_reqId_updateCmd_id, sumReqMore_getCmd_fle, sumReqFinal_getCmd_fle, updateCmd_yw, updateCmd_getCmd_fs, updateCmd_getCmd_fo, updateCmd_NoDupNat_yk, getCmd_pk] | (simp [ValidUringCmd, initUringCmd, NoDupNat, getCmd, updateCmd, countMoreCqes, countFinalCqes, sumReqMore, sumReqFinal, getCmd_mem, getCmd_none, getCmd_isNone, updateCmd_mem, updateCmd_same, updateCmd_other, sumReqMore_updateCmd, sumReqFinal_updateCmd, sumReqMore_getCmd_le, sumReqFinal_getCmd_le, updateCmd_length, countMoreCqes_append, countFinalCqes_append, sumReqMore_append, sumReqFinal_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCmd_gs, getCmd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countMoreCqes_app_add, countFinalCqes_app_add, sumReqMore_app_add, sumReqFinal_app_add, NoDupNat_reqId_ap_id, NoDupNat_reqId_updateCmd_id, sumReqMore_getCmd_fle, sumReqFinal_getCmd_fle, updateCmd_yw, updateCmd_getCmd_fs, updateCmd_getCmd_fo, updateCmd_NoDupNat_yk, getCmd_pk]; omega)
theorem reach_ok  (ops : List CmdOp) : ValidUringCmd (runUringCmd (initUringCmd ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runUringCmd (initUringCmd ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidUringCmd, initUringCmd, NoDupNat, getCmd, updateCmd, countMoreCqes, countFinalCqes, sumReqMore, sumReqFinal, getCmd_mem, getCmd_none, getCmd_isNone, updateCmd_mem, updateCmd_same, updateCmd_other, sumReqMore_updateCmd, sumReqFinal_updateCmd, sumReqMore_getCmd_le, sumReqFinal_getCmd_le, updateCmd_length, countMoreCqes_append, countFinalCqes_append, sumReqMore_append, sumReqFinal_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCmd_gs, getCmd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countMoreCqes_app_add, countFinalCqes_app_add, sumReqMore_app_add, sumReqFinal_app_add, NoDupNat_reqId_ap_id, NoDupNat_reqId_updateCmd_id, sumReqMore_getCmd_fle, sumReqFinal_getCmd_fle, updateCmd_yw, updateCmd_getCmd_fs, updateCmd_getCmd_fo, updateCmd_NoDupNat_yk, getCmd_pk]; done) | grind [ValidUringCmd, initUringCmd, NoDupNat, getCmd, updateCmd, countMoreCqes, countFinalCqes, sumReqMore, sumReqFinal, getCmd_mem, getCmd_none, getCmd_isNone, updateCmd_mem, updateCmd_same, updateCmd_other, sumReqMore_updateCmd, sumReqFinal_updateCmd, sumReqMore_getCmd_le, sumReqFinal_getCmd_le, updateCmd_length, countMoreCqes_append, countFinalCqes_append, sumReqMore_append, sumReqFinal_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCmd_gs, getCmd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countMoreCqes_app_add, countFinalCqes_app_add, sumReqMore_app_add, sumReqFinal_app_add, NoDupNat_reqId_ap_id, NoDupNat_reqId_updateCmd_id, sumReqMore_getCmd_fle, sumReqFinal_getCmd_fle, updateCmd_yw, updateCmd_getCmd_fs, updateCmd_getCmd_fo, updateCmd_NoDupNat_yk, getCmd_pk] | (simp [ValidUringCmd, initUringCmd, NoDupNat, getCmd, updateCmd, countMoreCqes, countFinalCqes, sumReqMore, sumReqFinal, getCmd_mem, getCmd_none, getCmd_isNone, updateCmd_mem, updateCmd_same, updateCmd_other, sumReqMore_updateCmd, sumReqFinal_updateCmd, sumReqMore_getCmd_le, sumReqFinal_getCmd_le, updateCmd_length, countMoreCqes_append, countFinalCqes_append, sumReqMore_append, sumReqFinal_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCmd_gs, getCmd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countMoreCqes_app_add, countFinalCqes_app_add, sumReqMore_app_add, sumReqFinal_app_add, NoDupNat_reqId_ap_id, NoDupNat_reqId_updateCmd_id, sumReqMore_getCmd_fle, sumReqFinal_getCmd_fle, updateCmd_yw, updateCmd_getCmd_fs, updateCmd_getCmd_fo, updateCmd_NoDupNat_yk, getCmd_pk]; omega))
  · rename_i h m a; exact (cA _ _ _ h m a).1
  · rename_i h m a; exact (cA _ _ _ h m a).2
  · rename_i h m a b; exact (cB _ _ _ h m a b).1
  · rename_i h m a b; exact (cB _ _ _ h m a b).2
  · rename_i h m a; exact (cC _ _ _ 0 h m a).1
  · rename_i h m a; exact (cC _ _ _ _ h m a).2.1
  · rename_i h m a; exact (cC _ _ _ _ h m a).2.2.1
  · rename_i h m a; exact (cC _ _ _ 0 h m a).2.2.2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
