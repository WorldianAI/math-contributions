/-
  AutoPrize (autoprize.org), problem linux-iouring-rw-nowait-short-retry-conserve
  Accepted 2026-12-31, proof id 61216, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getRw_mem (k : Nat) (l : List RwReq) (e : RwReq) (h : getRw k l = some e) : e ∈ l ∧ e.reqId = k := by
  induction l <;> first | grind [getRw] | grind (splits := 20) [getRw, Option.isSome]
theorem getRw_none (k : Nat) (l : List RwReq) (h : getRw k l = none) : ∀ e ∈ l, e.reqId ≠ k := by
  induction l <;> first | grind [getRw] | grind (splits := 20) [getRw, Option.isSome]
theorem getRw_isNone (k : Nat) (l : List RwReq) (h : (getRw k l).isSome = false) : getRw k l = none := by
  induction l <;> first | grind [getRw, Option.isSome] | grind (splits := 20) [getRw, Option.isSome, Option.isSome]
theorem updateRw_mem (k : Nat) (fn : RwReq → RwReq) (l : List RwReq) (x : RwReq) (h : x ∈ updateRw k fn l) : x ∈ l ∨ ∃ e, getRw k l = some e ∧ x = fn e := by
  induction l <;> first | grind [getRw, updateRw] | grind (splits := 20) [getRw, updateRw, Option.isSome]
theorem updateRw_same (k : Nat) (fn : RwReq → RwReq) (l : List RwReq) (hf : ∀ e, (fn e).reqId = e.reqId) : getRw k (updateRw k fn l) = (getRw k l).map fn := by
  induction l <;> first | grind [getRw, updateRw] | grind (splits := 20) [getRw, updateRw, Option.isSome]
theorem updateRw_other (k j : Nat) (fn : RwReq → RwReq) (l : List RwReq) (hf : ∀ e, (fn e).reqId = e.reqId) (h : j ≠ k) : getRw j (updateRw k fn l) = getRw j l := by
  induction l <;> first | grind [getRw, updateRw] | grind (splits := 20) [getRw, updateRw, Option.isSome]
theorem sumTotalLen_updateRw (k : Nat) (fn : RwReq → RwReq) (l : List RwReq) (e : RwReq) (h : getRw k l = some e) : sumTotalLen (updateRw k fn l) + (e.totalLen) = sumTotalLen l + ((fn e).totalLen) := by
  induction l <;> first | grind [getRw, updateRw, sumTotalLen] | grind (splits := 20) [getRw, updateRw, sumTotalLen, Option.isSome]
theorem sumDoneBytes_updateRw (k : Nat) (fn : RwReq → RwReq) (l : List RwReq) (e : RwReq) (h : getRw k l = some e) : sumDoneBytes (updateRw k fn l) + (e.doneBytes) = sumDoneBytes l + ((fn e).doneBytes) := by
  induction l <;> first | grind [getRw, updateRw, sumDoneBytes] | grind (splits := 20) [getRw, updateRw, sumDoneBytes, Option.isSome]
theorem sumTotalLen_getRw_le (k : Nat) (l : List RwReq) (e : RwReq) (h : getRw k l = some e) : (e.totalLen) ≤ sumTotalLen l := by
  induction l <;> first | grind [getRw, sumTotalLen] | grind (splits := 20) [getRw, sumTotalLen, Option.isSome]
theorem sumDoneBytes_getRw_le (k : Nat) (l : List RwReq) (e : RwReq) (h : getRw k l = some e) : (e.doneBytes) ≤ sumDoneBytes l := by
  induction l <;> first | grind [getRw, sumDoneBytes] | grind (splits := 20) [getRw, sumDoneBytes, Option.isSome]
theorem updateRw_length (k : Nat) (fn : RwReq → RwReq) (l : List RwReq) : (updateRw k fn l).length = l.length := by
  induction l <;> first | grind [updateRw] | grind (splits := 20) [updateRw, Option.isSome]
theorem sumTotalLen_append (l m : List RwReq) : sumTotalLen (l ++ m) = sumTotalLen l + sumTotalLen m := by
  induction l <;> first | grind [sumTotalLen] | grind (splits := 20) [sumTotalLen, Option.isSome]
theorem sumDoneBytes_append (l m : List RwReq) : sumDoneBytes (l ++ m) = sumDoneBytes l + sumDoneBytes m := by
  induction l <;> first | grind [sumDoneBytes] | grind (splits := 20) [sumDoneBytes, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getRw_gs (rid : Nat) (l : List RwReq) (x : RwReq) (h : getRw rid l = some x) : x ∈ l ∧ (x.reqId == rid) := by
  induction l <;> first | grind [getRw] | grind (splits := 20) [getRw, Option.isSome]
theorem getRw_gn (rid : Nat) (l : List RwReq) (h : getRw rid l = none) : ∀ x ∈ l, ¬(x.reqId == rid) := by
  induction l <;> first | grind [getRw] | grind (splits := 20) [getRw, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem sumTotalLen_app_add  (l m : List RwReq) : sumTotalLen  (l ++ m) = sumTotalLen  l + sumTotalLen  m := by
  induction l <;> first | grind [sumTotalLen] | grind (splits := 20) [sumTotalLen, Option.isSome]
theorem sumDoneBytes_app_add  (l m : List RwReq) : sumDoneBytes  (l ++ m) = sumDoneBytes  l + sumDoneBytes  m := by
  induction l <;> first | grind [sumDoneBytes] | grind (splits := 20) [sumDoneBytes, Option.isSome]
theorem countPhase_app_add (ph : RwPhase) (l m : List RwReq) : countPhase ph (l ++ m) = countPhase ph l + countPhase ph m := by
  induction l <;> first | grind [countPhase] | grind (splits := 20) [countPhase, Option.isSome]
theorem countPhase_updateRw (ph : RwPhase) (k : Nat) (fn : RwReq → RwReq) (l : List RwReq) (e : RwReq) (h : getRw k l = some e) : countPhase ph (updateRw k fn l) + ((if e.phase == ph then 1 else 0)) = countPhase ph l + ((if (fn e).phase == ph then 1 else 0)) := by
  induction l <;> first | grind [getRw, updateRw, countPhase] | grind (splits := 20) [getRw, updateRw, countPhase, Option.isSome]
theorem countPhase_getRw_ge (ph : RwPhase) (k : Nat) (l : List RwReq) (e : RwReq) (h : getRw k l = some e) : ((if e.phase == ph then 1 else 0)) ≤ countPhase ph l := by
  induction l <;> first | grind [getRw, countPhase] | grind (splits := 20) [getRw, countPhase, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_reqId_ap_id (a : RwReq) (l : List RwReq) (h : NoDupNat (l.map (·.reqId))) (h2 : ∀ x ∈ l, x.reqId ≠ a.reqId) : NoDupNat ((l ++ [a]).map (·.reqId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateRw_reqId_s_hh (rid : Nat) (f : RwReq → RwReq) (l : List RwReq) (hf_f : ∀ x, (f x).reqId = x.reqId) : ((updateRw rid f l).map (·.reqId)).Sublist (l.map (·.reqId)) := by
  induction l with
  | nil => simp [updateRw]
  | cons a0 t ih =>
    simp only [updateRw, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_reqId_updateRw_id (rid : Nat) (f : RwReq → RwReq) (l : List RwReq) (hf_f : ∀ x, (f x).reqId = x.reqId) (h : NoDupNat (l.map (·.reqId))) : NoDupNat ((updateRw rid f l).map (·.reqId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateRw_reqId_s_hh rid f l hf_f)
theorem sumTotalLen_getRw_fle  (k0 : Nat) (l0 : List RwReq) (e0 : RwReq) (h : getRw k0 l0 = some e0) : e0.totalLen ≤ sumTotalLen l0 := by
  induction l0 with
  | nil => simp [getRw] at h
  | cons a0 t0 ih =>
    simp only [getRw] at h; split at h
    · cases h; simp only [sumTotalLen]; omega
    · have := ih h; simp only [sumTotalLen]; omega
theorem sumDoneBytes_getRw_fle  (k0 : Nat) (l0 : List RwReq) (e0 : RwReq) (h : getRw k0 l0 = some e0) : e0.doneBytes ≤ sumDoneBytes l0 := by
  induction l0 with
  | nil => simp [getRw] at h
  | cons a0 t0 ih =>
    simp only [getRw] at h; split at h
    · cases h; simp only [sumDoneBytes]; omega
    · have := ih h; simp only [sumDoneBytes]; omega
theorem countPhase_getRw_fle (ph : RwPhase) (k0 : Nat) (l0 : List RwReq) (e0 : RwReq) (h : getRw k0 l0 = some e0) : (if e0.phase == ph then 1 else 0) ≤ countPhase ph l0 := by
  induction l0 with
  | nil => simp [getRw] at h
  | cons a0 t0 ih =>
    simp only [getRw] at h; split at h
    · cases h; simp only [countPhase]; omega
    · have := ih h; simp only [countPhase]; omega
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
theorem NoDupNat_RwReq_reqId_uq_hh (l : List RwReq) (hn : NoDupNat (l.map (·.reqId))) (x y : RwReq) (hx : x ∈ l) (hy : y ∈ l) (e : x.reqId = y.reqId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_RwReq_reqId_ax_hh (l : List RwReq) (a : RwReq) (hn : NoDupNat (l.map (·.reqId))) (h : ∀ y ∈ l, y.reqId ≠ a.reqId) : NoDupNat ((l ++ [a]).map (·.reqId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updateRw_yw (rid0 : Nat) (f0 : RwReq → RwReq) (l : List RwReq) (x : RwReq) (h : x ∈ updateRw rid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.reqId = rid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateRw] at h
  | cons a0 t ih => simp only [updateRw] at h; grind
theorem updateRw_yz_hh (rid0 : Nat) (f0 : RwReq → RwReq) (l : List RwReq) (h : ∀ y ∈ l, y.reqId ≠ rid0) : updateRw rid0 f0 l = l := by
  induction l with
  | nil => simp [updateRw]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateRw, *]
theorem updateRw_reqId_yk_hh (rid0 : Nat) (f0 : RwReq → RwReq) (l : List RwReq) (hf : ∀ y, (f0 y).reqId = y.reqId) (hn : (l.map (·.reqId)).Nodup) (x : RwReq) (h : x ∈ updateRw rid0 f0 l) : (x ∈ l ∧ x.reqId ≠ rid0) ∨ ∃ y ∈ l, y.reqId = rid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateRw] at h
  | cons a0 t ih => have hz := updateRw_yz_hh rid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateRw] at h; grind
theorem sumTotalLen_updateRw_ym_hh  (rid0 : Nat) (f0 : RwReq → RwReq) (l : List RwReq) (e : RwReq) (hn : (l.map (·.reqId)).Nodup) (hm : e ∈ l) (hk : e.reqId = rid0) : sumTotalLen  (updateRw rid0 f0 l) + sumTotalLen  [e] = sumTotalLen  l + sumTotalLen  [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateRw_yz_hh rid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateRw, sumTotalLen, w, hk]; try omega
    · have := i g; have c : ¬ (a0.reqId = rid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateRw, sumTotalLen, c] at *; omega
theorem sumTotalLen_updateRw_NoDupNat_yp_hh  (rid0 : Nat) (f0 : RwReq → RwReq) (l : List RwReq) (e : RwReq) (hn : NoDupNat (l.map (·.reqId))) (hm : e ∈ l) (hk : e.reqId = rid0) : sumTotalLen  (updateRw rid0 f0 l) + sumTotalLen  [e] = sumTotalLen  l + sumTotalLen  [f0 e] := by
  rw [NoDupNat_n_hh] at hn; exact sumTotalLen_updateRw_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumTotalLen_updateRw_NoDupNat_yp_hh => sumTotalLen  (updateRw rid0 f0 l), e ∈ l
theorem sumDoneBytes_updateRw_ym_hh  (rid0 : Nat) (f0 : RwReq → RwReq) (l : List RwReq) (e : RwReq) (hn : (l.map (·.reqId)).Nodup) (hm : e ∈ l) (hk : e.reqId = rid0) : sumDoneBytes  (updateRw rid0 f0 l) + sumDoneBytes  [e] = sumDoneBytes  l + sumDoneBytes  [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateRw_yz_hh rid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateRw, sumDoneBytes, w, hk]; try omega
    · have := i g; have c : ¬ (a0.reqId = rid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateRw, sumDoneBytes, c] at *; omega
theorem sumDoneBytes_updateRw_NoDupNat_yp_hh  (rid0 : Nat) (f0 : RwReq → RwReq) (l : List RwReq) (e : RwReq) (hn : NoDupNat (l.map (·.reqId))) (hm : e ∈ l) (hk : e.reqId = rid0) : sumDoneBytes  (updateRw rid0 f0 l) + sumDoneBytes  [e] = sumDoneBytes  l + sumDoneBytes  [f0 e] := by
  rw [NoDupNat_n_hh] at hn; exact sumDoneBytes_updateRw_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumDoneBytes_updateRw_NoDupNat_yp_hh => sumDoneBytes  (updateRw rid0 f0 l), e ∈ l
theorem countPhase_updateRw_ym_hh (ph0 : RwPhase) (rid0 : Nat) (f0 : RwReq → RwReq) (l : List RwReq) (e : RwReq) (hn : (l.map (·.reqId)).Nodup) (hm : e ∈ l) (hk : e.reqId = rid0) : countPhase ph0 (updateRw rid0 f0 l) + countPhase ph0 [e] = countPhase ph0 l + countPhase ph0 [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateRw_yz_hh rid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateRw, countPhase, w, hk]; try omega
    · have := i g; have c : ¬ (a0.reqId = rid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateRw, countPhase, c] at *; omega
theorem countPhase_updateRw_NoDupNat_yp_hh (ph0 : RwPhase) (rid0 : Nat) (f0 : RwReq → RwReq) (l : List RwReq) (e : RwReq) (hn : NoDupNat (l.map (·.reqId))) (hm : e ∈ l) (hk : e.reqId = rid0) : countPhase ph0 (updateRw rid0 f0 l) + countPhase ph0 [e] = countPhase ph0 l + countPhase ph0 [f0 e] := by
  rw [NoDupNat_n_hh] at hn; exact countPhase_updateRw_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countPhase_updateRw_NoDupNat_yp_hh => countPhase ph0 (updateRw rid0 f0 l), e ∈ l
theorem updateRw_getRw_fs (rid0 : Nat) (f0 : RwReq → RwReq) (l : List RwReq) (hf : ∀ y, (f0 y).reqId = y.reqId) : getRw rid0 (updateRw rid0 f0 l) = (getRw rid0 l).map f0 := by
  induction l with
  | nil => simp [updateRw, getRw]
  | cons a0 t ih => by_cases c : a0.reqId = rid0 <;> simp [updateRw, getRw, c, hf, ih]
theorem updateRw_getRw_fo (rid0 : Nat) (f0 : RwReq → RwReq) (l : List RwReq) (j : Nat) (hf : ∀ y, (f0 y).reqId = y.reqId) (hj : j ≠ rid0) : getRw j (updateRw rid0 f0 l) = getRw j l := by
  induction l with
  | nil => simp [updateRw, getRw]
  | cons a0 t ih => by_cases c : a0.reqId = rid0 <;> by_cases c2 : a0.reqId = j <;> first | (simp [updateRw, getRw, c, c2, hf, ih]; done) | (simp [updateRw, getRw, c, c2, hf, ih] <;> simp_all; done) | grind [updateRw, getRw]
theorem updateRw_NoDupNat_yi_hh (rid0 : Nat) (f0 : RwReq → RwReq) (l : List RwReq) (y : RwReq) (hn : NoDupNat (l.map (·.reqId))) (h : y ∈ l) : (y ∈ updateRw rid0 f0 l ∧ y.reqId ≠ rid0) ∨ (f0 y ∈ updateRw rid0 f0 l ∧ y.reqId = rid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateRw_yz_hh rid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.reqId = rid0
      · exact Or.inr ⟨by simp [updateRw, c], c⟩
      · exact Or.inl ⟨by simp [updateRw, c], c⟩
    · by_cases c : a0.reqId = rid0
      · have e : y.reqId ≠ rid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateRw, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateRw, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateRw, c, q.1], q.2⟩
grind_pattern updateRw_NoDupNat_yi_hh => updateRw rid0 f0 l, y ∈ l
theorem updateRw_NoDupNat_ye_hh (rid0 : Nat) (f0 : RwReq → RwReq) (l : List RwReq) (e x : RwReq) (hf : ∀ y, (f0 y).reqId = y.reqId) (hn : NoDupNat (l.map (·.reqId))) (hm : e ∈ l) (hk : e.reqId = rid0) (h : x ∈ updateRw rid0 f0 l) : (x ∈ l ∧ x.reqId ≠ rid0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateRw_reqId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_RwReq_reqId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateRw_NoDupNat_ye_hh => x ∈ updateRw rid0 f0 l, e ∈ l
theorem updateRw_NoDupNat_yk (rid0 : Nat) (f0 : RwReq → RwReq) (l : List RwReq) (hf : ∀ y, (f0 y).reqId = y.reqId) (hn : NoDupNat (l.map (·.reqId))) (x : RwReq) (h : x ∈ updateRw rid0 f0 l) : (x ∈ l ∧ x.reqId ≠ rid0) ∨ ∃ y ∈ l, y.reqId = rid0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateRw_reqId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getRw_pk_hh (rid0 : Nat) (l : List RwReq) (e : RwReq) (h : getRw rid0 l = some e) : e ∈ l ∧ (e.reqId == rid0) := by
  induction l generalizing e with
  | nil => simp [getRw] at h
  | cons a0 t ih => first | grind [getRw] | (simp only [getRw] at h; (repeat' split at h) <;> grind)
grind_pattern getRw_pk_hh => getRw rid0 l, some e
theorem getRw_pk (rid0 : Nat) (l : List RwReq) (e : RwReq) (h : getRw rid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getRw] at h
  | cons a0 t ih => first | grind [getRw] | (simp only [getRw] at h; (repeat' split at h) <;> grind)
theorem sumTotalLen_ml_hh  (l : List RwReq) (e : RwReq) (h : e ∈ l) : sumTotalLen  [e] ≤ sumTotalLen  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumTotalLen]; omega
                    · have := ih g; simp only [sumTotalLen] at *; omega
grind_pattern sumTotalLen_ml_hh => sumTotalLen  l, e ∈ l
theorem sumDoneBytes_ml_hh  (l : List RwReq) (e : RwReq) (h : e ∈ l) : sumDoneBytes  [e] ≤ sumDoneBytes  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumDoneBytes]; omega
                    · have := ih g; simp only [sumDoneBytes] at *; omega
grind_pattern sumDoneBytes_ml_hh => sumDoneBytes  l, e ∈ l
theorem countPhase_ml_hh (ph0 : RwPhase) (l : List RwReq) (e : RwReq) (h : e ∈ l) : countPhase ph0 [e] ≤ countPhase ph0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countPhase]; omega
                    · have := ih g; simp only [countPhase] at *; omega
grind_pattern countPhase_ml_hh => countPhase ph0 l, e ∈ l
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
def cn (g : RwReq → Nat) : List RwReq → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : RwReq → Nat) (l : List RwReq) (x : RwReq) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem ku (i : Nat) (f : RwReq → RwReq) (l : List RwReq) (p : RwReq) (h : getRw i l = some p) (n : NoDupNat (l.map (·.reqId))) (hk : (f p).reqId = p.reqId) : (p ∈ l ∧ p.reqId = i) ∧ (updateRw i f l).map (·.reqId) = l.map (·.reqId) ∧ (∀ x ∈ updateRw i f l, x = f p ∨ (x ∈ l ∧ x.reqId ≠ i)) ∧ (∀ g : RwReq → Nat, cn g (updateRw i f l) + g p = cn g l + g (f p)) ∧ getRw i (updateRw i f l) = some (f p) ∧ f p ∈ updateRw i f l ∧ ∀ y ∈ l, y.reqId ≠ i → y ∈ updateRw i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getRw] at h; simp only [updateRw]; split at h
    · rename_i z; cases h; have z' : p.reqId = i := by simpa using z
      rw [if_pos z]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [getRw]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.reqId ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [getRw]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem gn (i : Nat) (l : List RwReq) (h : getRw i l = none) : ∀ r ∈ l, r.reqId ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getRw] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List RwReq) (h : getRw i l = none) : i ∉ l.map (·.reqId) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem mf (l : List RwReq) (h : NoDupNat (l.map (·.reqId))) (d : RwReq) (m : d ∈ l) : getRw d.reqId l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [getRw]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
theorem s1 (l : List RwReq) : sumTotalLen l = cn (fun x => x.totalLen) l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [sumTotalLen, cn, ih]
theorem s2 (l : List RwReq) : sumDoneBytes l = cn (fun x => x.doneBytes) l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [sumDoneBytes, cn, ih]
theorem bp (a b : RwPhase) : (a == b) = decide (a = b) := by cases a <;> cases b <;> rfl
theorem q1 : (RwPhase.pendingNowait != .pendingNowait) = false := rfl
def I (ph : RwPhase) (r : RwReq) : Nat := if r.phase == ph then 1 else 0
theorem s3 (ph : RwPhase) (l : List RwReq) : countPhase ph l = cn (I ph) l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [countPhase, cn, ih, I]
theorem i1 (ph : RwPhase) (r : RwReq) (h : r.phase = ph) : I ph r = 1 := if_pos (by rw [bp]; exact decide_eq_true h)
theorem i0 (ph : RwPhase) (r : RwReq) (h : r.phase ≠ ph) : I ph r = 0 := if_neg (by rw [bp]; simpa using h)
def B (r : RwReq) : Prop := r.totalLen ≥ 1 ∧ r.doneBytes + r.remaining = r.totalLen ∧ r.curOffset = r.initOffset + r.doneBytes ∧ (r.phase = .queuedIowq → r.retriedOnIowq = true) ∧ (r.phase = .pendingNowait → r.doneBytes = 0 ∧ r.shortRetryCount = 0 ∧ r.retriedOnIowq = false)
theorem sl (l : List RwReq) (h : ∀ r ∈ l, B r) : sumDoneBytes l ≤ sumTotalLen l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a t ih => have := ih fun g m => h g (List.mem_cons_of_mem _ m); have := (h a (by simp)).2.1; simp only [sumDoneBytes, sumTotalLen]; omega
theorem up (s : RwState) (h : ValidRw s) (i : Nat) (p : RwReq) (e : getRw i s.reqs = some p) (f : RwReq → RwReq) (hk : (f p).reqId = p.reqId) (v : B p → B (f p)) (ht : (f p).totalLen = p.totalLen) (D C F : Nat) (E1 : D + p.doneBytes = s.totalDoneBytes + (f p).doneBytes) (E2 : C + I .completed p = s.completedCount + I .completed (f p)) (E3 : F + I .failed p = s.failedCount + I .failed (f p)) (a b c : Nat) : ValidRw ⟨updateRw i f s.reqs, s.totalRequestedBytes, D, a, b, C, F, c⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h; obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku i f _ p e h1 hk; rw [s1] at h2; rw [s2] at h3; rw [s3] at h5 h6
  have c1 := a4 (fun x => x.totalLen); have c2 := a4 (fun x => x.doneBytes); have c3 := a4 (I .completed); have c4 := a4 (I .failed); (try dsimp only at c1 c2)
  have N : ∀ g ∈ updateRw i f s.reqs, B g := fun x m => (a3 x m).elim (fun q => by rw [q]; exact v (h7 p a1)) fun q => h7 x q.1
  have L := sl _ N; have t1 : s.totalRequestedBytes = sumTotalLen (updateRw i f s.reqs) := by rw [s1]; omega
  have t2 : D = sumDoneBytes (updateRw i f s.reqs) := by rw [s2]; omega
  exact ⟨by (try dsimp only); rw [a2]; exact h1, t1, t2, by (try dsimp only); omega, by (try dsimp only); rw [s3]; omega, by (try dsimp only); rw [s3]; omega, N⟩
theorem ax (s : RwState) (h : ValidRw s) (r : RwReq) (e : getRw r.reqId s.reqs = some r) (av : Nat) (b : Bool) (n1 : r.phase ≠ .completed) (n2 : r.phase ≠ .failed) : ValidRw (applyXfer s r av b) := by
  have le : Nat.min av r.remaining ≤ r.remaining := Nat.min_le_right _ _
  simp only [applyXfer]; generalize Nat.min av r.remaining = x at le ⊢; split
  · exact up s h _ r e _ (by rfl) (fun w => ⟨w.1, w.2.1, w.2.2.1, fun k => (by cases k), fun k => (by cases k)⟩) (by rfl) _ _ _ (by rfl) (by rw [i0 _ r n1, i1 _ _ (by rfl)]) (by rw [i0 _ r n2, i0 _ _ (by simp)]) _ _ _
  · split
    · rename_i z; have z : x = r.remaining := by simpa using z
      exact up s h _ r e _ (by rfl) (fun w => ⟨w.1, by have := w.2.1; (try dsimp only); omega, by have := w.2.2.1; (try dsimp only); omega, fun k => (by cases k), fun k => (by cases k)⟩) (by rfl) _ _ _ (by (try dsimp only); omega) (by rw [i0 _ r n1, i1 _ _ (by rfl)]) (by rw [i0 _ r n2, i0 _ _ (by simp)]) _ _ _
    · exact up s h _ r e _ (by rfl) (fun w => ⟨w.1, by have := w.2.1; (try dsimp only); omega, by have := w.2.2.1; (try dsimp only); omega, fun _ => rfl, fun k => (by cases k)⟩) (by rfl) _ _ _ (by (try dsimp only); omega) (by rw [i0 _ r n1, i0 _ _ (by simp)]) (by rw [i0 _ r n2, i0 _ _ (by simp)]) _ _ _
theorem step_ok (s : RwState) (o : RwOp) (h : ValidRw s) : ValidRw (stepRw s o) := by
  have ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases o with
  | submitRw i a n =>
    simp only [stepRw]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, beq_iff_eq] at z
      refine ⟨by (try dsimp only); rw [List.map_append]; exact na _ _ h1 (gk _ _ (oi _ (Bool.eq_false_iff.2 z.2))), by (try dsimp only); rw [s1, ca, ← s1, h2], by (try dsimp only); rw [s2, ca, ← s2]; exact h3, by (try dsimp only); omega, by (try dsimp only); rw [s3, ca, ← s3]; exact h5, by (try dsimp only); rw [s3, ca, ← s3]; exact h6, fun x m => ?_⟩
      rcases List.mem_append.1 m with m | m
      · exact h7 x m
      · rw [List.mem_singleton.1 m]; exact ⟨Nat.pos_of_ne_zero z.1, Nat.zero_add _, rfl, fun k => (by cases k), fun _ => ⟨rfl, rfl, rfl⟩⟩
  | tryNowait i a w =>
    simp only [stepRw]; split
    · exact h
    · rename_i r e; split
      · exact h
      · rename_i z; have z : r.phase = .pendingNowait := by simpa [bne, bp] using z
        split
        · exact up s h i r e _ (by rfl) (fun w => ⟨w.1, w.2.1, w.2.2.1, fun _ => rfl, fun k => (by cases k)⟩) (by rfl) _ _ _ (by rfl) (by rw [i0 _ r (by simp [z]), i0 _ _ (by simp)]) (by rw [i0 _ r (by simp [z]), i0 _ _ (by simp)]) _ _ _
        · exact ax s h r (by rw [(ku i id _ r e h1 rfl).1.2]; exact e) _ _ (by simp [z]) (by simp [z])
  | runIowqRetry i a w =>
    simp only [stepRw]; split
    · exact h
    · rename_i r e; split
      · exact h
      · rename_i z; have z : r.phase = .queuedIowq := by simpa [bne, bp] using z
        split
        · exact up s h i r e _ (by rfl) (fun w => ⟨w.1, w.2.1, w.2.2.1, fun k => (by cases k), fun k => (by cases k)⟩) (by rfl) _ _ _ (by rfl) (by rw [i0 _ r (by simp [z]), i0 _ _ (by simp)]) (by rw [i0 _ r (by simp [z]), i1 _ _ (by rfl)]) _ _ _
        · exact ax s h r (by rw [(ku i id _ r e h1 rfl).1.2]; exact e) _ _ (by simp [z]) (by simp [z])
theorem cA (s : RwState) (r : RwReq) (av : Nat) (h : ValidRw s) (a : r ∈ s.reqs) (p : r.phase = .pendingNowait) : (stepRw s (.tryNowait r.reqId av true)).nowaitEagainCount = s.nowaitEagainCount + 1 ∧ (stepRw s (.tryNowait r.reqId av true)).iowqFallbackCount = s.iowqFallbackCount + 1 ∧ (stepRw s (.tryNowait r.reqId av true)).totalDoneBytes = s.totalDoneBytes ∧ ∃ x ∈ (stepRw s (.tryNowait r.reqId av true)).reqs, x.reqId = r.reqId ∧ x.phase = .queuedIowq ∧ x.retriedOnIowq = true ∧ x.curOffset = r.curOffset ∧ x.remaining = r.remaining := by
  simp only [stepRw, mf _ h.1 r a, p, q1, Bool.false_eq_true, if_false, if_true]
  exact ⟨trivial, trivial, trivial, _, (ku _ (fun x => { x with phase := .queuedIowq, retriedOnIowq := true }) _ r (mf _ h.1 r a) h.1 rfl).2.2.2.2.2.1, rfl, rfl, rfl, rfl, rfl⟩
theorem cB (s : RwState) (r : RwReq) (av : Nat) (h : ValidRw s) (a : r ∈ s.reqs) (p : r.phase = .pendingNowait) (c : 0 < av) (d : av < r.remaining) : (stepRw s (.tryNowait r.reqId av false)).totalDoneBytes = s.totalDoneBytes + av ∧ (stepRw s (.tryNowait r.reqId av false)).iowqFallbackCount = s.iowqFallbackCount + 1 ∧ ∃ x ∈ (stepRw s (.tryNowait r.reqId av false)).reqs, x.reqId = r.reqId ∧ x.phase = .queuedIowq ∧ x.curOffset = r.curOffset + av ∧ x.doneBytes = av ∧ x.remaining = r.remaining - av ∧ x.shortRetryCount = 1 := by
  have m : Nat.min av r.remaining = av := Nat.min_eq_left (Nat.le_of_lt d); have w := (h.2.2.2.2.2.2 r a).2.2.2.2 p
  have n1 : (av == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  have n2 : (av == r.remaining) = false := by simp only [beq_eq_false_iff_ne]; omega
  simp only [stepRw, mf _ h.1 r a, p, q1, Bool.false_eq_true, if_false, applyXfer, m, n1, n2, if_true]
  exact ⟨trivial, trivial, _, (ku _ _ _ r (mf _ h.1 r a) h.1 rfl).2.2.2.2.2.1, rfl, rfl, rfl, by (try dsimp only); omega, rfl, by (try dsimp only); omega⟩
theorem cC (s : RwState) (r : RwReq) (av : Nat) (b : Bool) (h : ValidRw s) (a : r ∈ s.reqs) (p : r.phase = .completed ∨ r.phase = .failed) : (stepRw s (.tryNowait r.reqId av b)).reqs = s.reqs ∧ (stepRw s (.runIowqRetry r.reqId av b)).reqs = s.reqs := by
  simp only [stepRw, mf _ h.1 r a]; rcases p with p | p <;> rw [p] <;> exact ⟨rfl, rfl⟩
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
--nohint q1
--nohint I
--nohint s3
--nohint i1
--nohint i0
--nohint B
--nohint sl
--nohint up
--nohint ax
--nohint cA
--nohint cB
--nohint cC



theorem run_ok (ops : List RwOp) : ∀ s, ValidRw s → ValidRw (runRw s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidRw (initRw ) := by
  first | (simp [ValidRw, initRw, NoDupNat, getRw, updateRw, sumTotalLen, sumDoneBytes, countPhase, applyXfer, getRw_mem, getRw_none, getRw_isNone, updateRw_mem, updateRw_same, updateRw_other, sumTotalLen_updateRw, sumDoneBytes_updateRw, sumTotalLen_getRw_le, sumDoneBytes_getRw_le, updateRw_length, sumTotalLen_append, sumDoneBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getRw_gs, getRw_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumTotalLen_app_add, sumDoneBytes_app_add, countPhase_app_add, countPhase_updateRw, countPhase_getRw_ge, NoDupNat_reqId_ap_id, NoDupNat_reqId_updateRw_id, sumTotalLen_getRw_fle, sumDoneBytes_getRw_fle, countPhase_getRw_fle, updateRw_yw, updateRw_getRw_fs, updateRw_getRw_fo, updateRw_NoDupNat_yk, getRw_pk]; done) | grind [ValidRw, initRw, NoDupNat, getRw, updateRw, sumTotalLen, sumDoneBytes, countPhase, applyXfer, getRw_mem, getRw_none, getRw_isNone, updateRw_mem, updateRw_same, updateRw_other, sumTotalLen_updateRw, sumDoneBytes_updateRw, sumTotalLen_getRw_le, sumDoneBytes_getRw_le, updateRw_length, sumTotalLen_append, sumDoneBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getRw_gs, getRw_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumTotalLen_app_add, sumDoneBytes_app_add, countPhase_app_add, countPhase_updateRw, countPhase_getRw_ge, NoDupNat_reqId_ap_id, NoDupNat_reqId_updateRw_id, sumTotalLen_getRw_fle, sumDoneBytes_getRw_fle, countPhase_getRw_fle, updateRw_yw, updateRw_getRw_fs, updateRw_getRw_fo, updateRw_NoDupNat_yk, getRw_pk] | (simp [ValidRw, initRw, NoDupNat, getRw, updateRw, sumTotalLen, sumDoneBytes, countPhase, applyXfer, getRw_mem, getRw_none, getRw_isNone, updateRw_mem, updateRw_same, updateRw_other, sumTotalLen_updateRw, sumDoneBytes_updateRw, sumTotalLen_getRw_le, sumDoneBytes_getRw_le, updateRw_length, sumTotalLen_append, sumDoneBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getRw_gs, getRw_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumTotalLen_app_add, sumDoneBytes_app_add, countPhase_app_add, countPhase_updateRw, countPhase_getRw_ge, NoDupNat_reqId_ap_id, NoDupNat_reqId_updateRw_id, sumTotalLen_getRw_fle, sumDoneBytes_getRw_fle, countPhase_getRw_fle, updateRw_yw, updateRw_getRw_fs, updateRw_getRw_fo, updateRw_NoDupNat_yk, getRw_pk]; omega)
theorem reach_ok  (ops : List RwOp) : ValidRw (runRw (initRw ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runRw (initRw ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRw, initRw, NoDupNat, getRw, updateRw, sumTotalLen, sumDoneBytes, countPhase, applyXfer, getRw_mem, getRw_none, getRw_isNone, updateRw_mem, updateRw_same, updateRw_other, sumTotalLen_updateRw, sumDoneBytes_updateRw, sumTotalLen_getRw_le, sumDoneBytes_getRw_le, updateRw_length, sumTotalLen_append, sumDoneBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getRw_gs, getRw_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumTotalLen_app_add, sumDoneBytes_app_add, countPhase_app_add, countPhase_updateRw, countPhase_getRw_ge, NoDupNat_reqId_ap_id, NoDupNat_reqId_updateRw_id, sumTotalLen_getRw_fle, sumDoneBytes_getRw_fle, countPhase_getRw_fle, updateRw_yw, updateRw_getRw_fs, updateRw_getRw_fo, updateRw_NoDupNat_yk, getRw_pk]; done) | grind [ValidRw, initRw, NoDupNat, getRw, updateRw, sumTotalLen, sumDoneBytes, countPhase, applyXfer, getRw_mem, getRw_none, getRw_isNone, updateRw_mem, updateRw_same, updateRw_other, sumTotalLen_updateRw, sumDoneBytes_updateRw, sumTotalLen_getRw_le, sumDoneBytes_getRw_le, updateRw_length, sumTotalLen_append, sumDoneBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getRw_gs, getRw_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumTotalLen_app_add, sumDoneBytes_app_add, countPhase_app_add, countPhase_updateRw, countPhase_getRw_ge, NoDupNat_reqId_ap_id, NoDupNat_reqId_updateRw_id, sumTotalLen_getRw_fle, sumDoneBytes_getRw_fle, countPhase_getRw_fle, updateRw_yw, updateRw_getRw_fs, updateRw_getRw_fo, updateRw_NoDupNat_yk, getRw_pk] | (simp [ValidRw, initRw, NoDupNat, getRw, updateRw, sumTotalLen, sumDoneBytes, countPhase, applyXfer, getRw_mem, getRw_none, getRw_isNone, updateRw_mem, updateRw_same, updateRw_other, sumTotalLen_updateRw, sumDoneBytes_updateRw, sumTotalLen_getRw_le, sumDoneBytes_getRw_le, updateRw_length, sumTotalLen_append, sumDoneBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getRw_gs, getRw_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumTotalLen_app_add, sumDoneBytes_app_add, countPhase_app_add, countPhase_updateRw, countPhase_getRw_ge, NoDupNat_reqId_ap_id, NoDupNat_reqId_updateRw_id, sumTotalLen_getRw_fle, sumDoneBytes_getRw_fle, countPhase_getRw_fle, updateRw_yw, updateRw_getRw_fs, updateRw_getRw_fo, updateRw_NoDupNat_yk, getRw_pk]; omega))
  · rename_i h a p; exact (cA _ _ _ h a p).1
  · rename_i h a p; exact (cA _ _ _ h a p).2.1
  · rename_i h a p; exact (cA _ _ _ h a p).2.2.1
  · rename_i h a p; exact (cA _ _ _ h a p).2.2.2
  · rename_i h a p c d; exact (cB _ _ _ h a p c d).1
  · rename_i h a p c d; exact (cB _ _ _ h a p c d).2.1
  · rename_i h a p c d; exact (cB _ _ _ h a p c d).2.2
  · rename_i h a p; exact (cC _ _ _ _ h a p).1
  · rename_i h a p; exact (cC _ _ _ _ h a p).2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
