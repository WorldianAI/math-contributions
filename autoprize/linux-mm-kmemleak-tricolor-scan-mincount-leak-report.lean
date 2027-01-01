/-
  AutoPrize (autoprize.org), problem linux-mm-kmemleak-tricolor-scan-mincount-leak-report
  Accepted 2026-12-31, proof id 60163, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findObj_mem (k : Nat) (l : List KmemObj) (e : KmemObj) (h : findObj k l = some e) : e ∈ l ∧ e.objId = k := by
  induction l <;> first | grind [findObj] | grind (splits := 20) [findObj, Option.isSome]
theorem findObj_none (k : Nat) (l : List KmemObj) (h : findObj k l = none) : ∀ e ∈ l, e.objId ≠ k := by
  induction l <;> first | grind [findObj] | grind (splits := 20) [findObj, Option.isSome]
theorem findObj_isNone (k : Nat) (l : List KmemObj) (h : (findObj k l).isSome = false) : findObj k l = none := by
  induction l <;> first | grind [findObj, Option.isSome] | grind (splits := 20) [findObj, Option.isSome, Option.isSome]
theorem findObj_uniq (l : List KmemObj) (e : KmemObj) (hn : NoDupObjs l) (h : e ∈ l) : findObj e.objId l = some e := by
  induction l <;> first | grind [findObj, NoDupObjs] | grind (splits := 20) [findObj, NoDupObjs, Option.isSome]
theorem updObj_mem (k : Nat) (fn : KmemObj → KmemObj) (l : List KmemObj) (x : KmemObj) (h : x ∈ updObj k fn l) : x ∈ l ∨ ∃ e, findObj k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findObj, updObj] | grind (splits := 20) [findObj, updObj, Option.isSome]
theorem updObj_same (k : Nat) (fn : KmemObj → KmemObj) (l : List KmemObj) (hf : ∀ e, (fn e).objId = e.objId) : findObj k (updObj k fn l) = (findObj k l).map fn := by
  induction l <;> first | grind [findObj, updObj] | grind (splits := 20) [findObj, updObj, Option.isSome]
theorem updObj_other (k j : Nat) (fn : KmemObj → KmemObj) (l : List KmemObj) (hf : ∀ e, (fn e).objId = e.objId) (h : j ≠ k) : findObj j (updObj k fn l) = findObj j l := by
  induction l <;> first | grind [findObj, updObj] | grind (splits := 20) [findObj, updObj, Option.isSome]
theorem updObj_memk (k : Nat) (fn : KmemObj → KmemObj) (l : List KmemObj) (x : KmemObj) (hf : ∀ e, (fn e).objId = e.objId) (hn : NoDupObjs l) (h : x ∈ updObj k fn l) : (x ∈ l ∧ x.objId ≠ k) ∨ ∃ e, findObj k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findObj, updObj, NoDupObjs, updObj_mem, findObj_mem] | grind (splits := 20) [findObj, updObj, NoDupObjs, updObj_mem, findObj_mem, Option.isSome]
theorem countWhite_updObj (k : Nat) (fn : KmemObj → KmemObj) (l : List KmemObj) (e : KmemObj) (h : findObj k l = some e) : countWhite (updObj k fn l) + ((if e.color == .white then 1 else 0)) = countWhite l + ((if (fn e).color == .white then 1 else 0)) := by
  induction l <;> first | grind [findObj, updObj, countWhite] | grind (splits := 20) [findObj, updObj, countWhite, Option.isSome]
theorem countWhite_findObj_le (k : Nat) (l : List KmemObj) (e : KmemObj) (h : findObj k l = some e) : ((if e.color == .white then 1 else 0)) ≤ countWhite l := by
  induction l <;> first | grind [findObj, countWhite] | grind (splits := 20) [findObj, countWhite, Option.isSome]
theorem updObj_length (k : Nat) (fn : KmemObj → KmemObj) (l : List KmemObj) : (updObj k fn l).length = l.length := by
  induction l <;> first | grind [updObj] | grind (splits := 20) [updObj, Option.isSome]
theorem NoDupObjs_updObj (k : Nat) (fn : KmemObj → KmemObj) (l : List KmemObj) (hf : ∀ e, (fn e).objId = e.objId) (h : NoDupObjs l) : NoDupObjs (updObj k fn l) := by
  induction l <;> first | grind [updObj, NoDupObjs, findObj_mem, updObj_mem] | grind (splits := 20) [updObj, NoDupObjs, findObj_mem, updObj_mem, Option.isSome]
theorem countWhite_append (l m : List KmemObj) : countWhite (l ++ m) = countWhite l + countWhite m := by
  induction l <;> first | grind [countWhite] | grind (splits := 20) [countWhite, Option.isSome]
theorem NoDupObjs_append (l : List KmemObj) (a : KmemObj) (h : NoDupObjs l) (h2 : ∀ x ∈ l, x.objId ≠ a.objId) : NoDupObjs (l ++ [a]) := by
  induction l <;> first | grind [NoDupObjs] | grind (splits := 20) [NoDupObjs, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem resetForScan_len_le  (l : List KmemObj) : (resetForScan  l).length ≤ l.length := by
  induction l <;> first | grind [resetForScan] | grind (splits := 20) [resetForScan, Option.isSome]
theorem resetForScan_len_eq  (l : List KmemObj) : (resetForScan  l).length = l.length := by
  induction l <;> first | grind [resetForScan] | grind (splits := 20) [resetForScan, Option.isSome]
theorem resetForScan_key  (l : List KmemObj) (x : KmemObj) (h : x ∈ resetForScan  l) : ∃ y ∈ l, y.objId = x.objId := by
  induction l <;> first | grind [resetForScan] | grind (splits := 20) [resetForScan, Option.isSome]
theorem NoDupObjs_resetForScan_p  (l : List KmemObj) (h : NoDupObjs l) : NoDupObjs (resetForScan  l) := by
  induction l <;> first | grind [resetForScan, NoDupObjs, resetForScan_key] | grind (splits := 20) [resetForScan, NoDupObjs, resetForScan_key, Option.isSome]
theorem reportWhiteObjs_len_le  (l : List KmemObj) : (reportWhiteObjs  l).length ≤ l.length := by
  induction l <;> first | grind [reportWhiteObjs] | grind (splits := 20) [reportWhiteObjs, Option.isSome]
theorem reportWhiteObjs_len_eq  (l : List KmemObj) : (reportWhiteObjs  l).length = l.length := by
  induction l <;> first | grind [reportWhiteObjs] | grind (splits := 20) [reportWhiteObjs, Option.isSome]
theorem countWhite_reportWhiteObjs_eq  (l : List KmemObj) : countWhite (reportWhiteObjs  l) = countWhite l := by
  induction l <;> first | grind [reportWhiteObjs, countWhite] | grind (splits := 20) [reportWhiteObjs, countWhite, Option.isSome]
theorem countWhite_reportWhiteObjs_le  (l : List KmemObj) : countWhite (reportWhiteObjs  l) ≤ countWhite l := by
  induction l <;> first | grind [reportWhiteObjs, countWhite] | grind (splits := 20) [reportWhiteObjs, countWhite, Option.isSome]
theorem reportWhiteObjs_key  (l : List KmemObj) (x : KmemObj) (h : x ∈ reportWhiteObjs  l) : ∃ y ∈ l, y.objId = x.objId := by
  induction l <;> first | grind [reportWhiteObjs] | grind (splits := 20) [reportWhiteObjs, Option.isSome]
theorem NoDupObjs_reportWhiteObjs_p  (l : List KmemObj) (h : NoDupObjs l) : NoDupObjs (reportWhiteObjs  l) := by
  induction l <;> first | grind [reportWhiteObjs, NoDupObjs, reportWhiteObjs_key] | grind (splits := 20) [reportWhiteObjs, NoDupObjs, reportWhiteObjs_key, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupObjs_cat_objId (l m : List KmemObj) : NoDupObjs (l ++ m) ↔ NoDupObjs l ∧ NoDupObjs m ∧ ∀ x ∈ l, ∀ y ∈ m, x.objId ≠ y.objId := by
  induction l <;> first | grind [NoDupObjs] | grind (splits := 20) [NoDupObjs, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem hasNat_iff (k : Nat) (l : List Nat) : hasNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem findObj_gs (id : Nat) (l : List KmemObj) (x : KmemObj) (h : findObj id l = some x) : x ∈ l ∧ (x.objId == id) := by
  induction l <;> first | grind [findObj] | grind (splits := 20) [findObj, Option.isSome]
theorem findObj_gn (id : Nat) (l : List KmemObj) (h : findObj id l = none) : ∀ x ∈ l, ¬(x.objId == id) := by
  induction l <;> first | grind [findObj] | grind (splits := 20) [findObj, Option.isSome]
theorem hasGray_gx  (l : List KmemObj) : hasGray  l = true ↔ ∃ x ∈ l, ((x.color == .gray)) := by
  induction l <;> first | grind [hasGray] | grind (splits := 20) [hasGray, Option.isSome]
theorem hasNat_app_or (x : Nat) (l m : List Nat) : hasNat x (l ++ m) = (hasNat x l || hasNat x m) := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasGray_app_or  (l m : List KmemObj) : hasGray  (l ++ m) = (hasGray  l || hasGray  m) := by
  induction l <;> first | grind [hasGray] | grind (splits := 20) [hasGray, Option.isSome]
theorem countWhite_app_add  (l m : List KmemObj) : countWhite  (l ++ m) = countWhite  l + countWhite  m := by
  induction l <;> first | grind [countWhite] | grind (splits := 20) [countWhite, Option.isSome]
theorem countBlackRefsTo_app_add (target : Nat) (l m : List KmemObj) : countBlackRefsTo target (l ++ m) = countBlackRefsTo target l + countBlackRefsTo target m := by
  induction l <;> first | grind [countBlackRefsTo] | grind (splits := 20) [countBlackRefsTo, Option.isSome]
theorem countBlackRefsTo_updObj (target : Nat) (k : Nat) (fn : KmemObj → KmemObj) (l : List KmemObj) (e : KmemObj) (h : findObj k l = some e) : countBlackRefsTo target (updObj k fn l) + ((if e.color == .black && hasNat target e.refs then 1 else 0)) = countBlackRefsTo target l + ((if (fn e).color == .black && hasNat target (fn e).refs then 1 else 0)) := by
  induction l <;> first | grind [findObj, updObj, countBlackRefsTo] | grind (splits := 20) [findObj, updObj, countBlackRefsTo, Option.isSome]
theorem countBlackRefsTo_findObj_ge (target : Nat) (k : Nat) (l : List KmemObj) (e : KmemObj) (h : findObj k l = some e) : ((if e.color == .black && hasNat target e.refs then 1 else 0)) ≤ countBlackRefsTo target l := by
  induction l <;> first | grind [findObj, countBlackRefsTo] | grind (splits := 20) [findObj, countBlackRefsTo, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupObjs_n_hh (l : List KmemObj) : (NoDupObjs l) ↔ (l.map (·.objId)).Nodup := by
  induction l with
  | nil => simp [NoDupObjs]
  | cons a0 t ih => simp only [NoDupObjs, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupObjs_ap_id (a : KmemObj) (l : List KmemObj) (h : NoDupObjs l) (h2 : ∀ x ∈ l, x.objId ≠ a.objId) : NoDupObjs (l ++ [a]) := by
  rw [NoDupObjs_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updObj_objId_s_hh (id : Nat) (fn : KmemObj → KmemObj) (l : List KmemObj) (hf_fn : ∀ x, (fn x).objId = x.objId) : ((updObj id fn l).map (·.objId)).Sublist (l.map (·.objId)) := by
  induction l with
  | nil => simp [updObj]
  | cons a0 t ih =>
    simp only [updObj, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupObjs_updObj_id (id : Nat) (fn : KmemObj → KmemObj) (l : List KmemObj) (hf_fn : ∀ x, (fn x).objId = x.objId) (h : NoDupObjs l) : NoDupObjs (updObj id fn l) := by
  rw [NoDupObjs_n_hh] at h ⊢; exact h.sublist (updObj_objId_s_hh id fn l hf_fn)
theorem resetForScan_objId_s_hh  (l : List KmemObj) : ((resetForScan l).map (·.objId)).Sublist (l.map (·.objId)) := by
  induction l with
  | nil => simp [resetForScan]
  | cons a0 t ih =>
    simp only [resetForScan, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupObjs_resetForScan_id  (l : List KmemObj) (h : NoDupObjs l) : NoDupObjs (resetForScan l) := by
  rw [NoDupObjs_n_hh] at h ⊢; exact h.sublist (resetForScan_objId_s_hh  l)
theorem reportWhiteObjs_objId_s_hh  (l : List KmemObj) : ((reportWhiteObjs l).map (·.objId)).Sublist (l.map (·.objId)) := by
  induction l with
  | nil => simp [reportWhiteObjs]
  | cons a0 t ih =>
    simp only [reportWhiteObjs, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupObjs_reportWhiteObjs_id  (l : List KmemObj) (h : NoDupObjs l) : NoDupObjs (reportWhiteObjs l) := by
  rw [NoDupObjs_n_hh] at h ⊢; exact h.sublist (reportWhiteObjs_objId_s_hh  l)
theorem countWhite_findObj_fle  (k0 : Nat) (l0 : List KmemObj) (e0 : KmemObj) (h : findObj k0 l0 = some e0) : (if e0.color == .white then 1 else 0) ≤ countWhite l0 := by
  induction l0 with
  | nil => simp [findObj] at h
  | cons a0 t0 ih =>
    simp only [findObj] at h; split at h
    · cases h; simp only [countWhite]; omega
    · have := ih h; simp only [countWhite]; omega
theorem countBlackRefsTo_findObj_fle (target : Nat) (k0 : Nat) (l0 : List KmemObj) (e0 : KmemObj) (h : findObj k0 l0 = some e0) : (if e0.color == .black && hasNat target e0.refs then 1 else 0) ≤ countBlackRefsTo target l0 := by
  induction l0 with
  | nil => simp [findObj] at h
  | cons a0 t0 ih =>
    simp only [findObj] at h; split at h
    · cases h; simp only [countBlackRefsTo]; omega
    · have := ih h; simp only [countBlackRefsTo]; omega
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
theorem NoDupNat_KmemObj_objId_uq_hh (l : List KmemObj) (hn : NoDupNat (l.map (·.objId))) (x y : KmemObj) (hx : x ∈ l) (hy : y ∈ l) (e : x.objId = y.objId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_KmemObj_objId_ax_hh (l : List KmemObj) (a : KmemObj) (hn : NoDupNat (l.map (·.objId))) (h : ∀ y ∈ l, y.objId ≠ a.objId) : NoDupNat ((l ++ [a]).map (·.objId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupObjs_KmemObj_objId_uq_hh (l : List KmemObj) (hn : NoDupObjs l) (x y : KmemObj) (hx : x ∈ l) (hy : y ∈ l) (e : x.objId = y.objId) : x = y := by
  rw [NoDupObjs_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updObj_yw (id0 : Nat) (fn0 : KmemObj → KmemObj) (l : List KmemObj) (x : KmemObj) (h : x ∈ updObj id0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.objId = id0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updObj] at h
  | cons a0 t ih => simp only [updObj] at h; grind
theorem updObj_yz_hh (id0 : Nat) (fn0 : KmemObj → KmemObj) (l : List KmemObj) (h : ∀ y ∈ l, y.objId ≠ id0) : updObj id0 fn0 l = l := by
  induction l with
  | nil => simp [updObj]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updObj, *]
theorem updObj_objId_yk_hh (id0 : Nat) (fn0 : KmemObj → KmemObj) (l : List KmemObj) (hf : ∀ y, (fn0 y).objId = y.objId) (hn : (l.map (·.objId)).Nodup) (x : KmemObj) (h : x ∈ updObj id0 fn0 l) : (x ∈ l ∧ x.objId ≠ id0) ∨ ∃ y ∈ l, y.objId = id0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updObj] at h
  | cons a0 t ih => have hz := updObj_yz_hh id0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updObj] at h; grind
theorem countWhite_updObj_ym_hh  (id0 : Nat) (fn0 : KmemObj → KmemObj) (l : List KmemObj) (e : KmemObj) (hn : (l.map (·.objId)).Nodup) (hm : e ∈ l) (hk : e.objId = id0) : countWhite  (updObj id0 fn0 l) + countWhite  [e] = countWhite  l + countWhite  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updObj_yz_hh id0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updObj, countWhite, w, hk]; try omega
    · have := i g; have c : ¬ (a0.objId = id0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updObj, countWhite, c] at *; omega
theorem countWhite_updObj_NoDupNat_yp_hh  (id0 : Nat) (fn0 : KmemObj → KmemObj) (l : List KmemObj) (e : KmemObj) (hn : NoDupNat (l.map (·.objId))) (hm : e ∈ l) (hk : e.objId = id0) : countWhite  (updObj id0 fn0 l) + countWhite  [e] = countWhite  l + countWhite  [fn0 e] := by
  rw [NoDupNat_n_hh] at hn; exact countWhite_updObj_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countWhite_updObj_NoDupNat_yp_hh => countWhite  (updObj id0 fn0 l), e ∈ l
theorem countWhite_updObj_NoDupObjs_yp_hh  (id0 : Nat) (fn0 : KmemObj → KmemObj) (l : List KmemObj) (e : KmemObj) (hn : NoDupObjs l) (hm : e ∈ l) (hk : e.objId = id0) : countWhite  (updObj id0 fn0 l) + countWhite  [e] = countWhite  l + countWhite  [fn0 e] := by
  rw [NoDupObjs_n_hh] at hn; exact countWhite_updObj_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countWhite_updObj_NoDupObjs_yp_hh => countWhite  (updObj id0 fn0 l), e ∈ l
theorem countBlackRefsTo_updObj_ym_hh (target0 : Nat) (id0 : Nat) (fn0 : KmemObj → KmemObj) (l : List KmemObj) (e : KmemObj) (hn : (l.map (·.objId)).Nodup) (hm : e ∈ l) (hk : e.objId = id0) : countBlackRefsTo target0 (updObj id0 fn0 l) + countBlackRefsTo target0 [e] = countBlackRefsTo target0 l + countBlackRefsTo target0 [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updObj_yz_hh id0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updObj, countBlackRefsTo, w, hk]; try omega
    · have := i g; have c : ¬ (a0.objId = id0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updObj, countBlackRefsTo, c] at *; omega
theorem countBlackRefsTo_updObj_NoDupNat_yp_hh (target0 : Nat) (id0 : Nat) (fn0 : KmemObj → KmemObj) (l : List KmemObj) (e : KmemObj) (hn : NoDupNat (l.map (·.objId))) (hm : e ∈ l) (hk : e.objId = id0) : countBlackRefsTo target0 (updObj id0 fn0 l) + countBlackRefsTo target0 [e] = countBlackRefsTo target0 l + countBlackRefsTo target0 [fn0 e] := by
  rw [NoDupNat_n_hh] at hn; exact countBlackRefsTo_updObj_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countBlackRefsTo_updObj_NoDupNat_yp_hh => countBlackRefsTo target0 (updObj id0 fn0 l), e ∈ l
theorem countBlackRefsTo_updObj_NoDupObjs_yp_hh (target0 : Nat) (id0 : Nat) (fn0 : KmemObj → KmemObj) (l : List KmemObj) (e : KmemObj) (hn : NoDupObjs l) (hm : e ∈ l) (hk : e.objId = id0) : countBlackRefsTo target0 (updObj id0 fn0 l) + countBlackRefsTo target0 [e] = countBlackRefsTo target0 l + countBlackRefsTo target0 [fn0 e] := by
  rw [NoDupObjs_n_hh] at hn; exact countBlackRefsTo_updObj_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countBlackRefsTo_updObj_NoDupObjs_yp_hh => countBlackRefsTo target0 (updObj id0 fn0 l), e ∈ l
theorem updObj_findObj_fs (id0 : Nat) (fn0 : KmemObj → KmemObj) (l : List KmemObj) (hf : ∀ y, (fn0 y).objId = y.objId) : findObj id0 (updObj id0 fn0 l) = (findObj id0 l).map fn0 := by
  induction l with
  | nil => simp [updObj, findObj]
  | cons a0 t ih => by_cases c : a0.objId = id0 <;> simp [updObj, findObj, c, hf, ih]
theorem updObj_findObj_fo (id0 : Nat) (fn0 : KmemObj → KmemObj) (l : List KmemObj) (j : Nat) (hf : ∀ y, (fn0 y).objId = y.objId) (hj : j ≠ id0) : findObj j (updObj id0 fn0 l) = findObj j l := by
  induction l with
  | nil => simp [updObj, findObj]
  | cons a0 t ih => by_cases c : a0.objId = id0 <;> by_cases c2 : a0.objId = j <;> first | (simp [updObj, findObj, c, c2, hf, ih]; done) | (simp [updObj, findObj, c, c2, hf, ih] <;> simp_all; done) | grind [updObj, findObj]
theorem updObj_NoDupNat_yi_hh (id0 : Nat) (fn0 : KmemObj → KmemObj) (l : List KmemObj) (y : KmemObj) (hn : NoDupNat (l.map (·.objId))) (h : y ∈ l) : (y ∈ updObj id0 fn0 l ∧ y.objId ≠ id0) ∨ (fn0 y ∈ updObj id0 fn0 l ∧ y.objId = id0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updObj_yz_hh id0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.objId = id0
      · exact Or.inr ⟨by simp [updObj, c], c⟩
      · exact Or.inl ⟨by simp [updObj, c], c⟩
    · by_cases c : a0.objId = id0
      · have e : y.objId ≠ id0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updObj, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updObj, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updObj, c, q.1], q.2⟩
grind_pattern updObj_NoDupNat_yi_hh => updObj id0 fn0 l, y ∈ l
theorem updObj_NoDupObjs_yi_hh (id0 : Nat) (fn0 : KmemObj → KmemObj) (l : List KmemObj) (y : KmemObj) (hn : NoDupObjs l) (h : y ∈ l) : (y ∈ updObj id0 fn0 l ∧ y.objId ≠ id0) ∨ (fn0 y ∈ updObj id0 fn0 l ∧ y.objId = id0) := by
  rw [NoDupObjs_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updObj_yz_hh id0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.objId = id0
      · exact Or.inr ⟨by simp [updObj, c], c⟩
      · exact Or.inl ⟨by simp [updObj, c], c⟩
    · by_cases c : a0.objId = id0
      · have e : y.objId ≠ id0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updObj, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updObj, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updObj, c, q.1], q.2⟩
grind_pattern updObj_NoDupObjs_yi_hh => updObj id0 fn0 l, y ∈ l
theorem updObj_NoDupNat_ye_hh (id0 : Nat) (fn0 : KmemObj → KmemObj) (l : List KmemObj) (e x : KmemObj) (hf : ∀ y, (fn0 y).objId = y.objId) (hn : NoDupNat (l.map (·.objId))) (hm : e ∈ l) (hk : e.objId = id0) (h : x ∈ updObj id0 fn0 l) : (x ∈ l ∧ x.objId ≠ id0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updObj_objId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_KmemObj_objId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updObj_NoDupNat_ye_hh => x ∈ updObj id0 fn0 l, e ∈ l
theorem updObj_NoDupObjs_ye_hh (id0 : Nat) (fn0 : KmemObj → KmemObj) (l : List KmemObj) (e x : KmemObj) (hf : ∀ y, (fn0 y).objId = y.objId) (hn : NoDupObjs l) (hm : e ∈ l) (hk : e.objId = id0) (h : x ∈ updObj id0 fn0 l) : (x ∈ l ∧ x.objId ≠ id0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupObjs_n_hh] at q
  rcases updObj_objId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupObjs_KmemObj_objId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updObj_NoDupObjs_ye_hh => x ∈ updObj id0 fn0 l, e ∈ l
theorem updObj_NoDupNat_yk (id0 : Nat) (fn0 : KmemObj → KmemObj) (l : List KmemObj) (hf : ∀ y, (fn0 y).objId = y.objId) (hn : NoDupNat (l.map (·.objId))) (x : KmemObj) (h : x ∈ updObj id0 fn0 l) : (x ∈ l ∧ x.objId ≠ id0) ∨ ∃ y ∈ l, y.objId = id0 ∧ x = fn0 y := by
  rw [NoDupNat_n_hh] at hn; exact updObj_objId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem updObj_NoDupObjs_yk (id0 : Nat) (fn0 : KmemObj → KmemObj) (l : List KmemObj) (hf : ∀ y, (fn0 y).objId = y.objId) (hn : NoDupObjs l) (x : KmemObj) (h : x ∈ updObj id0 fn0 l) : (x ∈ l ∧ x.objId ≠ id0) ∨ ∃ y ∈ l, y.objId = id0 ∧ x = fn0 y := by
  rw [NoDupObjs_n_hh] at hn; exact updObj_objId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findObj_pk_hh (id0 : Nat) (l : List KmemObj) (e : KmemObj) (h : findObj id0 l = some e) : e ∈ l ∧ (e.objId == id0) := by
  induction l generalizing e with
  | nil => simp [findObj] at h
  | cons a0 t ih => first | grind [findObj] | (simp only [findObj] at h; (repeat' split at h) <;> grind)
grind_pattern findObj_pk_hh => findObj id0 l, some e
theorem findObj_pk (id0 : Nat) (l : List KmemObj) (e : KmemObj) (h : findObj id0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findObj] at h
  | cons a0 t ih => first | grind [findObj] | (simp only [findObj] at h; (repeat' split at h) <;> grind)
theorem countWhite_ml_hh  (l : List KmemObj) (e : KmemObj) (h : e ∈ l) : countWhite  [e] ≤ countWhite  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countWhite]; omega
                    · have := ih g; simp only [countWhite] at *; omega
grind_pattern countWhite_ml_hh => countWhite  l, e ∈ l
theorem countBlackRefsTo_ml_hh (target0 : Nat) (l : List KmemObj) (e : KmemObj) (h : e ∈ l) : countBlackRefsTo target0 [e] ≤ countBlackRefsTo target0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countBlackRefsTo]; omega
                    · have := ih g; simp only [countBlackRefsTo] at *; omega
grind_pattern countBlackRefsTo_ml_hh => countBlackRefsTo target0 l, e ∈ l
theorem countBlackRefsTo_resetForScan_lx_hh (target1 : Nat)  (l : List KmemObj) : countBlackRefsTo target1 (resetForScan l) ≤ countBlackRefsTo target1 l := by
  induction l with
  | nil => simp [resetForScan, countBlackRefsTo]
  | cons a0 t ih => simp only [resetForScan, countBlackRefsTo]; (repeat' split) <;> simp_all [countBlackRefsTo] <;> omega
grind_pattern countBlackRefsTo_resetForScan_lx_hh => countBlackRefsTo target1 (resetForScan l)
theorem countWhite_reportWhiteObjs_lx_hh   (l : List KmemObj) : countWhite  (reportWhiteObjs l) ≤ countWhite  l := by
  induction l with
  | nil => simp [reportWhiteObjs, countWhite]
  | cons a0 t ih => simp only [reportWhiteObjs, countWhite]; (repeat' split) <;> simp_all [countWhite] <;> omega
grind_pattern countWhite_reportWhiteObjs_lx_hh => countWhite  (reportWhiteObjs l)
theorem countBlackRefsTo_reportWhiteObjs_lx_hh (target1 : Nat)  (l : List KmemObj) : countBlackRefsTo target1 (reportWhiteObjs l) ≤ countBlackRefsTo target1 l := by
  induction l with
  | nil => simp [reportWhiteObjs, countBlackRefsTo]
  | cons a0 t ih => simp only [reportWhiteObjs, countBlackRefsTo]; (repeat' split) <;> simp_all [countBlackRefsTo] <;> omega
grind_pattern countBlackRefsTo_reportWhiteObjs_lx_hh => countBlackRefsTo target1 (reportWhiteObjs l)
theorem NoDupNat_pw_hh (l : List Nat) : NoDupNat l ↔ l.Pairwise (fun uu vv => uu ≠ vv) := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => first | (simp only [NoDupNat, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupNat]
    | cons c u =>
      simp only [NoDupNat] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupNat_sl_hh (l m : List Nat) (h : m.Sublist l) (h2 : NoDupNat l) : NoDupNat m := by
  rw [NoDupNat_pw_hh] at *; exact h2.sublist h
theorem NoDupNat_tail_sq (l : List Nat) (h : NoDupNat l) : NoDupNat l.tail := NoDupNat_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupNat_dropLast_sq (l : List Nat) (h : NoDupNat l) : NoDupNat l.dropLast := NoDupNat_sl_hh _ _ (List.dropLast_sublist _) h
theorem NoDupObjs_pw_hh (l : List KmemObj) : NoDupObjs l ↔ l.Pairwise (fun uu vv => uu.objId ≠ vv.objId) := by
  induction l with
  | nil => simp [NoDupObjs]
  | cons a t ih => first | (simp only [NoDupObjs, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupObjs]
    | cons c u =>
      simp only [NoDupObjs] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupObjs_sl_hh (l m : List KmemObj) (h : m.Sublist l) (h2 : NoDupObjs l) : NoDupObjs m := by
  rw [NoDupObjs_pw_hh] at *; exact h2.sublist h
theorem NoDupObjs_tail_sq (l : List KmemObj) (h : NoDupObjs l) : NoDupObjs l.tail := NoDupObjs_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupObjs_dropLast_sq (l : List KmemObj) (h : NoDupObjs l) : NoDupObjs l.dropLast := NoDupObjs_sl_hh _ _ (List.dropLast_sublist _) h
--auto
theorem rm (l : List KmemObj) : ∀ o ∈ resetForScan l, ∃ x ∈ l, o.objId = x.objId ∧ o.refs = x.refs ∧ o.count = 0 ∧ (o.color = .white → 0 < o.minCount) ∧ (o.minCount = 0 → o.color ≠ .white) := by
  induction l with
  | nil => intro o h; cases h
  | cons a t ih =>
    intro o h; simp only [resetForScan] at h; rcases List.mem_cons.1 h with g | g
    · refine ⟨a, by simp, ?_⟩; rw [g]; refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;> dsimp only <;> by_cases c : a.minCount = 0
      · simp [c]
      · intro _; omega
      · simp [c]
      · intro q; exact absurd q c
    · obtain ⟨x, x1, x2⟩ := ih o g; exact ⟨x, List.mem_cons_of_mem _ x1, x2⟩
theorem rz (k : Nat) (l : List KmemObj) : countBlackRefsTo k (resetForScan l) = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [resetForScan, countBlackRefsTo, ih]; by_cases c : a.minCount = 0 <;> simp [c]
theorem wm (l : List KmemObj) : ∀ o ∈ reportWhiteObjs l, ∃ x ∈ l, o.refs = x.refs ∧ o.color = x.color ∧ o.minCount = x.minCount ∧ (o.color = .white → o.reported = true) := by
  induction l with
  | nil => intro o h; cases h
  | cons a t ih =>
    intro o h; simp only [reportWhiteObjs] at h; rcases List.mem_cons.1 h with g | g
    · refine ⟨a, by simp, ?_⟩; rw [g]; by_cases c : a.color = .white
      · simp [c]
      · have e : (a.color == ObjColor.white) = false := by cases q : a.color <;> first | rfl | exact absurd q c
        simp only [e]; exact ⟨rfl, rfl, rfl, fun z => absurd z c⟩
    · obtain ⟨x, x1, x2⟩ := ih o g; exact ⟨x, List.mem_cons_of_mem _ x1, x2⟩
theorem hg (l : List KmemObj) (h : hasGray l = false) : ∀ o ∈ l, o.color ≠ .gray := by
  induction l with
  | nil => intro o h; cases h
  | cons a t ih =>
    simp only [hasGray, Bool.or_eq_false_iff] at h; intro o m; rcases List.mem_cons.1 m with g | g
    · rw [g]; intro q; rw [q] at h; cases h.1
    · exact ih h.2 o g
theorem hn (x : Nat) (l : List Nat) : hasNat x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [hasNat]
  | cons a t ih => simp only [hasNat, Bool.or_eq_true, ih, List.mem_cons, beq_iff_eq]; exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩
theorem um (t : Nat) (fn : KmemObj → KmemObj) (l : List KmemObj) (n : NoDupObjs l) : ∀ o ∈ updObj t fn l, (o ∈ l ∧ o.objId ≠ t) ∨ ∃ y ∈ l, y.objId = t ∧ o = fn y := by
  induction l with
  | nil => intro o h; cases h
  | cons a r ih =>
    intro o h; simp only [updObj] at h; split at h
    · rename_i c; have c : a.objId = t := by simpa using c
      rcases List.mem_cons.1 h with g | g
      · exact Or.inr ⟨a, by simp, c, g⟩
      · exact Or.inl ⟨List.mem_cons_of_mem _ g, fun q => n.1 o g (c.trans q.symm)⟩
    · rename_i c; have c : ¬ a.objId = t := by simpa using c
      rcases List.mem_cons.1 h with g | g
      · exact Or.inl ⟨by simp [g], by rw [g]; exact c⟩
      · rcases ih n.2 o g with z | ⟨y, y1, y2⟩
        · exact Or.inl ⟨List.mem_cons_of_mem _ z.1, z.2⟩
        · exact Or.inr ⟨y, List.mem_cons_of_mem _ y1, y2⟩
theorem un (t : Nat) (fn : KmemObj → KmemObj) (hf : ∀ o, (fn o).objId = o.objId) (l : List KmemObj) (n : NoDupObjs l) : NoDupObjs (updObj t fn l) := by
  induction l with
  | nil => trivial
  | cons a r ih =>
    simp only [updObj]; split
    · exact ⟨fun x hx => by rw [hf]; exact n.1 x hx, n.2⟩
    · refine ⟨fun x hx => ?_, ih n.2⟩; rcases um t fn r n.2 x hx with z | ⟨y, y1, y2, y3⟩
      · exact n.1 x z.1
      · rw [y3, hf]; exact n.1 y y1
theorem cu (k t : Nat) (fn : KmemObj → KmemObj) (h1 : ∀ o, ((fn o).color == .black) = (o.color == .black)) (h2 : ∀ o, (fn o).refs = o.refs) (l : List KmemObj) : countBlackRefsTo k (updObj t fn l) = countBlackRefsTo k l := by
  induction l with
  | nil => rfl
  | cons a r ih => simp only [updObj]; split
                   · simp only [countBlackRefsTo, h1, h2]
                   · simp only [countBlackRefsTo, ih]
theorem cb (k t : Nat) (l : List KmemObj) (o : KmemObj) (h : findObj t l = some o) (g : o.color = .gray) : countBlackRefsTo k (updObj t (fun x => { x with color := .black }) l) = countBlackRefsTo k l + (if hasNat k o.refs then 1 else 0) := by
  have e : (ObjColor.gray == ObjColor.black) = false := rfl
  have e' : (ObjColor.black == ObjColor.black) = true := rfl
  induction l with
  | nil => cases h
  | cons a r ih =>
    simp only [findObj] at h; split at h
    · rename_i c; cases h; simp only [updObj, c, if_true, countBlackRefsTo, g, e, e', Bool.true_and, Bool.false_and, Bool.false_eq_true, if_false]; omega
    · rename_i c; rw [updObj, if_neg c]; simp only [countBlackRefsTo, ih h]; omega
def WW (l : List KmemObj) (ts : List Nat) : Prop := NoDupObjs l ∧ (∀ o ∈ l, NoDupNat o.refs) ∧ ∀ o ∈ l, o.count + (if hasNat o.objId ts then 1 else 0) = countBlackRefsTo o.objId l ∧ (o.color = .white → o.count < o.minCount) ∧ (o.minCount = 0 → o.color ≠ .white)
theorem vb (o : KmemObj) : (((if (o.color == .white && decide (o.minCount ≤ o.count + 1)) = true then ObjColor.gray else o.color)) == ObjColor.black) = (o.color == .black) := by
  split
  · rename_i c; simp only [Bool.and_eq_true] at c; cases q : o.color <;> rw [q] at c <;> first | rfl | cases c.1
  · rfl
theorem vs (l : List KmemObj) (t : Nat) (ts : List Nat) (n : NoDupNat (t :: ts)) (h : WW l (t :: ts)) : WW (visitRef l t) ts := by
  obtain ⟨h1, h2, h3⟩ := h
  have nt : hasNat t ts = false := by
    cases e : hasNat t ts with
    | false => rfl
    | true => exact absurd rfl (n.1 t ((hn _ _).1 e))
  unfold visitRef; refine ⟨un _ _ (by intro o; rfl) _ h1, fun o m => ?_, fun o m => ?_⟩
  · rcases um _ _ _ h1 o m with z | ⟨y, y1, y2, y3⟩
    · exact h2 o z.1
    · rw [y3]; exact h2 y y1
  · rw [cu _ _ _ (by intro o; exact vb o) (by intro o; rfl)]; rcases um _ _ _ h1 o m with z | ⟨y, y1, y2, y3⟩
    · have q := h3 o z.1; have e : (t == o.objId) = false := by simpa using fun w => z.2 (Eq.symm w)
      have e2 : hasNat o.objId (t :: ts) = hasNat o.objId ts := by simp only [hasNat, e, Bool.false_or]
      rw [e2] at q; exact q
    · have q := h3 y y1; subst y3; dsimp only; rw [y2] at q ⊢; rw [nt]; simp only [hasNat, beq_self_eq_true, Bool.true_or, if_true] at q
      refine ⟨by simpa using q.1, ?_, ?_⟩
      · by_cases c : y.minCount ≤ y.count + 1
        · cases w : y.color <;> simp [c]
        · intro _; omega
      · intro w; by_cases c : y.color = .white
        · exact absurd c (q.2.2 w)
        · split
          · intro p; cases p
          · exact c
theorem vv (ts : List Nat) : ∀ l, NoDupNat ts → WW l ts → WW (visitRefs l ts) [] := by
  induction ts with
  | nil => exact fun l _ h => h
  | cons t r ih => exact fun l n h => ih _ n.2 (vs l t r n h)
theorem fm (k : Nat) (l : List KmemObj) (o : KmemObj) (h : findObj k l = some o) : o ∈ l := by
  induction l with
  | nil => cases h
  | cons a r ih => simp only [findObj] at h; split at h
                   · cases h; simp
                   · exact List.mem_cons_of_mem _ (ih h)
theorem sg (s : KmemleakState) (hv : ValidKmemleak s) (k : Nat) (o : KmemObj) (e : findObj k s.objs = some o) (g : ¬ (o.color != .gray) = true) (sc : s.scanning = true) : WW (visitRefs (updObj k (fun x => { x with color := .black }) s.objs) o.refs) [] := by
  obtain ⟨h1, h2, h3⟩ := hv; have g : o.color = .gray := by cases q : o.color <;> rw [q] at g <;> first | rfl | exact absurd rfl g
  apply vv _ _ (h2 o (fm _ _ _ e)); refine ⟨un _ _ (by intro o; rfl) _ h1, fun x m => ?_, fun x m => ?_⟩
  · rcases um _ _ _ h1 x m with z | ⟨y, y1, y2, y3⟩
    · exact h2 x z.1
    · rw [y3]; exact h2 y y1
  · rw [cb _ _ _ _ e g]; rcases um _ _ _ h1 x m with z | ⟨y, y1, y2, y3⟩
    · have q := h3 sc x z.1; exact ⟨by rw [q.1], q.2⟩
    · have q := h3 sc y y1; subst y3; dsimp only; exact ⟨by rw [q.1], fun w => (by cases w), fun _ w => (by cases w)⟩
--nohint rm
--nohint rz
--nohint wm
--nohint hg
--nohint hn
--nohint um
--nohint un
--nohint cu
--nohint cb
--nohint WW
--nohint vb
--nohint vs
--nohint vv
--nohint fm
--nohint sg

set_option maxHeartbeats 0 in
theorem step_ok (s : KmemleakState) (op : KmemleakOp) (h : ValidKmemleak s) : ValidKmemleak (stepKmemleak s op) := by
  have hv0 := h
  simp only [ValidKmemleak] at h
  cases op <;> (try simp only [stepKmemleak]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidKmemleak]); (repeat' apply And.intro)))
  · grind [findObj, findObj_mem, findObj_none, findObj_isNone, findObj_gs, findObj_gn, findObj_pk]
  · grind [findObj, NoDupObjs, findObj_mem, findObj_none, findObj_isNone, findObj_uniq, NoDupObjs_append, NoDupObjs_cat_objId, findObj_gs, findObj_gn, NoDupObjs_ap_id, findObj_pk, NoDupObjs_tail_sq, NoDupObjs_dropLast_sq]
  · grind [findObj, NoDupNat, findObj_mem, findObj_none, findObj_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findObj_gs, findObj_gn, findObj_pk, NoDupNat_tail_sq, NoDupNat_dropLast_sq]
  · grind [findObj, countBlackRefsTo, findObj_mem, findObj_none, findObj_isNone, findObj_gs, findObj_gn, countBlackRefsTo_app_add, findObj_pk]
  · grind [updObj, NoDupObjs, updObj_length, NoDupObjs_updObj, NoDupObjs_append, NoDupObjs_cat_objId, NoDupObjs_ap_id, NoDupObjs_updObj_id, updObj_yw, updObj_NoDupObjs_yk, NoDupObjs_tail_sq, NoDupObjs_dropLast_sq]
  · grind [updObj, NoDupNat, updObj_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, updObj_yw, updObj_NoDupNat_yk, NoDupNat_tail_sq, NoDupNat_dropLast_sq]
  · grind [updObj, countBlackRefsTo, updObj_length, countBlackRefsTo_app_add, updObj_yw]
  · grind [hasNat, findObj, updObj, NoDupObjs, findObj_mem, findObj_none, findObj_isNone, findObj_uniq, updObj_mem, updObj_same, updObj_other, updObj_memk, updObj_length, NoDupObjs_updObj, NoDupObjs_append, NoDupObjs_cat_objId, hasNat_iff, findObj_gs, findObj_gn, hasNat_app_or, NoDupObjs_ap_id, NoDupObjs_updObj_id, updObj_yw, updObj_findObj_fs, updObj_findObj_fo, updObj_NoDupObjs_yk, findObj_pk, NoDupObjs_tail_sq, NoDupObjs_dropLast_sq]
  · grind [hasNat, findObj, updObj, NoDupNat, findObj_mem, findObj_none, findObj_isNone, updObj_mem, updObj_same, updObj_other, updObj_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasNat_iff, findObj_gs, findObj_gn, hasNat_app_or, updObj_yw, updObj_findObj_fs, updObj_findObj_fo, updObj_NoDupNat_yk, findObj_pk, NoDupNat_tail_sq, NoDupNat_dropLast_sq]
  · grind [hasNat, findObj, updObj, countBlackRefsTo, findObj_mem, findObj_none, findObj_isNone, updObj_mem, updObj_same, updObj_other, updObj_length, hasNat_iff, findObj_gs, findObj_gn, hasNat_app_or, countBlackRefsTo_app_add, updObj_yw, updObj_findObj_fs, updObj_findObj_fo, findObj_pk]
  · grind [resetForScan, NoDupObjs, NoDupObjs_append, resetForScan_len_le, resetForScan_len_eq, resetForScan_key, NoDupObjs_resetForScan_p, NoDupObjs_cat_objId, NoDupObjs_ap_id, NoDupObjs_resetForScan_id, NoDupObjs_tail_sq, NoDupObjs_dropLast_sq]
  · intro o m; obtain ⟨x, x1, _, x2, _⟩ := rm _ o m; rw [x2]; exact h.2.1 x x1
  · intro _ o m; obtain ⟨x, _, _, _, x3, x4, x5⟩ := rm _ o m; rw [rz, x3]; exact ⟨rfl, x4, x5⟩
  · rename_i a _ _ b c; exact (sg s h _ _ b c (by simpa using a)).1
  · rename_i a _ _ b c; exact (sg s h _ _ b c (by simpa using a)).2.1
  · rename_i a _ _ b c; intro _ o m; have q := (sg s h _ _ b c (by simpa using a)).2.2 o m; exact ⟨by simpa [hasNat] using q.1, q.2⟩
  · grind [hasGray, reportWhiteObjs, NoDupObjs, NoDupObjs_append, reportWhiteObjs_len_le, reportWhiteObjs_len_eq, reportWhiteObjs_key, NoDupObjs_reportWhiteObjs_p, NoDupObjs_cat_objId, hasGray_app_or, NoDupObjs_ap_id, NoDupObjs_reportWhiteObjs_id, NoDupObjs_tail_sq, NoDupObjs_dropLast_sq]
  · intro o m; obtain ⟨x, x1, x2, _⟩ := wm _ o m; rw [x2]; exact h.2.1 x x1
  · grind [hasGray, countBlackRefsTo, reportWhiteObjs, reportWhiteObjs_len_le, reportWhiteObjs_len_eq, reportWhiteObjs_key, hasGray_app_or, countBlackRefsTo_app_add]
theorem run_ok (ops : List KmemleakOp) : ∀ s, ValidKmemleak s → ValidKmemleak (runKmemleak s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidKmemleak (initKmemleak ) := by
  first | (simp [ValidKmemleak, initKmemleak, hasNat, findObj, updObj, hasGray, countWhite, countBlackRefsTo, visitRef, visitRefs, resetForScan, reportWhiteObjs, NoDupNat, NoDupObjs, findObj_mem, findObj_none, findObj_isNone, findObj_uniq, updObj_mem, updObj_same, updObj_other, updObj_memk, countWhite_updObj, countWhite_findObj_le, updObj_length, NoDupObjs_updObj, countWhite_append, NoDupObjs_append, NoDupNat_append, resetForScan_len_le, resetForScan_len_eq, resetForScan_key, NoDupObjs_resetForScan_p, reportWhiteObjs_len_le, reportWhiteObjs_len_eq, countWhite_reportWhiteObjs_eq, countWhite_reportWhiteObjs_le, reportWhiteObjs_key, NoDupObjs_reportWhiteObjs_p, NoDupNat_app, NoDupObjs_cat_objId, NoDupNat_cat, hasNat_iff, findObj_gs, findObj_gn, hasGray_gx, hasNat_app_or, hasGray_app_or, countWhite_app_add, countBlackRefsTo_app_add, countBlackRefsTo_updObj, countBlackRefsTo_findObj_ge, NoDupObjs_ap_id, NoDupObjs_updObj_id, NoDupObjs_resetForScan_id, NoDupObjs_reportWhiteObjs_id, countWhite_findObj_fle, countBlackRefsTo_findObj_fle, updObj_yw, updObj_findObj_fs, updObj_findObj_fo, updObj_NoDupNat_yk, updObj_NoDupObjs_yk, findObj_pk, NoDupNat_tail_sq, NoDupNat_dropLast_sq, NoDupObjs_tail_sq, NoDupObjs_dropLast_sq]; done) | grind [ValidKmemleak, initKmemleak, hasNat, findObj, updObj, hasGray, countWhite, countBlackRefsTo, visitRef, visitRefs, resetForScan, reportWhiteObjs, NoDupNat, NoDupObjs, findObj_mem, findObj_none, findObj_isNone, findObj_uniq, updObj_mem, updObj_same, updObj_other, updObj_memk, countWhite_updObj, countWhite_findObj_le, updObj_length, NoDupObjs_updObj, countWhite_append, NoDupObjs_append, NoDupNat_append, resetForScan_len_le, resetForScan_len_eq, resetForScan_key, NoDupObjs_resetForScan_p, reportWhiteObjs_len_le, reportWhiteObjs_len_eq, countWhite_reportWhiteObjs_eq, countWhite_reportWhiteObjs_le, reportWhiteObjs_key, NoDupObjs_reportWhiteObjs_p, NoDupNat_app, NoDupObjs_cat_objId, NoDupNat_cat, hasNat_iff, findObj_gs, findObj_gn, hasGray_gx, hasNat_app_or, hasGray_app_or, countWhite_app_add, countBlackRefsTo_app_add, countBlackRefsTo_updObj, countBlackRefsTo_findObj_ge, NoDupObjs_ap_id, NoDupObjs_updObj_id, NoDupObjs_resetForScan_id, NoDupObjs_reportWhiteObjs_id, countWhite_findObj_fle, countBlackRefsTo_findObj_fle, updObj_yw, updObj_findObj_fs, updObj_findObj_fo, updObj_NoDupNat_yk, updObj_NoDupObjs_yk, findObj_pk, NoDupNat_tail_sq, NoDupNat_dropLast_sq, NoDupObjs_tail_sq, NoDupObjs_dropLast_sq] | (simp [ValidKmemleak, initKmemleak, hasNat, findObj, updObj, hasGray, countWhite, countBlackRefsTo, visitRef, visitRefs, resetForScan, reportWhiteObjs, NoDupNat, NoDupObjs, findObj_mem, findObj_none, findObj_isNone, findObj_uniq, updObj_mem, updObj_same, updObj_other, updObj_memk, countWhite_updObj, countWhite_findObj_le, updObj_length, NoDupObjs_updObj, countWhite_append, NoDupObjs_append, NoDupNat_append, resetForScan_len_le, resetForScan_len_eq, resetForScan_key, NoDupObjs_resetForScan_p, reportWhiteObjs_len_le, reportWhiteObjs_len_eq, countWhite_reportWhiteObjs_eq, countWhite_reportWhiteObjs_le, reportWhiteObjs_key, NoDupObjs_reportWhiteObjs_p, NoDupNat_app, NoDupObjs_cat_objId, NoDupNat_cat, hasNat_iff, findObj_gs, findObj_gn, hasGray_gx, hasNat_app_or, hasGray_app_or, countWhite_app_add, countBlackRefsTo_app_add, countBlackRefsTo_updObj, countBlackRefsTo_findObj_ge, NoDupObjs_ap_id, NoDupObjs_updObj_id, NoDupObjs_resetForScan_id, NoDupObjs_reportWhiteObjs_id, countWhite_findObj_fle, countBlackRefsTo_findObj_fle, updObj_yw, updObj_findObj_fs, updObj_findObj_fo, updObj_NoDupNat_yk, updObj_NoDupObjs_yk, findObj_pk, NoDupNat_tail_sq, NoDupNat_dropLast_sq, NoDupObjs_tail_sq, NoDupObjs_dropLast_sq]; omega)
theorem reach_ok  (ops : List KmemleakOp) : ValidKmemleak (runKmemleak (initKmemleak ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runKmemleak (initKmemleak ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidKmemleak, initKmemleak, hasNat, findObj, updObj, hasGray, countWhite, countBlackRefsTo, visitRef, visitRefs, resetForScan, reportWhiteObjs, NoDupNat, NoDupObjs, findObj_mem, findObj_none, findObj_isNone, findObj_uniq, updObj_mem, updObj_same, updObj_other, updObj_memk, countWhite_updObj, countWhite_findObj_le, updObj_length, NoDupObjs_updObj, countWhite_append, NoDupObjs_append, NoDupNat_append, resetForScan_len_le, resetForScan_len_eq, resetForScan_key, NoDupObjs_resetForScan_p, reportWhiteObjs_len_le, reportWhiteObjs_len_eq, countWhite_reportWhiteObjs_eq, countWhite_reportWhiteObjs_le, reportWhiteObjs_key, NoDupObjs_reportWhiteObjs_p, NoDupNat_app, NoDupObjs_cat_objId, NoDupNat_cat, hasNat_iff, findObj_gs, findObj_gn, hasGray_gx, hasNat_app_or, hasGray_app_or, countWhite_app_add, countBlackRefsTo_app_add, countBlackRefsTo_updObj, countBlackRefsTo_findObj_ge, NoDupObjs_ap_id, NoDupObjs_updObj_id, NoDupObjs_resetForScan_id, NoDupObjs_reportWhiteObjs_id, countWhite_findObj_fle, countBlackRefsTo_findObj_fle, updObj_yw, updObj_findObj_fs, updObj_findObj_fo, updObj_NoDupNat_yk, updObj_NoDupObjs_yk, findObj_pk, NoDupNat_tail_sq, NoDupNat_dropLast_sq, NoDupObjs_tail_sq, NoDupObjs_dropLast_sq]; done) | grind [ValidKmemleak, initKmemleak, hasNat, findObj, updObj, hasGray, countWhite, countBlackRefsTo, visitRef, visitRefs, resetForScan, reportWhiteObjs, NoDupNat, NoDupObjs, findObj_mem, findObj_none, findObj_isNone, findObj_uniq, updObj_mem, updObj_same, updObj_other, updObj_memk, countWhite_updObj, countWhite_findObj_le, updObj_length, NoDupObjs_updObj, countWhite_append, NoDupObjs_append, NoDupNat_append, resetForScan_len_le, resetForScan_len_eq, resetForScan_key, NoDupObjs_resetForScan_p, reportWhiteObjs_len_le, reportWhiteObjs_len_eq, countWhite_reportWhiteObjs_eq, countWhite_reportWhiteObjs_le, reportWhiteObjs_key, NoDupObjs_reportWhiteObjs_p, NoDupNat_app, NoDupObjs_cat_objId, NoDupNat_cat, hasNat_iff, findObj_gs, findObj_gn, hasGray_gx, hasNat_app_or, hasGray_app_or, countWhite_app_add, countBlackRefsTo_app_add, countBlackRefsTo_updObj, countBlackRefsTo_findObj_ge, NoDupObjs_ap_id, NoDupObjs_updObj_id, NoDupObjs_resetForScan_id, NoDupObjs_reportWhiteObjs_id, countWhite_findObj_fle, countBlackRefsTo_findObj_fle, updObj_yw, updObj_findObj_fs, updObj_findObj_fo, updObj_NoDupNat_yk, updObj_NoDupObjs_yk, findObj_pk, NoDupNat_tail_sq, NoDupNat_dropLast_sq, NoDupObjs_tail_sq, NoDupObjs_dropLast_sq] | (simp [ValidKmemleak, initKmemleak, hasNat, findObj, updObj, hasGray, countWhite, countBlackRefsTo, visitRef, visitRefs, resetForScan, reportWhiteObjs, NoDupNat, NoDupObjs, findObj_mem, findObj_none, findObj_isNone, findObj_uniq, updObj_mem, updObj_same, updObj_other, updObj_memk, countWhite_updObj, countWhite_findObj_le, updObj_length, NoDupObjs_updObj, countWhite_append, NoDupObjs_append, NoDupNat_append, resetForScan_len_le, resetForScan_len_eq, resetForScan_key, NoDupObjs_resetForScan_p, reportWhiteObjs_len_le, reportWhiteObjs_len_eq, countWhite_reportWhiteObjs_eq, countWhite_reportWhiteObjs_le, reportWhiteObjs_key, NoDupObjs_reportWhiteObjs_p, NoDupNat_app, NoDupObjs_cat_objId, NoDupNat_cat, hasNat_iff, findObj_gs, findObj_gn, hasGray_gx, hasNat_app_or, hasGray_app_or, countWhite_app_add, countBlackRefsTo_app_add, countBlackRefsTo_updObj, countBlackRefsTo_findObj_ge, NoDupObjs_ap_id, NoDupObjs_updObj_id, NoDupObjs_resetForScan_id, NoDupObjs_reportWhiteObjs_id, countWhite_findObj_fle, countBlackRefsTo_findObj_fle, updObj_yw, updObj_findObj_fs, updObj_findObj_fo, updObj_NoDupNat_yk, updObj_NoDupObjs_yk, findObj_pk, NoDupNat_tail_sq, NoDupNat_dropLast_sq, NoDupObjs_tail_sq, NoDupObjs_dropLast_sq]; omega))
  · grind [ValidKmemleak, stepKmemleak, hasNat, findObj, updObj, hasGray, countWhite, countBlackRefsTo, visitRef, visitRefs, resetForScan, reportWhiteObjs, NoDupNat, NoDupObjs, findObj_mem, findObj_none, findObj_isNone, findObj_uniq, updObj_mem, updObj_same, updObj_other, updObj_memk, countWhite_updObj, countWhite_findObj_le, updObj_length, NoDupObjs_updObj, countWhite_append, NoDupObjs_append, NoDupNat_append, resetForScan_len_le, resetForScan_len_eq, resetForScan_key, NoDupObjs_resetForScan_p, reportWhiteObjs_len_le, reportWhiteObjs_len_eq, countWhite_reportWhiteObjs_eq, countWhite_reportWhiteObjs_le, reportWhiteObjs_key, NoDupObjs_reportWhiteObjs_p, NoDupNat_app, NoDupObjs_cat_objId, NoDupNat_cat, hasNat_iff, findObj_gs, findObj_gn, hasGray_gx, hasNat_app_or, hasGray_app_or, countWhite_app_add, countBlackRefsTo_app_add, countBlackRefsTo_updObj, countBlackRefsTo_findObj_ge, NoDupObjs_ap_id, NoDupObjs_updObj_id, NoDupObjs_resetForScan_id, NoDupObjs_reportWhiteObjs_id, countWhite_findObj_fle, countBlackRefsTo_findObj_fle, updObj_yw, updObj_findObj_fs, updObj_findObj_fo, updObj_NoDupNat_yk, updObj_NoDupObjs_yk, findObj_pk, NoDupNat_tail_sq, NoDupNat_dropLast_sq, NoDupObjs_tail_sq, NoDupObjs_dropLast_sq]
  · grind [ValidKmemleak, stepKmemleak, hasNat, findObj, updObj, hasGray, countWhite, countBlackRefsTo, visitRef, visitRefs, resetForScan, reportWhiteObjs, NoDupNat, NoDupObjs, findObj_mem, findObj_none, findObj_isNone, findObj_uniq, updObj_mem, updObj_same, updObj_other, updObj_memk, countWhite_updObj, countWhite_findObj_le, updObj_length, NoDupObjs_updObj, countWhite_append, NoDupObjs_append, NoDupNat_append, resetForScan_len_le, resetForScan_len_eq, resetForScan_key, NoDupObjs_resetForScan_p, reportWhiteObjs_len_le, reportWhiteObjs_len_eq, countWhite_reportWhiteObjs_eq, countWhite_reportWhiteObjs_le, reportWhiteObjs_key, NoDupObjs_reportWhiteObjs_p, NoDupNat_app, NoDupObjs_cat_objId, NoDupNat_cat, hasNat_iff, findObj_gs, findObj_gn, hasGray_gx, hasNat_app_or, hasGray_app_or, countWhite_app_add, countBlackRefsTo_app_add, countBlackRefsTo_updObj, countBlackRefsTo_findObj_ge, NoDupObjs_ap_id, NoDupObjs_updObj_id, NoDupObjs_resetForScan_id, NoDupObjs_reportWhiteObjs_id, countWhite_findObj_fle, countBlackRefsTo_findObj_fle, updObj_yw, updObj_findObj_fs, updObj_findObj_fo, updObj_NoDupNat_yk, updObj_NoDupObjs_yk, findObj_pk, NoDupNat_tail_sq, NoDupNat_dropLast_sq, NoDupObjs_tail_sq, NoDupObjs_dropLast_sq]
  · (simp_all [hasNat, findObj, updObj, hasGray, countWhite, countBlackRefsTo, visitRef, visitRefs, resetForScan, reportWhiteObjs, initKmemleak, stepKmemleak, runKmemleak, NoDupNat, NoDupObjs, ValidKmemleak, kmemleakWitnessTrace, findObj_mem, findObj_none, findObj_isNone, findObj_uniq, updObj_mem, updObj_same, updObj_other, updObj_memk, countWhite_updObj, countWhite_findObj_le, updObj_length, NoDupObjs_updObj, countWhite_append, NoDupObjs_append, NoDupNat_append, resetForScan_len_le, resetForScan_len_eq, resetForScan_key, NoDupObjs_resetForScan_p, reportWhiteObjs_len_le, reportWhiteObjs_len_eq, countWhite_reportWhiteObjs_eq, countWhite_reportWhiteObjs_le, reportWhiteObjs_key, NoDupObjs_reportWhiteObjs_p, NoDupNat_app, NoDupObjs_cat_objId, NoDupNat_cat, hasNat_iff, findObj_gs, findObj_gn, hasGray_gx, hasNat_app_or, hasGray_app_or, countWhite_app_add, countBlackRefsTo_app_add, countBlackRefsTo_updObj, countBlackRefsTo_findObj_ge, NoDupObjs_ap_id, NoDupObjs_updObj_id, NoDupObjs_resetForScan_id, NoDupObjs_reportWhiteObjs_id, countWhite_findObj_fle, countBlackRefsTo_findObj_fle, updObj_yw, updObj_findObj_fs, updObj_findObj_fo, updObj_NoDupNat_yk, updObj_NoDupObjs_yk, findObj_pk, NoDupNat_tail_sq, NoDupNat_dropLast_sq, NoDupObjs_tail_sq, NoDupObjs_dropLast_sq]; done)
  · (simp_all [hasNat, findObj, updObj, hasGray, countWhite, countBlackRefsTo, visitRef, visitRefs, resetForScan, reportWhiteObjs, initKmemleak, stepKmemleak, runKmemleak, NoDupNat, NoDupObjs, ValidKmemleak, kmemleakWitnessTrace, findObj_mem, findObj_none, findObj_isNone, findObj_uniq, updObj_mem, updObj_same, updObj_other, updObj_memk, countWhite_updObj, countWhite_findObj_le, updObj_length, NoDupObjs_updObj, countWhite_append, NoDupObjs_append, NoDupNat_append, resetForScan_len_le, resetForScan_len_eq, resetForScan_key, NoDupObjs_resetForScan_p, reportWhiteObjs_len_le, reportWhiteObjs_len_eq, countWhite_reportWhiteObjs_eq, countWhite_reportWhiteObjs_le, reportWhiteObjs_key, NoDupObjs_reportWhiteObjs_p, NoDupNat_app, NoDupObjs_cat_objId, NoDupNat_cat, hasNat_iff, findObj_gs, findObj_gn, hasGray_gx, hasNat_app_or, hasGray_app_or, countWhite_app_add, countBlackRefsTo_app_add, countBlackRefsTo_updObj, countBlackRefsTo_findObj_ge, NoDupObjs_ap_id, NoDupObjs_updObj_id, NoDupObjs_resetForScan_id, NoDupObjs_reportWhiteObjs_id, countWhite_findObj_fle, countBlackRefsTo_findObj_fle, updObj_yw, updObj_findObj_fs, updObj_findObj_fo, updObj_NoDupNat_yk, updObj_NoDupObjs_yk, findObj_pk, NoDupNat_tail_sq, NoDupNat_dropLast_sq, NoDupObjs_tail_sq, NoDupObjs_dropLast_sq]; done)
  · (simp_all [hasNat, findObj, updObj, hasGray, countWhite, countBlackRefsTo, visitRef, visitRefs, resetForScan, reportWhiteObjs, initKmemleak, stepKmemleak, runKmemleak, NoDupNat, NoDupObjs, ValidKmemleak, kmemleakWitnessTrace, findObj_mem, findObj_none, findObj_isNone, findObj_uniq, updObj_mem, updObj_same, updObj_other, updObj_memk, countWhite_updObj, countWhite_findObj_le, updObj_length, NoDupObjs_updObj, countWhite_append, NoDupObjs_append, NoDupNat_append, resetForScan_len_le, resetForScan_len_eq, resetForScan_key, NoDupObjs_resetForScan_p, reportWhiteObjs_len_le, reportWhiteObjs_len_eq, countWhite_reportWhiteObjs_eq, countWhite_reportWhiteObjs_le, reportWhiteObjs_key, NoDupObjs_reportWhiteObjs_p, NoDupNat_app, NoDupObjs_cat_objId, NoDupNat_cat, hasNat_iff, findObj_gs, findObj_gn, hasGray_gx, hasNat_app_or, hasGray_app_or, countWhite_app_add, countBlackRefsTo_app_add, countBlackRefsTo_updObj, countBlackRefsTo_findObj_ge, NoDupObjs_ap_id, NoDupObjs_updObj_id, NoDupObjs_resetForScan_id, NoDupObjs_reportWhiteObjs_id, countWhite_findObj_fle, countBlackRefsTo_findObj_fle, updObj_yw, updObj_findObj_fs, updObj_findObj_fo, updObj_NoDupNat_yk, updObj_NoDupObjs_yk, findObj_pk, NoDupNat_tail_sq, NoDupNat_dropLast_sq, NoDupObjs_tail_sq, NoDupObjs_dropLast_sq]; done)
  · rename_i s v sc g o m w; have k : (stepKmemleak s .finishScan).objs = reportWhiteObjs s.objs := by simp [stepKmemleak, sc, g]
    rw [k] at m; obtain ⟨x, _, _, _, _, z⟩ := wm _ o m; exact z w
  · rename_i s v sc g o m w; have k : (stepKmemleak s .finishScan).objs = reportWhiteObjs s.objs := by simp [stepKmemleak, sc, g]
    rw [k] at m; obtain ⟨x, x1, _, x3, x4, _⟩ := wm _ o m; have a := (v.2.2 sc x x1).2.2 (x4 ▸ w); have b := hg _ g x x1; rw [x3]; cases q : x.color <;> first | rfl | exact absurd q a | exact absurd q b
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
