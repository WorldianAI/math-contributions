/-
  AutoPrize (autoprize.org), problem linux-mm-kmemleak-tricolor-scan-mincount-orphan-safety
  Accepted 2026-12-31, proof id 60200, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findKmlObj_mem (k : Nat) (l : List KmlObj) (e : KmlObj) (h : findKmlObj k l = some e) : e ∈ l ∧ e.oid = k := by
  induction l <;> first | grind [findKmlObj] | grind (splits := 20) [findKmlObj, Option.isSome]
theorem findKmlObj_none (k : Nat) (l : List KmlObj) (h : findKmlObj k l = none) : ∀ e ∈ l, e.oid ≠ k := by
  induction l <;> first | grind [findKmlObj] | grind (splits := 20) [findKmlObj, Option.isSome]
theorem findKmlObj_isNone (k : Nat) (l : List KmlObj) (h : (findKmlObj k l).isSome = false) : findKmlObj k l = none := by
  induction l <;> first | grind [findKmlObj, Option.isSome] | grind (splits := 20) [findKmlObj, Option.isSome, Option.isSome]
theorem findKmlObj_uniq (l : List KmlObj) (e : KmlObj) (hn : NoDupOids l) (h : e ∈ l) : findKmlObj e.oid l = some e := by
  induction l <;> first | grind [findKmlObj, NoDupOids] | grind (splits := 20) [findKmlObj, NoDupOids, Option.isSome]
theorem updKmlObj_mem (k : Nat) (fn : KmlObj → KmlObj) (l : List KmlObj) (x : KmlObj) (h : x ∈ updKmlObj k fn l) : x ∈ l ∨ ∃ e, findKmlObj k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findKmlObj, updKmlObj] | grind (splits := 20) [findKmlObj, updKmlObj, Option.isSome]
theorem updKmlObj_same (k : Nat) (fn : KmlObj → KmlObj) (l : List KmlObj) (hf : ∀ e, (fn e).oid = e.oid) : findKmlObj k (updKmlObj k fn l) = (findKmlObj k l).map fn := by
  induction l <;> first | grind [findKmlObj, updKmlObj] | grind (splits := 20) [findKmlObj, updKmlObj, Option.isSome]
theorem updKmlObj_other (k j : Nat) (fn : KmlObj → KmlObj) (l : List KmlObj) (hf : ∀ e, (fn e).oid = e.oid) (h : j ≠ k) : findKmlObj j (updKmlObj k fn l) = findKmlObj j l := by
  induction l <;> first | grind [findKmlObj, updKmlObj] | grind (splits := 20) [findKmlObj, updKmlObj, Option.isSome]
theorem updKmlObj_memk (k : Nat) (fn : KmlObj → KmlObj) (l : List KmlObj) (x : KmlObj) (hf : ∀ e, (fn e).oid = e.oid) (hn : NoDupOids l) (h : x ∈ updKmlObj k fn l) : (x ∈ l ∧ x.oid ≠ k) ∨ ∃ e, findKmlObj k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findKmlObj, updKmlObj, NoDupOids, updKmlObj_mem, findKmlObj_mem] | grind (splits := 20) [findKmlObj, updKmlObj, NoDupOids, updKmlObj_mem, findKmlObj_mem, Option.isSome]
theorem rmKmlObj_len (k : Nat) (l : List KmlObj) (e : KmlObj) (h : findKmlObj k l = some e) : (rmKmlObj k l).length + 1 = l.length := by
  induction l <;> first | grind [findKmlObj, rmKmlObj] | grind (splits := 20) [findKmlObj, rmKmlObj, Option.isSome]
theorem updKmlObj_length (k : Nat) (fn : KmlObj → KmlObj) (l : List KmlObj) : (updKmlObj k fn l).length = l.length := by
  induction l <;> first | grind [updKmlObj] | grind (splits := 20) [updKmlObj, Option.isSome]
theorem NoDupOids_updKmlObj (k : Nat) (fn : KmlObj → KmlObj) (l : List KmlObj) (hf : ∀ e, (fn e).oid = e.oid) (h : NoDupOids l) : NoDupOids (updKmlObj k fn l) := by
  induction l <;> first | grind [updKmlObj, NoDupOids, findKmlObj_mem, updKmlObj_mem] | grind (splits := 20) [updKmlObj, NoDupOids, findKmlObj_mem, updKmlObj_mem, Option.isSome]
theorem rmKmlObj_mem (k : Nat) (l : List KmlObj) (x : KmlObj) (h : x ∈ rmKmlObj k l) : x ∈ l := by
  induction l <;> first | grind [rmKmlObj] | grind (splits := 20) [rmKmlObj, Option.isSome]
theorem NoDupOids_rmKmlObj (k : Nat) (l : List KmlObj) (h : NoDupOids l) : NoDupOids (rmKmlObj k l) := by
  induction l <;> first | grind [rmKmlObj, NoDupOids, rmKmlObj_mem] | grind (splits := 20) [rmKmlObj, NoDupOids, rmKmlObj_mem, Option.isSome]
theorem rmKmlObj_ne (k : Nat) (l : List KmlObj) (x : KmlObj) (hn : NoDupOids l) (h : x ∈ rmKmlObj k l) : x.oid ≠ k := by
  induction l <;> first | grind [rmKmlObj, NoDupOids, rmKmlObj_mem] | grind (splits := 20) [rmKmlObj, NoDupOids, rmKmlObj_mem, Option.isSome]
theorem NoDupOids_append (l : List KmlObj) (a : KmlObj) (h : NoDupOids l) (h2 : ∀ x ∈ l, x.oid ≠ a.oid) : NoDupOids (l ++ [a]) := by
  induction l <;> first | grind [NoDupOids] | grind (splits := 20) [NoDupOids, Option.isSome]
theorem resetForScan_len_le  (l : List KmlObj) : (resetForScan  l).length ≤ l.length := by
  induction l <;> first | grind [resetForScan] | grind (splits := 20) [resetForScan, Option.isSome]
theorem resetForScan_len_eq  (l : List KmlObj) : (resetForScan  l).length = l.length := by
  induction l <;> first | grind [resetForScan] | grind (splits := 20) [resetForScan, Option.isSome]
theorem resetForScan_key  (l : List KmlObj) (x : KmlObj) (h : x ∈ resetForScan  l) : ∃ y ∈ l, y.oid = x.oid := by
  induction l <;> first | grind [resetForScan] | grind (splits := 20) [resetForScan, Option.isSome]
theorem NoDupOids_resetForScan_p  (l : List KmlObj) (h : NoDupOids l) : NoDupOids (resetForScan  l) := by
  induction l <;> first | grind [resetForScan, NoDupOids, resetForScan_key] | grind (splits := 20) [resetForScan, NoDupOids, resetForScan_key, Option.isSome]
theorem reportWhites_len_le  (l : List KmlObj) : (reportWhites  l).length ≤ l.length := by
  induction l <;> first | grind [reportWhites] | grind (splits := 20) [reportWhites, Option.isSome]
theorem reportWhites_len_eq  (l : List KmlObj) : (reportWhites  l).length = l.length := by
  induction l <;> first | grind [reportWhites] | grind (splits := 20) [reportWhites, Option.isSome]
theorem reportWhites_key  (l : List KmlObj) (x : KmlObj) (h : x ∈ reportWhites  l) : ∃ y ∈ l, y.oid = x.oid := by
  induction l <;> first | grind [reportWhites] | grind (splits := 20) [reportWhites, Option.isSome]
theorem NoDupOids_reportWhites_p  (l : List KmlObj) (h : NoDupOids l) : NoDupOids (reportWhites  l) := by
  induction l <;> first | grind [reportWhites, NoDupOids, reportWhites_key] | grind (splits := 20) [reportWhites, NoDupOids, reportWhites_key, Option.isSome]
theorem NoDupOids_cat_oid (l m : List KmlObj) : NoDupOids (l ++ m) ↔ NoDupOids l ∧ NoDupOids m ∧ ∀ x ∈ l, ∀ y ∈ m, x.oid ≠ y.oid := by
  induction l <;> first | grind [NoDupOids] | grind (splits := 20) [NoDupOids, Option.isSome]
theorem findKmlObj_gs (oid : Nat) (l : List KmlObj) (x : KmlObj) (h : findKmlObj oid l = some x) : x ∈ l ∧ (x.oid == oid) := by
  induction l <;> first | grind [findKmlObj] | grind (splits := 20) [findKmlObj, Option.isSome]
theorem findKmlObj_gn (oid : Nat) (l : List KmlObj) (h : findKmlObj oid l = none) : ∀ x ∈ l, ¬(x.oid == oid) := by
  induction l <;> first | grind [findKmlObj] | grind (splits := 20) [findKmlObj, Option.isSome]
theorem rmKmlObj_gm (oid : Nat) (l : List KmlObj) (x : KmlObj) (h : x ∈ rmKmlObj oid l) : x ∈ l := by
  induction l <;> first | grind [rmKmlObj] | grind (splits := 20) [rmKmlObj, Option.isSome]
theorem rmKmlObj_gk (oid : Nat) (l : List KmlObj) (x : KmlObj) (h : x ∈ l) (hc : ¬(x.oid == oid)) : x ∈ rmKmlObj oid l := by
  induction l <;> first | grind [rmKmlObj] | grind (splits := 20) [rmKmlObj, Option.isSome]
theorem rmKmlObj_findKmlObj_gl (oid : Nat) (l : List KmlObj) (h : (findKmlObj oid l).isSome = true) : (rmKmlObj oid l).length + 1 = l.length := by
  induction l <;> first | grind [rmKmlObj, findKmlObj, Option.isSome] | grind (splits := 20) [rmKmlObj, findKmlObj, Option.isSome, Option.isSome]
theorem countColor_app_add (c : ObjColor) (l m : List KmlObj) : countColor c (l ++ m) = countColor c l + countColor c m := by
  induction l <;> first | grind [countColor] | grind (splits := 20) [countColor, Option.isSome]
theorem countColor_updKmlObj (c : ObjColor) (k : Nat) (fn : KmlObj → KmlObj) (l : List KmlObj) (e : KmlObj) (h : findKmlObj k l = some e) : countColor c (updKmlObj k fn l) + ((if e.color == c then 1 else 0)) = countColor c l + ((if (fn e).color == c then 1 else 0)) := by
  induction l <;> first | grind [findKmlObj, updKmlObj, countColor] | grind (splits := 20) [findKmlObj, updKmlObj, countColor, Option.isSome]
theorem rmKmlObj_idn (k : Nat) (l : List KmlObj) (h : ∀ e ∈ l, e.oid ≠ k) : rmKmlObj k l = l := by
  induction l <;> first | grind [rmKmlObj] | grind (splits := 20) [rmKmlObj, Option.isSome]
theorem rmKmlObj_findKmlObj_l (k : Nat) (l : List KmlObj) (e : KmlObj) (h : NoDupOids l) (h2 : findKmlObj k l = some e) : (rmKmlObj k l).length + 1 = l.length := by
  induction l <;> first | grind [NoDupOids, rmKmlObj, findKmlObj, rmKmlObj_idn] | grind (splits := 20) [NoDupOids, rmKmlObj, findKmlObj, rmKmlObj_idn, Option.isSome]
theorem countColor_findKmlObj_ge (c : ObjColor) (k : Nat) (l : List KmlObj) (e : KmlObj) (h : findKmlObj k l = some e) : ((if e.color == c then 1 else 0)) ≤ countColor c l := by
  induction l <;> first | grind [findKmlObj, countColor] | grind (splits := 20) [findKmlObj, countColor, Option.isSome]
theorem NoDupOids_n_hh (l : List KmlObj) : (NoDupOids l) ↔ (l.map (·.oid)).Nodup := by
  induction l with
  | nil => simp [NoDupOids]
  | cons a0 t ih => simp only [NoDupOids, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupOids_ap_id (a : KmlObj) (l : List KmlObj) (h : NoDupOids l) (h2 : ∀ x ∈ l, x.oid ≠ a.oid) : NoDupOids (l ++ [a]) := by
  rw [NoDupOids_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updKmlObj_oid_s_hh (oid : Nat) (fn : KmlObj → KmlObj) (l : List KmlObj) (hf_fn : ∀ x, (fn x).oid = x.oid) : ((updKmlObj oid fn l).map (·.oid)).Sublist (l.map (·.oid)) := by
  induction l with
  | nil => simp [updKmlObj]
  | cons a0 t ih =>
    simp only [updKmlObj, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupOids_updKmlObj_id (oid : Nat) (fn : KmlObj → KmlObj) (l : List KmlObj) (hf_fn : ∀ x, (fn x).oid = x.oid) (h : NoDupOids l) : NoDupOids (updKmlObj oid fn l) := by
  rw [NoDupOids_n_hh] at h ⊢; exact h.sublist (updKmlObj_oid_s_hh oid fn l hf_fn)
theorem rmKmlObj_oid_s_hh (oid : Nat) (l : List KmlObj) : ((rmKmlObj oid l).map (·.oid)).Sublist (l.map (·.oid)) := by
  induction l with
  | nil => simp [rmKmlObj]
  | cons a0 t ih =>
    simp only [rmKmlObj, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupOids_rmKmlObj_id (oid : Nat) (l : List KmlObj) (h : NoDupOids l) : NoDupOids (rmKmlObj oid l) := by
  rw [NoDupOids_n_hh] at h ⊢; exact h.sublist (rmKmlObj_oid_s_hh oid l)
theorem resetForScan_oid_s_hh  (l : List KmlObj) : ((resetForScan l).map (·.oid)).Sublist (l.map (·.oid)) := by
  induction l with
  | nil => simp [resetForScan]
  | cons a0 t ih =>
    simp only [resetForScan, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupOids_resetForScan_id  (l : List KmlObj) (h : NoDupOids l) : NoDupOids (resetForScan l) := by
  rw [NoDupOids_n_hh] at h ⊢; exact h.sublist (resetForScan_oid_s_hh  l)
theorem reportWhites_oid_s_hh  (l : List KmlObj) : ((reportWhites l).map (·.oid)).Sublist (l.map (·.oid)) := by
  induction l with
  | nil => simp [reportWhites]
  | cons a0 t ih =>
    simp only [reportWhites, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupOids_reportWhites_id  (l : List KmlObj) (h : NoDupOids l) : NoDupOids (reportWhites l) := by
  rw [NoDupOids_n_hh] at h ⊢; exact h.sublist (reportWhites_oid_s_hh  l)
theorem countColor_findKmlObj_fle (c : ObjColor) (k0 : Nat) (l0 : List KmlObj) (e0 : KmlObj) (h : findKmlObj k0 l0 = some e0) : (if e0.color == c then 1 else 0) ≤ countColor c l0 := by
  induction l0 with
  | nil => simp [findKmlObj] at h
  | cons a0 t0 ih =>
    simp only [findKmlObj] at h; split at h
    · cases h; simp only [countColor]; omega
    · have := ih h; simp only [countColor]; omega
theorem countColor_rmKmlObj_frm (c : ObjColor) (k0 : Nat) (l0 : List KmlObj) (e0 : KmlObj) (h : findKmlObj k0 l0 = some e0) : countColor c (rmKmlObj k0 l0) + (if e0.color == c then 1 else 0) = countColor c l0 := by
  induction l0 with
  | nil => simp [findKmlObj] at h
  | cons a0 t0 ih =>
    simp only [findKmlObj] at h; simp only [rmKmlObj]; split at h
    · rename_i c; cases h; simp only [c, if_true, countColor]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, countColor]; omega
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
theorem NoDupOids_KmlObj_oid_uq_hh (l : List KmlObj) (hn : NoDupOids l) (x y : KmlObj) (hx : x ∈ l) (hy : y ∈ l) (e : x.oid = y.oid) : x = y := by
  rw [NoDupOids_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updKmlObj_yw (oid0 : Nat) (fn0 : KmlObj → KmlObj) (l : List KmlObj) (x : KmlObj) (h : x ∈ updKmlObj oid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.oid = oid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updKmlObj] at h
  | cons a0 t ih => simp only [updKmlObj] at h; grind
theorem updKmlObj_yz_hh (oid0 : Nat) (fn0 : KmlObj → KmlObj) (l : List KmlObj) (h : ∀ y ∈ l, y.oid ≠ oid0) : updKmlObj oid0 fn0 l = l := by
  induction l with
  | nil => simp [updKmlObj]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updKmlObj, *]
theorem updKmlObj_oid_yk_hh (oid0 : Nat) (fn0 : KmlObj → KmlObj) (l : List KmlObj) (hf : ∀ y, (fn0 y).oid = y.oid) (hn : (l.map (·.oid)).Nodup) (x : KmlObj) (h : x ∈ updKmlObj oid0 fn0 l) : (x ∈ l ∧ x.oid ≠ oid0) ∨ ∃ y ∈ l, y.oid = oid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updKmlObj] at h
  | cons a0 t ih => have hz := updKmlObj_yz_hh oid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updKmlObj] at h; grind
theorem countColor_updKmlObj_ym_hh (c0 : ObjColor) (oid0 : Nat) (fn0 : KmlObj → KmlObj) (l : List KmlObj) (e : KmlObj) (hn : (l.map (·.oid)).Nodup) (hm : e ∈ l) (hk : e.oid = oid0) : countColor c0 (updKmlObj oid0 fn0 l) + countColor c0 [e] = countColor c0 l + countColor c0 [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updKmlObj_yz_hh oid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updKmlObj, countColor, w, hk]; try omega
    · have := i g; have c : ¬ (a0.oid = oid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updKmlObj, countColor, c] at *; omega
theorem countColor_updKmlObj_NoDupOids_yp_hh (c0 : ObjColor) (oid0 : Nat) (fn0 : KmlObj → KmlObj) (l : List KmlObj) (e : KmlObj) (hn : NoDupOids l) (hm : e ∈ l) (hk : e.oid = oid0) : countColor c0 (updKmlObj oid0 fn0 l) + countColor c0 [e] = countColor c0 l + countColor c0 [fn0 e] := by
  rw [NoDupOids_n_hh] at hn; exact countColor_updKmlObj_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countColor_updKmlObj_NoDupOids_yp_hh => countColor c0 (updKmlObj oid0 fn0 l), e ∈ l
theorem updKmlObj_findKmlObj_fs (oid0 : Nat) (fn0 : KmlObj → KmlObj) (l : List KmlObj) (hf : ∀ y, (fn0 y).oid = y.oid) : findKmlObj oid0 (updKmlObj oid0 fn0 l) = (findKmlObj oid0 l).map fn0 := by
  induction l with
  | nil => simp [updKmlObj, findKmlObj]
  | cons a0 t ih => by_cases c : a0.oid = oid0 <;> simp [updKmlObj, findKmlObj, c, hf, ih]
theorem updKmlObj_findKmlObj_fo (oid0 : Nat) (fn0 : KmlObj → KmlObj) (l : List KmlObj) (j : Nat) (hf : ∀ y, (fn0 y).oid = y.oid) (hj : j ≠ oid0) : findKmlObj j (updKmlObj oid0 fn0 l) = findKmlObj j l := by
  induction l with
  | nil => simp [updKmlObj, findKmlObj]
  | cons a0 t ih => by_cases c : a0.oid = oid0 <;> by_cases c2 : a0.oid = j <;> first | (simp [updKmlObj, findKmlObj, c, c2, hf, ih]; done) | (simp [updKmlObj, findKmlObj, c, c2, hf, ih] <;> simp_all; done) | grind [updKmlObj, findKmlObj]
theorem updKmlObj_NoDupOids_yi_hh (oid0 : Nat) (fn0 : KmlObj → KmlObj) (l : List KmlObj) (y : KmlObj) (hn : NoDupOids l) (h : y ∈ l) : (y ∈ updKmlObj oid0 fn0 l ∧ y.oid ≠ oid0) ∨ (fn0 y ∈ updKmlObj oid0 fn0 l ∧ y.oid = oid0) := by
  rw [NoDupOids_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updKmlObj_yz_hh oid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.oid = oid0
      · exact Or.inr ⟨by simp [updKmlObj, c], c⟩
      · exact Or.inl ⟨by simp [updKmlObj, c], c⟩
    · by_cases c : a0.oid = oid0
      · have e : y.oid ≠ oid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updKmlObj, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updKmlObj, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updKmlObj, c, q.1], q.2⟩
grind_pattern updKmlObj_NoDupOids_yi_hh => updKmlObj oid0 fn0 l, y ∈ l
theorem updKmlObj_NoDupOids_ye_hh (oid0 : Nat) (fn0 : KmlObj → KmlObj) (l : List KmlObj) (e x : KmlObj) (hf : ∀ y, (fn0 y).oid = y.oid) (hn : NoDupOids l) (hm : e ∈ l) (hk : e.oid = oid0) (h : x ∈ updKmlObj oid0 fn0 l) : (x ∈ l ∧ x.oid ≠ oid0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupOids_n_hh] at q
  rcases updKmlObj_oid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupOids_KmlObj_oid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updKmlObj_NoDupOids_ye_hh => x ∈ updKmlObj oid0 fn0 l, e ∈ l
theorem updKmlObj_NoDupOids_yk (oid0 : Nat) (fn0 : KmlObj → KmlObj) (l : List KmlObj) (hf : ∀ y, (fn0 y).oid = y.oid) (hn : NoDupOids l) (x : KmlObj) (h : x ∈ updKmlObj oid0 fn0 l) : (x ∈ l ∧ x.oid ≠ oid0) ∨ ∃ y ∈ l, y.oid = oid0 ∧ x = fn0 y := by
  rw [NoDupOids_n_hh] at hn; exact updKmlObj_oid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findKmlObj_pk_hh (oid0 : Nat) (l : List KmlObj) (e : KmlObj) (h : findKmlObj oid0 l = some e) : e ∈ l ∧ (e.oid == oid0) := by
  induction l generalizing e with
  | nil => simp [findKmlObj] at h
  | cons a0 t ih => first | grind [findKmlObj] | (simp only [findKmlObj] at h; (repeat' split at h) <;> grind)
grind_pattern findKmlObj_pk_hh => findKmlObj oid0 l, some e
theorem findKmlObj_pk (oid0 : Nat) (l : List KmlObj) (e : KmlObj) (h : findKmlObj oid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findKmlObj] at h
  | cons a0 t ih => first | grind [findKmlObj] | (simp only [findKmlObj] at h; (repeat' split at h) <;> grind)
theorem countColor_ml_hh (c0 : ObjColor) (l : List KmlObj) (e : KmlObj) (h : e ∈ l) : countColor c0 [e] ≤ countColor c0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countColor]; omega
                    · have := ih g; simp only [countColor] at *; omega
grind_pattern countColor_ml_hh => countColor c0 l, e ∈ l
theorem reportWhites_mp_hh  (l : List KmlObj) : reportWhites l = l.map (fun y => (if y.color == .white then { y with reported := true } else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [reportWhites, List.map_cons, ih]
theorem reportWhites_mp_e_hh  (l : List KmlObj) (x : KmlObj) (h : x ∈ reportWhites l) : ∃ y ∈ l, x = (if y.color == .white then { y with reported := true } else y) := by
  rw [reportWhites_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern reportWhites_mp_e_hh => x ∈ reportWhites l
theorem rmKmlObj_rz_hh (oid0 : Nat) (l : List KmlObj) (h : ∀ y ∈ l, y.oid ≠ oid0) : rmKmlObj oid0 l = l := by
  induction l with
  | nil => simp [rmKmlObj]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [rmKmlObj, *]
theorem rmKmlObj_rk_hh (oid0 : Nat) (l : List KmlObj) (hn : (l.map (·.oid)).Nodup) (x : KmlObj) : x ∈ rmKmlObj oid0 l ↔ x ∈ l ∧ x.oid ≠ oid0 := by
  induction l with
  | nil => simp [rmKmlObj]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := rmKmlObj_rz_hh oid0 t; have hm : ∀ y ∈ t, y.oid ≠ a0.oid := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.oid = oid0
    · have w := hz (by rw [← c]; exact hm); simp [rmKmlObj, c, w]; grind
    · simp [rmKmlObj, c, i]; grind
theorem countColor_rmKmlObj_rm_hh (c0 : ObjColor) (oid0 : Nat) (l : List KmlObj) (e : KmlObj) (hn : (l.map (·.oid)).Nodup) (hm : e ∈ l) (hk : e.oid = oid0) : countColor c0 (rmKmlObj oid0 l) + countColor c0 [e] = countColor c0 l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := rmKmlObj_rz_hh oid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [rmKmlObj, countColor, w, hk]; try omega
    · have := i g; have c : ¬ (a0.oid = oid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [rmKmlObj, countColor, c] at *; omega
theorem List_length_rmKmlObj_rm_hh  (oid0 : Nat) (l : List KmlObj) (e : KmlObj) (hn : (l.map (·.oid)).Nodup) (hm : e ∈ l) (hk : e.oid = oid0) : List.length  (rmKmlObj oid0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := rmKmlObj_rz_hh oid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [rmKmlObj, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.oid = oid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [rmKmlObj, List.length_cons, c] at *; omega
theorem rmKmlObj_NoDupOids_ri (oid0 : Nat) (l : List KmlObj) (hn : NoDupOids l) (x : KmlObj) (h : x ∈ rmKmlObj oid0 l) : x ∈ l ∧ x.oid ≠ oid0 := by
  rw [NoDupOids_n_hh] at hn; exact (rmKmlObj_rk_hh _ l hn x).1 h
theorem countColor_rmKmlObj_NoDupOids_rp_hh (c0 : ObjColor) (oid0 : Nat) (l : List KmlObj) (e : KmlObj) (hn : NoDupOids l) (hm : e ∈ l) (hk : e.oid = oid0) : countColor c0 (rmKmlObj oid0 l) + countColor c0 [e] = countColor c0 l := by
  rw [NoDupOids_n_hh] at hn; exact countColor_rmKmlObj_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countColor_rmKmlObj_NoDupOids_rp_hh => countColor c0 (rmKmlObj oid0 l), e ∈ l
theorem List_length_rmKmlObj_NoDupOids_rp_hh  (oid0 : Nat) (l : List KmlObj) (e : KmlObj) (hn : NoDupOids l) (hm : e ∈ l) (hk : e.oid = oid0) : List.length  (rmKmlObj oid0 l) + List.length  [e] = List.length  l := by
  rw [NoDupOids_n_hh] at hn; exact List_length_rmKmlObj_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_rmKmlObj_NoDupOids_rp_hh => List.length  (rmKmlObj oid0 l), e ∈ l
theorem countColor_rmKmlObj_lx_hh (c1 : ObjColor) (oid0 : Nat) (l : List KmlObj) : countColor c1 (rmKmlObj oid0 l) ≤ countColor c1 l := by
  induction l with
  | nil => simp [rmKmlObj, countColor]
  | cons a0 t ih => simp only [rmKmlObj, countColor]; (repeat' split) <;> simp_all [countColor] <;> omega
grind_pattern countColor_rmKmlObj_lx_hh => countColor c1 (rmKmlObj oid0 l)
theorem countColor_reportWhites_lx_hh (c1 : ObjColor)  (l : List KmlObj) : countColor c1 (reportWhites l) ≤ countColor c1 l := by
  induction l with
  | nil => simp [reportWhites, countColor]
  | cons a0 t ih => simp only [reportWhites, countColor]; (repeat' split) <;> simp_all [countColor] <;> omega
grind_pattern countColor_reportWhites_lx_hh => countColor c1 (reportWhites l)
theorem NoDupOids_pw_hh (l : List KmlObj) : NoDupOids l ↔ l.Pairwise (fun uu vv => uu.oid ≠ vv.oid) := by
  induction l with
  | nil => simp [NoDupOids]
  | cons a t ih => first | (simp only [NoDupOids, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupOids]
    | cons c u =>
      simp only [NoDupOids] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupOids_sl_hh (l m : List KmlObj) (h : m.Sublist l) (h2 : NoDupOids l) : NoDupOids m := by
  rw [NoDupOids_pw_hh] at *; exact h2.sublist h
theorem NoDupOids_tail_sq (l : List KmlObj) (h : NoDupOids l) : NoDupOids l.tail := NoDupOids_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupOids_dropLast_sq (l : List KmlObj) (h : NoDupOids l) : NoDupOids l.dropLast := NoDupOids_sl_hh _ _ (List.dropLast_sublist _) h
theorem rmKmlObj_sb_hh (oid0 : Nat) (l : List KmlObj) : (rmKmlObj oid0 l).Sublist l := by
  induction l with
  | nil => simp [rmKmlObj]
  | cons a0 t ih => simp only [rmKmlObj]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | exact List.Sublist.refl _
theorem NoDupOids_rmKmlObj_sq (oid0 : Nat) (l : List KmlObj) (h : NoDupOids l) : NoDupOids (rmKmlObj oid0 l) := NoDupOids_sl_hh _ _ (rmKmlObj_sb_hh oid0 l) h
--auto
theorem cl (l : List KmlObj) : countColor .white l + countColor .gray l + countColor .black l = l.length := by
  have e : (ObjColor.white == ObjColor.white) = true ∧ (ObjColor.white == ObjColor.gray) = false ∧ (ObjColor.white == ObjColor.black) = false ∧ (ObjColor.gray == ObjColor.white) = false ∧ (ObjColor.gray == ObjColor.gray) = true ∧ (ObjColor.gray == ObjColor.black) = false ∧ (ObjColor.black == ObjColor.white) = false ∧ (ObjColor.black == ObjColor.gray) = false ∧ (ObjColor.black == ObjColor.black) = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  induction l with
  | nil => rfl
  | cons a t ih => simp only [countColor, List.length_cons]; cases a.color <;> simp only [e, if_true, Bool.false_eq_true, if_false] <;> omega
theorem rm (l : List KmlObj) : ∀ o ∈ resetForScan l, ∃ x ∈ l, o.minCount = x.minCount ∧ o.reported = x.reported ∧ o.refCount = 0 ∧ (o.minCount = 0 → o.color = .gray) ∧ (o.color = .white → 0 < o.minCount) := by
  induction l with
  | nil => intro o h; cases h
  | cons a t ih =>
    intro o h; simp only [resetForScan] at h; rcases List.mem_cons.1 h with g | g
    · refine ⟨a, by simp, ?_⟩; rw [g]; refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;> dsimp only <;> by_cases c : a.minCount = 0
      · simp [c]
      · intro q; exact absurd q c
      · simp [c]
      · intro _; omega
    · obtain ⟨x, x1, x2⟩ := ih o g; exact ⟨x, List.mem_cons_of_mem _ x1, x2⟩
theorem rb (l : List KmlObj) : countColor .black (resetForScan l) = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [resetForScan, countColor, ih]; split <;> rfl
theorem rc (c : ObjColor) (l : List KmlObj) : countColor c (reportWhites l) = countColor c l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [reportWhites, countColor, ih]; split <;> rfl
def II (l : List KmlObj) : Prop := NoDupOids l ∧ (∀ o, o ∈ l → (o.minCount = 0 → o.color ≠ .white ∧ o.reported = false)) ∧ (∀ o, o ∈ l → (o.color = .white → o.refCount < o.minCount))
theorem um (t : Nat) (fn : KmlObj → KmlObj) (l : List KmlObj) : ∀ o ∈ updKmlObj t fn l, o ∈ l ∨ ∃ y ∈ l, o = fn y := by
  induction l with
  | nil => intro o h; cases h
  | cons a r ih =>
    intro o h; simp only [updKmlObj] at h; split at h <;> rcases List.mem_cons.1 h with g | g
    · exact Or.inr ⟨a, by simp, g⟩
    · exact Or.inl (List.mem_cons_of_mem _ g)
    · exact Or.inl (by simp [g])
    · rcases ih o g with z | ⟨y, y1, y2⟩
      · exact Or.inl (List.mem_cons_of_mem _ z)
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ y1, y2⟩
theorem un (t : Nat) (fn : KmlObj → KmlObj) (hf : ∀ o, (fn o).oid = o.oid) (l : List KmlObj) (n : NoDupOids l) : NoDupOids (updKmlObj t fn l) := by
  induction l with
  | nil => trivial
  | cons a r ih =>
    simp only [updKmlObj]; split
    · exact ⟨fun x hx => by rw [hf]; exact n.1 x hx, n.2⟩
    · refine ⟨fun x hx => ?_, ih n.2⟩; rcases um t fn r x hx with z | ⟨y, y1, y2⟩
      · exact n.1 x z
      · rw [y2, hf]; exact n.1 y y1
theorem iu (t : Nat) (fn : KmlObj → KmlObj) (hf : ∀ o, (fn o).oid = o.oid) (l : List KmlObj) (h : II l) (g : ∀ o, (o.minCount = 0 → o.color ≠ .white ∧ o.reported = false) → (o.color = .white → o.refCount < o.minCount) → ((fn o).minCount = 0 → (fn o).color ≠ .white ∧ (fn o).reported = false) ∧ ((fn o).color = .white → (fn o).refCount < (fn o).minCount)) : II (updKmlObj t fn l) := by
  refine ⟨un t fn hf l h.1, fun o m => ?_, fun o m => ?_⟩ <;> rcases um t fn l o m with z | ⟨y, y1, y2⟩
  · exact h.2.1 o z
  · rw [y2]; exact (g y (h.2.1 y y1) (h.2.2 y y1)).1
  · exact h.2.2 o z
  · rw [y2]; exact (g y (h.2.1 y y1) (h.2.2 y y1)).2
theorem im (t : Nat) (l : List KmlObj) (h : II l) : II (markRefTarget t l) := by
  unfold markRefTarget; refine iu _ _ (by intro o; rfl) _ h (fun o a b => ⟨fun q => ?_, fun q => ?_⟩) <;> dsimp only at q ⊢
  · refine ⟨?_, (a q).2⟩; split
    · intro z; cases z
    · exact (a q).1
  · split at q
    · cases q
    · rename_i c; have r := b q; rw [q] at c; simp only [Bool.and_eq_true, decide_eq_true_eq] at c; have : ¬ o.minCount ≤ o.refCount + 1 := fun z => c ⟨rfl, z⟩; omega
theorem ia (r : List Nat) : ∀ l, II l → II (applyRefs r l) := by
  induction r with
  | nil => exact fun l h => h
  | cons t r ih => exact fun l h => ih _ (im t l h)
theorem sg (s : KmlState) (h : ValidKml s) (k : Nat) (r : List Nat) : II (applyRefs r (updKmlObj k (fun x => { x with color := .black }) s.objs)) :=
  ia r _ (iu _ _ (by intro o; rfl) _ ⟨h.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩ (fun o a _ => ⟨fun q => ⟨fun z => (by cases z), (a q).2⟩, fun z => (by cases z)⟩))
--nohint cl
--nohint rm
--nohint rb
--nohint rc
--nohint II
--nohint um
--nohint un
--nohint iu
--nohint im
--nohint ia
--nohint sg

set_option maxHeartbeats 0 in
theorem step_ok (s : KmlState) (op : KmlOp) (h : ValidKml s) : ValidKml (stepKml s op) := by
  have hv0 := h
  simp only [ValidKml] at h
  cases op <;> (try simp only [stepKml]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidKml]); (repeat' apply And.intro)))
  · grind [findKmlObj, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_gs, findKmlObj_gn, findKmlObj_pk]
  · grind [findKmlObj, NoDupOids, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_uniq, NoDupOids_append, NoDupOids_cat_oid, findKmlObj_gs, findKmlObj_gn, NoDupOids_ap_id, findKmlObj_pk, NoDupOids_tail_sq, NoDupOids_dropLast_sq]
  · grind [findKmlObj, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_gs, findKmlObj_gn, findKmlObj_pk]
  · grind [findKmlObj, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_gs, findKmlObj_gn, findKmlObj_pk]
  · grind [findKmlObj, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_gs, findKmlObj_gn, findKmlObj_pk]
  · grind [findKmlObj, countColor, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_gs, findKmlObj_gn, countColor_app_add, findKmlObj_pk]
  · grind [findKmlObj, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_gs, findKmlObj_gn, findKmlObj_pk]
  · grind [findKmlObj, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_gs, findKmlObj_gn, findKmlObj_pk]
  · grind [findKmlObj, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_gs, findKmlObj_gn, findKmlObj_pk]
  · grind [findKmlObj, NoDupOids, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_uniq, NoDupOids_append, NoDupOids_cat_oid, findKmlObj_gs, findKmlObj_gn, NoDupOids_ap_id, findKmlObj_pk, NoDupOids_tail_sq, NoDupOids_dropLast_sq]
  · grind [findKmlObj, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_gs, findKmlObj_gn, findKmlObj_pk]
  · grind [findKmlObj, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_gs, findKmlObj_gn, findKmlObj_pk]
  · grind [findKmlObj, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_gs, findKmlObj_gn, findKmlObj_pk]
  · grind [findKmlObj, countColor, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_gs, findKmlObj_gn, countColor_app_add, findKmlObj_pk]
  · grind [findKmlObj, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_gs, findKmlObj_gn, findKmlObj_pk]
  · grind [findKmlObj, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_gs, findKmlObj_gn, findKmlObj_pk]
  · grind [findKmlObj, updKmlObj, NoDupOids, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_uniq, updKmlObj_mem, updKmlObj_same, updKmlObj_other, updKmlObj_memk, updKmlObj_length, NoDupOids_updKmlObj, NoDupOids_append, NoDupOids_cat_oid, findKmlObj_gs, findKmlObj_gn, NoDupOids_ap_id, NoDupOids_updKmlObj_id, updKmlObj_yw, updKmlObj_findKmlObj_fs, updKmlObj_findKmlObj_fo, updKmlObj_NoDupOids_yk, findKmlObj_pk, NoDupOids_tail_sq, NoDupOids_dropLast_sq]
  · grind [findKmlObj, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_gs, findKmlObj_gn, findKmlObj_pk]
  · grind [findKmlObj, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_gs, findKmlObj_gn, findKmlObj_pk]
  · grind [findKmlObj, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_gs, findKmlObj_gn, findKmlObj_pk]
  · exact cl _
  · grind [findKmlObj, updKmlObj, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, updKmlObj_mem, updKmlObj_same, updKmlObj_other, updKmlObj_length, findKmlObj_gs, findKmlObj_gn, updKmlObj_yw, updKmlObj_findKmlObj_fs, updKmlObj_findKmlObj_fo, findKmlObj_pk]
  · grind [findKmlObj, updKmlObj, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, updKmlObj_mem, updKmlObj_same, updKmlObj_other, updKmlObj_length, findKmlObj_gs, findKmlObj_gn, updKmlObj_yw, updKmlObj_findKmlObj_fs, updKmlObj_findKmlObj_fo, findKmlObj_pk]
  · grind [findKmlObj, rmKmlObj, NoDupOids, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_uniq, rmKmlObj_len, rmKmlObj_mem, NoDupOids_rmKmlObj, rmKmlObj_ne, NoDupOids_append, NoDupOids_cat_oid, findKmlObj_gs, findKmlObj_gn, rmKmlObj_gm, rmKmlObj_gk, rmKmlObj_findKmlObj_gl, rmKmlObj_idn, rmKmlObj_findKmlObj_l, NoDupOids_ap_id, NoDupOids_rmKmlObj_id, findKmlObj_pk, rmKmlObj_NoDupOids_ri, NoDupOids_tail_sq, NoDupOids_dropLast_sq, NoDupOids_rmKmlObj_sq]
  · grind [findKmlObj, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_gs, findKmlObj_gn, findKmlObj_pk]
  · grind [findKmlObj, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_gs, findKmlObj_gn, findKmlObj_pk]
  · grind [findKmlObj, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_gs, findKmlObj_gn, findKmlObj_pk]
  · exact cl _
  · grind [findKmlObj, rmKmlObj, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, rmKmlObj_len, rmKmlObj_mem, findKmlObj_gs, findKmlObj_gn, rmKmlObj_gm, rmKmlObj_gk, rmKmlObj_findKmlObj_gl, rmKmlObj_idn, findKmlObj_pk]
  · grind [findKmlObj, rmKmlObj, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, rmKmlObj_len, rmKmlObj_mem, findKmlObj_gs, findKmlObj_gn, rmKmlObj_gm, rmKmlObj_gk, rmKmlObj_findKmlObj_gl, rmKmlObj_idn, findKmlObj_pk]
  · grind [resetForScan, NoDupOids, NoDupOids_append, resetForScan_len_le, resetForScan_len_eq, resetForScan_key, NoDupOids_resetForScan_p, NoDupOids_cat_oid, NoDupOids_ap_id, NoDupOids_resetForScan_id, NoDupOids_tail_sq, NoDupOids_dropLast_sq]
  · grind []
  · grind []
  · exact (rb _).symm
  · have a := cl (resetForScan s.objs); rw [rb] at a; exact a
  · intro o m q; obtain ⟨x, x1, x2, x3, _, x5, _⟩ := rm _ o m; refine ⟨fun z => ?_, ?_⟩
    · rw [x5 q] at z; cases z
    · rw [x3]; exact (h.2.2.2.2.2.1 x x1 (x2 ▸ q)).2
  · intro o m q; obtain ⟨x, _, _, _, x4, _, x6⟩ := rm _ o m; rw [x4]; exact x6 q
  · exact (sg s h _ _).1
  · grind [findKmlObj, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_gs, findKmlObj_gn, findKmlObj_pk]
  · grind [findKmlObj, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_gs, findKmlObj_gn, findKmlObj_pk]
  · grind [findKmlObj, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_gs, findKmlObj_gn, findKmlObj_pk]
  · exact cl _
  · exact (sg s h _ _).2.1
  · exact (sg s h _ _).2.2
  · grind [reportWhites, NoDupOids, NoDupOids_append, reportWhites_len_le, reportWhites_len_eq, reportWhites_key, NoDupOids_reportWhites_p, NoDupOids_cat_oid, NoDupOids_ap_id, NoDupOids_reportWhites_id, NoDupOids_tail_sq, NoDupOids_dropLast_sq]
  · rw [rc]; exact h.2.1
  · grind [countColor, reportWhites, reportWhites_len_le, reportWhites_len_eq, reportWhites_key, countColor_app_add]
  · rw [rc]; exact h.2.2.2.1
  · grind [reportWhites, reportWhites_len_le, reportWhites_len_eq, reportWhites_key]
  · grind [reportWhites, reportWhites_len_le, reportWhites_len_eq, reportWhites_key]
  · grind [reportWhites, reportWhites_len_le, reportWhites_len_eq, reportWhites_key]
theorem run_ok (ops : List KmlOp) : ∀ s, ValidKml s → ValidKml (runKml s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidKml (initKml ) := by
  first | (simp [ValidKml, initKml, findKmlObj, updKmlObj, rmKmlObj, countColor, resetForScan, markRefTarget, applyRefs, reportWhites, NoDupOids, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_uniq, updKmlObj_mem, updKmlObj_same, updKmlObj_other, updKmlObj_memk, rmKmlObj_len, updKmlObj_length, NoDupOids_updKmlObj, rmKmlObj_mem, NoDupOids_rmKmlObj, rmKmlObj_ne, NoDupOids_append, resetForScan_len_le, resetForScan_len_eq, resetForScan_key, NoDupOids_resetForScan_p, reportWhites_len_le, reportWhites_len_eq, reportWhites_key, NoDupOids_reportWhites_p, NoDupOids_cat_oid, findKmlObj_gs, findKmlObj_gn, rmKmlObj_gm, rmKmlObj_gk, rmKmlObj_findKmlObj_gl, countColor_app_add, countColor_updKmlObj, rmKmlObj_idn, rmKmlObj_findKmlObj_l, countColor_findKmlObj_ge, NoDupOids_ap_id, NoDupOids_updKmlObj_id, NoDupOids_rmKmlObj_id, NoDupOids_resetForScan_id, NoDupOids_reportWhites_id, countColor_findKmlObj_fle, countColor_rmKmlObj_frm, updKmlObj_yw, updKmlObj_findKmlObj_fs, updKmlObj_findKmlObj_fo, updKmlObj_NoDupOids_yk, findKmlObj_pk, rmKmlObj_NoDupOids_ri, NoDupOids_tail_sq, NoDupOids_dropLast_sq, NoDupOids_rmKmlObj_sq]; done) | grind [ValidKml, initKml, findKmlObj, updKmlObj, rmKmlObj, countColor, resetForScan, markRefTarget, applyRefs, reportWhites, NoDupOids, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_uniq, updKmlObj_mem, updKmlObj_same, updKmlObj_other, updKmlObj_memk, rmKmlObj_len, updKmlObj_length, NoDupOids_updKmlObj, rmKmlObj_mem, NoDupOids_rmKmlObj, rmKmlObj_ne, NoDupOids_append, resetForScan_len_le, resetForScan_len_eq, resetForScan_key, NoDupOids_resetForScan_p, reportWhites_len_le, reportWhites_len_eq, reportWhites_key, NoDupOids_reportWhites_p, NoDupOids_cat_oid, findKmlObj_gs, findKmlObj_gn, rmKmlObj_gm, rmKmlObj_gk, rmKmlObj_findKmlObj_gl, countColor_app_add, countColor_updKmlObj, rmKmlObj_idn, rmKmlObj_findKmlObj_l, countColor_findKmlObj_ge, NoDupOids_ap_id, NoDupOids_updKmlObj_id, NoDupOids_rmKmlObj_id, NoDupOids_resetForScan_id, NoDupOids_reportWhites_id, countColor_findKmlObj_fle, countColor_rmKmlObj_frm, updKmlObj_yw, updKmlObj_findKmlObj_fs, updKmlObj_findKmlObj_fo, updKmlObj_NoDupOids_yk, findKmlObj_pk, rmKmlObj_NoDupOids_ri, NoDupOids_tail_sq, NoDupOids_dropLast_sq, NoDupOids_rmKmlObj_sq] | (simp [ValidKml, initKml, findKmlObj, updKmlObj, rmKmlObj, countColor, resetForScan, markRefTarget, applyRefs, reportWhites, NoDupOids, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_uniq, updKmlObj_mem, updKmlObj_same, updKmlObj_other, updKmlObj_memk, rmKmlObj_len, updKmlObj_length, NoDupOids_updKmlObj, rmKmlObj_mem, NoDupOids_rmKmlObj, rmKmlObj_ne, NoDupOids_append, resetForScan_len_le, resetForScan_len_eq, resetForScan_key, NoDupOids_resetForScan_p, reportWhites_len_le, reportWhites_len_eq, reportWhites_key, NoDupOids_reportWhites_p, NoDupOids_cat_oid, findKmlObj_gs, findKmlObj_gn, rmKmlObj_gm, rmKmlObj_gk, rmKmlObj_findKmlObj_gl, countColor_app_add, countColor_updKmlObj, rmKmlObj_idn, rmKmlObj_findKmlObj_l, countColor_findKmlObj_ge, NoDupOids_ap_id, NoDupOids_updKmlObj_id, NoDupOids_rmKmlObj_id, NoDupOids_resetForScan_id, NoDupOids_reportWhites_id, countColor_findKmlObj_fle, countColor_rmKmlObj_frm, updKmlObj_yw, updKmlObj_findKmlObj_fs, updKmlObj_findKmlObj_fo, updKmlObj_NoDupOids_yk, findKmlObj_pk, rmKmlObj_NoDupOids_ri, NoDupOids_tail_sq, NoDupOids_dropLast_sq, NoDupOids_rmKmlObj_sq]; omega)
theorem reach_ok  (ops : List KmlOp) : ValidKml (runKml (initKml ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runKml (initKml ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidKml, initKml, findKmlObj, updKmlObj, rmKmlObj, countColor, resetForScan, markRefTarget, applyRefs, reportWhites, NoDupOids, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_uniq, updKmlObj_mem, updKmlObj_same, updKmlObj_other, updKmlObj_memk, rmKmlObj_len, updKmlObj_length, NoDupOids_updKmlObj, rmKmlObj_mem, NoDupOids_rmKmlObj, rmKmlObj_ne, NoDupOids_append, resetForScan_len_le, resetForScan_len_eq, resetForScan_key, NoDupOids_resetForScan_p, reportWhites_len_le, reportWhites_len_eq, reportWhites_key, NoDupOids_reportWhites_p, NoDupOids_cat_oid, findKmlObj_gs, findKmlObj_gn, rmKmlObj_gm, rmKmlObj_gk, rmKmlObj_findKmlObj_gl, countColor_app_add, countColor_updKmlObj, rmKmlObj_idn, rmKmlObj_findKmlObj_l, countColor_findKmlObj_ge, NoDupOids_ap_id, NoDupOids_updKmlObj_id, NoDupOids_rmKmlObj_id, NoDupOids_resetForScan_id, NoDupOids_reportWhites_id, countColor_findKmlObj_fle, countColor_rmKmlObj_frm, updKmlObj_yw, updKmlObj_findKmlObj_fs, updKmlObj_findKmlObj_fo, updKmlObj_NoDupOids_yk, findKmlObj_pk, rmKmlObj_NoDupOids_ri, NoDupOids_tail_sq, NoDupOids_dropLast_sq, NoDupOids_rmKmlObj_sq]; done) | grind [ValidKml, initKml, findKmlObj, updKmlObj, rmKmlObj, countColor, resetForScan, markRefTarget, applyRefs, reportWhites, NoDupOids, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_uniq, updKmlObj_mem, updKmlObj_same, updKmlObj_other, updKmlObj_memk, rmKmlObj_len, updKmlObj_length, NoDupOids_updKmlObj, rmKmlObj_mem, NoDupOids_rmKmlObj, rmKmlObj_ne, NoDupOids_append, resetForScan_len_le, resetForScan_len_eq, resetForScan_key, NoDupOids_resetForScan_p, reportWhites_len_le, reportWhites_len_eq, reportWhites_key, NoDupOids_reportWhites_p, NoDupOids_cat_oid, findKmlObj_gs, findKmlObj_gn, rmKmlObj_gm, rmKmlObj_gk, rmKmlObj_findKmlObj_gl, countColor_app_add, countColor_updKmlObj, rmKmlObj_idn, rmKmlObj_findKmlObj_l, countColor_findKmlObj_ge, NoDupOids_ap_id, NoDupOids_updKmlObj_id, NoDupOids_rmKmlObj_id, NoDupOids_resetForScan_id, NoDupOids_reportWhites_id, countColor_findKmlObj_fle, countColor_rmKmlObj_frm, updKmlObj_yw, updKmlObj_findKmlObj_fs, updKmlObj_findKmlObj_fo, updKmlObj_NoDupOids_yk, findKmlObj_pk, rmKmlObj_NoDupOids_ri, NoDupOids_tail_sq, NoDupOids_dropLast_sq, NoDupOids_rmKmlObj_sq] | (simp [ValidKml, initKml, findKmlObj, updKmlObj, rmKmlObj, countColor, resetForScan, markRefTarget, applyRefs, reportWhites, NoDupOids, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_uniq, updKmlObj_mem, updKmlObj_same, updKmlObj_other, updKmlObj_memk, rmKmlObj_len, updKmlObj_length, NoDupOids_updKmlObj, rmKmlObj_mem, NoDupOids_rmKmlObj, rmKmlObj_ne, NoDupOids_append, resetForScan_len_le, resetForScan_len_eq, resetForScan_key, NoDupOids_resetForScan_p, reportWhites_len_le, reportWhites_len_eq, reportWhites_key, NoDupOids_reportWhites_p, NoDupOids_cat_oid, findKmlObj_gs, findKmlObj_gn, rmKmlObj_gm, rmKmlObj_gk, rmKmlObj_findKmlObj_gl, countColor_app_add, countColor_updKmlObj, rmKmlObj_idn, rmKmlObj_findKmlObj_l, countColor_findKmlObj_ge, NoDupOids_ap_id, NoDupOids_updKmlObj_id, NoDupOids_rmKmlObj_id, NoDupOids_resetForScan_id, NoDupOids_reportWhites_id, countColor_findKmlObj_fle, countColor_rmKmlObj_frm, updKmlObj_yw, updKmlObj_findKmlObj_fs, updKmlObj_findKmlObj_fo, updKmlObj_NoDupOids_yk, findKmlObj_pk, rmKmlObj_NoDupOids_ri, NoDupOids_tail_sq, NoDupOids_dropLast_sq, NoDupOids_rmKmlObj_sq]; omega))
  · (simp_all [findKmlObj, updKmlObj, rmKmlObj, countColor, resetForScan, markRefTarget, applyRefs, reportWhites, initKml, stepKml, runKml, NoDupOids, ValidKml, kmlWitnessTrace, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_uniq, updKmlObj_mem, updKmlObj_same, updKmlObj_other, updKmlObj_memk, rmKmlObj_len, updKmlObj_length, NoDupOids_updKmlObj, rmKmlObj_mem, NoDupOids_rmKmlObj, rmKmlObj_ne, NoDupOids_append, resetForScan_len_le, resetForScan_len_eq, resetForScan_key, NoDupOids_resetForScan_p, reportWhites_len_le, reportWhites_len_eq, reportWhites_key, NoDupOids_reportWhites_p, NoDupOids_cat_oid, findKmlObj_gs, findKmlObj_gn, rmKmlObj_gm, rmKmlObj_gk, rmKmlObj_findKmlObj_gl, countColor_app_add, countColor_updKmlObj, rmKmlObj_idn, rmKmlObj_findKmlObj_l, countColor_findKmlObj_ge, NoDupOids_ap_id, NoDupOids_updKmlObj_id, NoDupOids_rmKmlObj_id, NoDupOids_resetForScan_id, NoDupOids_reportWhites_id, countColor_findKmlObj_fle, countColor_rmKmlObj_frm, updKmlObj_yw, updKmlObj_findKmlObj_fs, updKmlObj_findKmlObj_fo, updKmlObj_NoDupOids_yk, findKmlObj_pk, rmKmlObj_NoDupOids_ri, NoDupOids_tail_sq, NoDupOids_dropLast_sq, NoDupOids_rmKmlObj_sq]; done)
  · (simp_all [findKmlObj, updKmlObj, rmKmlObj, countColor, resetForScan, markRefTarget, applyRefs, reportWhites, initKml, stepKml, runKml, NoDupOids, ValidKml, kmlWitnessTrace, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_uniq, updKmlObj_mem, updKmlObj_same, updKmlObj_other, updKmlObj_memk, rmKmlObj_len, updKmlObj_length, NoDupOids_updKmlObj, rmKmlObj_mem, NoDupOids_rmKmlObj, rmKmlObj_ne, NoDupOids_append, resetForScan_len_le, resetForScan_len_eq, resetForScan_key, NoDupOids_resetForScan_p, reportWhites_len_le, reportWhites_len_eq, reportWhites_key, NoDupOids_reportWhites_p, NoDupOids_cat_oid, findKmlObj_gs, findKmlObj_gn, rmKmlObj_gm, rmKmlObj_gk, rmKmlObj_findKmlObj_gl, countColor_app_add, countColor_updKmlObj, rmKmlObj_idn, rmKmlObj_findKmlObj_l, countColor_findKmlObj_ge, NoDupOids_ap_id, NoDupOids_updKmlObj_id, NoDupOids_rmKmlObj_id, NoDupOids_resetForScan_id, NoDupOids_reportWhites_id, countColor_findKmlObj_fle, countColor_rmKmlObj_frm, updKmlObj_yw, updKmlObj_findKmlObj_fs, updKmlObj_findKmlObj_fo, updKmlObj_NoDupOids_yk, findKmlObj_pk, rmKmlObj_NoDupOids_ri, NoDupOids_tail_sq, NoDupOids_dropLast_sq, NoDupOids_rmKmlObj_sq]; done)
  · rename_i s h sc o m q; have k : (stepKml s .startScan).objs = resetForScan s.objs := by simp [stepKml, sc]
    rw [k] at m; obtain ⟨_, _, _, _, _, x5, _⟩ := rm _ o m; exact x5 q
  · (simp_all [findKmlObj, updKmlObj, rmKmlObj, countColor, resetForScan, markRefTarget, applyRefs, reportWhites, initKml, stepKml, runKml, NoDupOids, ValidKml, kmlWitnessTrace, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_uniq, updKmlObj_mem, updKmlObj_same, updKmlObj_other, updKmlObj_memk, rmKmlObj_len, updKmlObj_length, NoDupOids_updKmlObj, rmKmlObj_mem, NoDupOids_rmKmlObj, rmKmlObj_ne, NoDupOids_append, resetForScan_len_le, resetForScan_len_eq, resetForScan_key, NoDupOids_resetForScan_p, reportWhites_len_le, reportWhites_len_eq, reportWhites_key, NoDupOids_reportWhites_p, NoDupOids_cat_oid, findKmlObj_gs, findKmlObj_gn, rmKmlObj_gm, rmKmlObj_gk, rmKmlObj_findKmlObj_gl, countColor_app_add, countColor_updKmlObj, rmKmlObj_idn, rmKmlObj_findKmlObj_l, countColor_findKmlObj_ge, NoDupOids_ap_id, NoDupOids_updKmlObj_id, NoDupOids_rmKmlObj_id, NoDupOids_resetForScan_id, NoDupOids_reportWhites_id, countColor_findKmlObj_fle, countColor_rmKmlObj_frm, updKmlObj_yw, updKmlObj_findKmlObj_fs, updKmlObj_findKmlObj_fo, updKmlObj_NoDupOids_yk, findKmlObj_pk, rmKmlObj_NoDupOids_ri, NoDupOids_tail_sq, NoDupOids_dropLast_sq, NoDupOids_rmKmlObj_sq]; done)
  · (simp_all [findKmlObj, updKmlObj, rmKmlObj, countColor, resetForScan, markRefTarget, applyRefs, reportWhites, initKml, stepKml, runKml, NoDupOids, ValidKml, kmlWitnessTrace, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_uniq, updKmlObj_mem, updKmlObj_same, updKmlObj_other, updKmlObj_memk, rmKmlObj_len, updKmlObj_length, NoDupOids_updKmlObj, rmKmlObj_mem, NoDupOids_rmKmlObj, rmKmlObj_ne, NoDupOids_append, resetForScan_len_le, resetForScan_len_eq, resetForScan_key, NoDupOids_resetForScan_p, reportWhites_len_le, reportWhites_len_eq, reportWhites_key, NoDupOids_reportWhites_p, NoDupOids_cat_oid, findKmlObj_gs, findKmlObj_gn, rmKmlObj_gm, rmKmlObj_gk, rmKmlObj_findKmlObj_gl, countColor_app_add, countColor_updKmlObj, rmKmlObj_idn, rmKmlObj_findKmlObj_l, countColor_findKmlObj_ge, NoDupOids_ap_id, NoDupOids_updKmlObj_id, NoDupOids_rmKmlObj_id, NoDupOids_resetForScan_id, NoDupOids_reportWhites_id, countColor_findKmlObj_fle, countColor_rmKmlObj_frm, updKmlObj_yw, updKmlObj_findKmlObj_fs, updKmlObj_findKmlObj_fo, updKmlObj_NoDupOids_yk, findKmlObj_pk, rmKmlObj_NoDupOids_ri, NoDupOids_tail_sq, NoDupOids_dropLast_sq, NoDupOids_rmKmlObj_sq]; done)
  · (simp_all [findKmlObj, updKmlObj, rmKmlObj, countColor, resetForScan, markRefTarget, applyRefs, reportWhites, initKml, stepKml, runKml, NoDupOids, ValidKml, kmlWitnessTrace, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_uniq, updKmlObj_mem, updKmlObj_same, updKmlObj_other, updKmlObj_memk, rmKmlObj_len, updKmlObj_length, NoDupOids_updKmlObj, rmKmlObj_mem, NoDupOids_rmKmlObj, rmKmlObj_ne, NoDupOids_append, resetForScan_len_le, resetForScan_len_eq, resetForScan_key, NoDupOids_resetForScan_p, reportWhites_len_le, reportWhites_len_eq, reportWhites_key, NoDupOids_reportWhites_p, NoDupOids_cat_oid, findKmlObj_gs, findKmlObj_gn, rmKmlObj_gm, rmKmlObj_gk, rmKmlObj_findKmlObj_gl, countColor_app_add, countColor_updKmlObj, rmKmlObj_idn, rmKmlObj_findKmlObj_l, countColor_findKmlObj_ge, NoDupOids_ap_id, NoDupOids_updKmlObj_id, NoDupOids_rmKmlObj_id, NoDupOids_resetForScan_id, NoDupOids_reportWhites_id, countColor_findKmlObj_fle, countColor_rmKmlObj_frm, updKmlObj_yw, updKmlObj_findKmlObj_fs, updKmlObj_findKmlObj_fo, updKmlObj_NoDupOids_yk, findKmlObj_pk, rmKmlObj_NoDupOids_ri, NoDupOids_tail_sq, NoDupOids_dropLast_sq, NoDupOids_rmKmlObj_sq]; done)
  · (simp_all [findKmlObj, updKmlObj, rmKmlObj, countColor, resetForScan, markRefTarget, applyRefs, reportWhites, initKml, stepKml, runKml, NoDupOids, ValidKml, kmlWitnessTrace, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_uniq, updKmlObj_mem, updKmlObj_same, updKmlObj_other, updKmlObj_memk, rmKmlObj_len, updKmlObj_length, NoDupOids_updKmlObj, rmKmlObj_mem, NoDupOids_rmKmlObj, rmKmlObj_ne, NoDupOids_append, resetForScan_len_le, resetForScan_len_eq, resetForScan_key, NoDupOids_resetForScan_p, reportWhites_len_le, reportWhites_len_eq, reportWhites_key, NoDupOids_reportWhites_p, NoDupOids_cat_oid, findKmlObj_gs, findKmlObj_gn, rmKmlObj_gm, rmKmlObj_gk, rmKmlObj_findKmlObj_gl, countColor_app_add, countColor_updKmlObj, rmKmlObj_idn, rmKmlObj_findKmlObj_l, countColor_findKmlObj_ge, NoDupOids_ap_id, NoDupOids_updKmlObj_id, NoDupOids_rmKmlObj_id, NoDupOids_resetForScan_id, NoDupOids_reportWhites_id, countColor_findKmlObj_fle, countColor_rmKmlObj_frm, updKmlObj_yw, updKmlObj_findKmlObj_fs, updKmlObj_findKmlObj_fo, updKmlObj_NoDupOids_yk, findKmlObj_pk, rmKmlObj_NoDupOids_ri, NoDupOids_tail_sq, NoDupOids_dropLast_sq, NoDupOids_rmKmlObj_sq]; done)
  · grind [ValidKml, stepKml, findKmlObj, updKmlObj, rmKmlObj, countColor, resetForScan, markRefTarget, applyRefs, reportWhites, NoDupOids, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_uniq, updKmlObj_mem, updKmlObj_same, updKmlObj_other, updKmlObj_memk, rmKmlObj_len, updKmlObj_length, NoDupOids_updKmlObj, rmKmlObj_mem, NoDupOids_rmKmlObj, rmKmlObj_ne, NoDupOids_append, resetForScan_len_le, resetForScan_len_eq, resetForScan_key, NoDupOids_resetForScan_p, reportWhites_len_le, reportWhites_len_eq, reportWhites_key, NoDupOids_reportWhites_p, NoDupOids_cat_oid, findKmlObj_gs, findKmlObj_gn, rmKmlObj_gm, rmKmlObj_gk, rmKmlObj_findKmlObj_gl, countColor_app_add, countColor_updKmlObj, rmKmlObj_idn, rmKmlObj_findKmlObj_l, countColor_findKmlObj_ge, NoDupOids_ap_id, NoDupOids_updKmlObj_id, NoDupOids_rmKmlObj_id, NoDupOids_resetForScan_id, NoDupOids_reportWhites_id, countColor_findKmlObj_fle, countColor_rmKmlObj_frm, updKmlObj_yw, updKmlObj_findKmlObj_fs, updKmlObj_findKmlObj_fo, updKmlObj_NoDupOids_yk, findKmlObj_pk, rmKmlObj_NoDupOids_ri, NoDupOids_tail_sq, NoDupOids_dropLast_sq, NoDupOids_rmKmlObj_sq]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKml]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKmlObj, updKmlObj, rmKmlObj, countColor, resetForScan, markRefTarget, applyRefs, reportWhites, NoDupOids, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_uniq, updKmlObj_mem, updKmlObj_same, updKmlObj_other, updKmlObj_memk, rmKmlObj_len, updKmlObj_length, NoDupOids_updKmlObj, rmKmlObj_mem, NoDupOids_rmKmlObj, rmKmlObj_ne, NoDupOids_append, resetForScan_len_le, resetForScan_len_eq, resetForScan_key, NoDupOids_resetForScan_p, reportWhites_len_le, reportWhites_len_eq, reportWhites_key, NoDupOids_reportWhites_p, NoDupOids_cat_oid, findKmlObj_gs, findKmlObj_gn, rmKmlObj_gm, rmKmlObj_gk, rmKmlObj_findKmlObj_gl, countColor_app_add, countColor_updKmlObj, rmKmlObj_idn, rmKmlObj_findKmlObj_l, countColor_findKmlObj_ge, NoDupOids_ap_id, NoDupOids_updKmlObj_id, NoDupOids_rmKmlObj_id, NoDupOids_resetForScan_id, NoDupOids_reportWhites_id, countColor_findKmlObj_fle, countColor_rmKmlObj_frm, updKmlObj_yw, updKmlObj_findKmlObj_fs, updKmlObj_findKmlObj_fo, updKmlObj_NoDupOids_yk, findKmlObj_pk, rmKmlObj_NoDupOids_ri, NoDupOids_tail_sq, NoDupOids_dropLast_sq, NoDupOids_rmKmlObj_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKml]) <;> (repeat' split) <;> first | rfl | grind [findKmlObj, updKmlObj, rmKmlObj, countColor, resetForScan, markRefTarget, applyRefs, reportWhites, NoDupOids, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_uniq, updKmlObj_mem, updKmlObj_same, updKmlObj_other, updKmlObj_memk, rmKmlObj_len, updKmlObj_length, NoDupOids_updKmlObj, rmKmlObj_mem, NoDupOids_rmKmlObj, rmKmlObj_ne, NoDupOids_append, resetForScan_len_le, resetForScan_len_eq, resetForScan_key, NoDupOids_resetForScan_p, reportWhites_len_le, reportWhites_len_eq, reportWhites_key, NoDupOids_reportWhites_p, NoDupOids_cat_oid, findKmlObj_gs, findKmlObj_gn, rmKmlObj_gm, rmKmlObj_gk, rmKmlObj_findKmlObj_gl, countColor_app_add, countColor_updKmlObj, rmKmlObj_idn, rmKmlObj_findKmlObj_l, countColor_findKmlObj_ge, NoDupOids_ap_id, NoDupOids_updKmlObj_id, NoDupOids_rmKmlObj_id, NoDupOids_resetForScan_id, NoDupOids_reportWhites_id, countColor_findKmlObj_fle, countColor_rmKmlObj_frm, updKmlObj_yw, updKmlObj_findKmlObj_fs, updKmlObj_findKmlObj_fo, updKmlObj_NoDupOids_yk, findKmlObj_pk, rmKmlObj_NoDupOids_ri, NoDupOids_tail_sq, NoDupOids_dropLast_sq, NoDupOids_rmKmlObj_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKml]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKmlObj, updKmlObj, rmKmlObj, countColor, resetForScan, markRefTarget, applyRefs, reportWhites, NoDupOids, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_uniq, updKmlObj_mem, updKmlObj_same, updKmlObj_other, updKmlObj_memk, rmKmlObj_len, updKmlObj_length, NoDupOids_updKmlObj, rmKmlObj_mem, NoDupOids_rmKmlObj, rmKmlObj_ne, NoDupOids_append, resetForScan_len_le, resetForScan_len_eq, resetForScan_key, NoDupOids_resetForScan_p, reportWhites_len_le, reportWhites_len_eq, reportWhites_key, NoDupOids_reportWhites_p, NoDupOids_cat_oid, findKmlObj_gs, findKmlObj_gn, rmKmlObj_gm, rmKmlObj_gk, rmKmlObj_findKmlObj_gl, countColor_app_add, countColor_updKmlObj, rmKmlObj_idn, rmKmlObj_findKmlObj_l, countColor_findKmlObj_ge, NoDupOids_ap_id, NoDupOids_updKmlObj_id, NoDupOids_rmKmlObj_id, NoDupOids_resetForScan_id, NoDupOids_reportWhites_id, countColor_findKmlObj_fle, countColor_rmKmlObj_frm, updKmlObj_yw, updKmlObj_findKmlObj_fs, updKmlObj_findKmlObj_fo, updKmlObj_NoDupOids_yk, findKmlObj_pk, rmKmlObj_NoDupOids_ri, NoDupOids_tail_sq, NoDupOids_dropLast_sq, NoDupOids_rmKmlObj_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKml]) <;> (repeat' split) <;> first | rfl | grind [findKmlObj, updKmlObj, rmKmlObj, countColor, resetForScan, markRefTarget, applyRefs, reportWhites, NoDupOids, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_uniq, updKmlObj_mem, updKmlObj_same, updKmlObj_other, updKmlObj_memk, rmKmlObj_len, updKmlObj_length, NoDupOids_updKmlObj, rmKmlObj_mem, NoDupOids_rmKmlObj, rmKmlObj_ne, NoDupOids_append, resetForScan_len_le, resetForScan_len_eq, resetForScan_key, NoDupOids_resetForScan_p, reportWhites_len_le, reportWhites_len_eq, reportWhites_key, NoDupOids_reportWhites_p, NoDupOids_cat_oid, findKmlObj_gs, findKmlObj_gn, rmKmlObj_gm, rmKmlObj_gk, rmKmlObj_findKmlObj_gl, countColor_app_add, countColor_updKmlObj, rmKmlObj_idn, rmKmlObj_findKmlObj_l, countColor_findKmlObj_ge, NoDupOids_ap_id, NoDupOids_updKmlObj_id, NoDupOids_rmKmlObj_id, NoDupOids_resetForScan_id, NoDupOids_reportWhites_id, countColor_findKmlObj_fle, countColor_rmKmlObj_frm, updKmlObj_yw, updKmlObj_findKmlObj_fs, updKmlObj_findKmlObj_fo, updKmlObj_NoDupOids_yk, findKmlObj_pk, rmKmlObj_NoDupOids_ri, NoDupOids_tail_sq, NoDupOids_dropLast_sq, NoDupOids_rmKmlObj_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKml]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKmlObj, updKmlObj, rmKmlObj, countColor, resetForScan, markRefTarget, applyRefs, reportWhites, NoDupOids, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_uniq, updKmlObj_mem, updKmlObj_same, updKmlObj_other, updKmlObj_memk, rmKmlObj_len, updKmlObj_length, NoDupOids_updKmlObj, rmKmlObj_mem, NoDupOids_rmKmlObj, rmKmlObj_ne, NoDupOids_append, resetForScan_len_le, resetForScan_len_eq, resetForScan_key, NoDupOids_resetForScan_p, reportWhites_len_le, reportWhites_len_eq, reportWhites_key, NoDupOids_reportWhites_p, NoDupOids_cat_oid, findKmlObj_gs, findKmlObj_gn, rmKmlObj_gm, rmKmlObj_gk, rmKmlObj_findKmlObj_gl, countColor_app_add, countColor_updKmlObj, rmKmlObj_idn, rmKmlObj_findKmlObj_l, countColor_findKmlObj_ge, NoDupOids_ap_id, NoDupOids_updKmlObj_id, NoDupOids_rmKmlObj_id, NoDupOids_resetForScan_id, NoDupOids_reportWhites_id, countColor_findKmlObj_fle, countColor_rmKmlObj_frm, updKmlObj_yw, updKmlObj_findKmlObj_fs, updKmlObj_findKmlObj_fo, updKmlObj_NoDupOids_yk, findKmlObj_pk, rmKmlObj_NoDupOids_ri, NoDupOids_tail_sq, NoDupOids_dropLast_sq, NoDupOids_rmKmlObj_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKml]) <;> (repeat' split) <;> first | rfl | grind [findKmlObj, updKmlObj, rmKmlObj, countColor, resetForScan, markRefTarget, applyRefs, reportWhites, NoDupOids, findKmlObj_mem, findKmlObj_none, findKmlObj_isNone, findKmlObj_uniq, updKmlObj_mem, updKmlObj_same, updKmlObj_other, updKmlObj_memk, rmKmlObj_len, updKmlObj_length, NoDupOids_updKmlObj, rmKmlObj_mem, NoDupOids_rmKmlObj, rmKmlObj_ne, NoDupOids_append, resetForScan_len_le, resetForScan_len_eq, resetForScan_key, NoDupOids_resetForScan_p, reportWhites_len_le, reportWhites_len_eq, reportWhites_key, NoDupOids_reportWhites_p, NoDupOids_cat_oid, findKmlObj_gs, findKmlObj_gn, rmKmlObj_gm, rmKmlObj_gk, rmKmlObj_findKmlObj_gl, countColor_app_add, countColor_updKmlObj, rmKmlObj_idn, rmKmlObj_findKmlObj_l, countColor_findKmlObj_ge, NoDupOids_ap_id, NoDupOids_updKmlObj_id, NoDupOids_rmKmlObj_id, NoDupOids_resetForScan_id, NoDupOids_reportWhites_id, countColor_findKmlObj_fle, countColor_rmKmlObj_frm, updKmlObj_yw, updKmlObj_findKmlObj_fs, updKmlObj_findKmlObj_fo, updKmlObj_NoDupOids_yk, findKmlObj_pk, rmKmlObj_NoDupOids_ri, NoDupOids_tail_sq, NoDupOids_dropLast_sq, NoDupOids_rmKmlObj_sq]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
