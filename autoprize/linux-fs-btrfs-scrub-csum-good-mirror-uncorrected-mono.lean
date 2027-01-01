/-
  AutoPrize (autoprize.org), problem linux-fs-btrfs-scrub-csum-good-mirror-uncorrected-mono
  Accepted 2026-12-31, proof id 61181, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findExt_mem (k : Nat) (l : List BlockExtent) (e : BlockExtent) (h : findExt k l = some e) : e ∈ l ∧ e.logical = k := by
  induction l <;> first | grind [findExt] | grind (splits := 20) [findExt, Option.isSome]
theorem findExt_none (k : Nat) (l : List BlockExtent) (h : findExt k l = none) : ∀ e ∈ l, e.logical ≠ k := by
  induction l <;> first | grind [findExt] | grind (splits := 20) [findExt, Option.isSome]
theorem findExt_isNone (k : Nat) (l : List BlockExtent) (h : (findExt k l).isSome = false) : findExt k l = none := by
  induction l <;> first | grind [findExt, Option.isSome] | grind (splits := 20) [findExt, Option.isSome, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem updateExt_len_le (logical : Nat) (fn : BlockExtent → BlockExtent) (l : List BlockExtent) : (updateExt logical fn l).length ≤ l.length := by
  induction l <;> first | grind [updateExt] | grind (splits := 20) [updateExt, Option.isSome]
theorem updateExt_len_eq (logical : Nat) (fn : BlockExtent → BlockExtent) (l : List BlockExtent) : (updateExt logical fn l).length = l.length := by
  induction l <;> first | grind [updateExt] | grind (splits := 20) [updateExt, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findExt_gs (logical : Nat) (l : List BlockExtent) (x : BlockExtent) (h : findExt logical l = some x) : x ∈ l ∧ (x.logical == logical) := by
  induction l <;> first | grind [findExt] | grind (splits := 20) [findExt, Option.isSome]
theorem findExt_gn (logical : Nat) (l : List BlockExtent) (h : findExt logical l = none) : ∀ x ∈ l, ¬(x.logical == logical) := by
  induction l <;> first | grind [findExt] | grind (splits := 20) [findExt, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_logical_ap_id (a : BlockExtent) (l : List BlockExtent) (h : NoDupNat (l.map (·.logical))) (h2 : ∀ x ∈ l, x.logical ≠ a.logical) : NoDupNat ((l ++ [a]).map (·.logical)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateExt_logical_s_hh (logical : Nat) (fn : BlockExtent → BlockExtent) (l : List BlockExtent) (hf_fn : ∀ x, (fn x).logical = x.logical) : ((updateExt logical fn l).map (·.logical)).Sublist (l.map (·.logical)) := by
  induction l with
  | nil => simp [updateExt]
  | cons a0 t ih =>
    simp only [updateExt, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_logical_updateExt_id (logical : Nat) (fn : BlockExtent → BlockExtent) (l : List BlockExtent) (hf_fn : ∀ x, (fn x).logical = x.logical) (h : NoDupNat (l.map (·.logical))) : NoDupNat ((updateExt logical fn l).map (·.logical)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateExt_logical_s_hh logical fn l hf_fn)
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
theorem NoDupNat_BlockExtent_logical_uq_hh (l : List BlockExtent) (hn : NoDupNat (l.map (·.logical))) (x y : BlockExtent) (hx : x ∈ l) (hy : y ∈ l) (e : x.logical = y.logical) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_BlockExtent_logical_ax_hh (l : List BlockExtent) (a : BlockExtent) (hn : NoDupNat (l.map (·.logical))) (h : ∀ y ∈ l, y.logical ≠ a.logical) : NoDupNat ((l ++ [a]).map (·.logical)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updateExt_yw (logical0 : Nat) (fn0 : BlockExtent → BlockExtent) (l : List BlockExtent) (x : BlockExtent) (h : x ∈ updateExt logical0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.logical = logical0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateExt] at h
  | cons a0 t ih => simp only [updateExt] at h; grind
theorem updateExt_yz_hh (logical0 : Nat) (fn0 : BlockExtent → BlockExtent) (l : List BlockExtent) (h : ∀ y ∈ l, y.logical ≠ logical0) : updateExt logical0 fn0 l = l := by
  induction l with
  | nil => simp [updateExt]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateExt, *]
theorem updateExt_logical_yk_hh (logical0 : Nat) (fn0 : BlockExtent → BlockExtent) (l : List BlockExtent) (hf : ∀ y, (fn0 y).logical = y.logical) (hn : (l.map (·.logical)).Nodup) (x : BlockExtent) (h : x ∈ updateExt logical0 fn0 l) : (x ∈ l ∧ x.logical ≠ logical0) ∨ ∃ y ∈ l, y.logical = logical0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateExt] at h
  | cons a0 t ih => have hz := updateExt_yz_hh logical0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateExt] at h; grind
theorem updateExt_findExt_fs (logical0 : Nat) (fn0 : BlockExtent → BlockExtent) (l : List BlockExtent) (hf : ∀ y, (fn0 y).logical = y.logical) : findExt logical0 (updateExt logical0 fn0 l) = (findExt logical0 l).map fn0 := by
  induction l with
  | nil => simp [updateExt, findExt]
  | cons a0 t ih => by_cases c : a0.logical = logical0 <;> simp [updateExt, findExt, c, hf, ih]
theorem updateExt_findExt_fo (logical0 : Nat) (fn0 : BlockExtent → BlockExtent) (l : List BlockExtent) (j : Nat) (hf : ∀ y, (fn0 y).logical = y.logical) (hj : j ≠ logical0) : findExt j (updateExt logical0 fn0 l) = findExt j l := by
  induction l with
  | nil => simp [updateExt, findExt]
  | cons a0 t ih => by_cases c : a0.logical = logical0 <;> by_cases c2 : a0.logical = j <;> first | (simp [updateExt, findExt, c, c2, hf, ih]; done) | (simp [updateExt, findExt, c, c2, hf, ih] <;> simp_all; done) | grind [updateExt, findExt]
theorem updateExt_NoDupNat_yi_hh (logical0 : Nat) (fn0 : BlockExtent → BlockExtent) (l : List BlockExtent) (y : BlockExtent) (hn : NoDupNat (l.map (·.logical))) (h : y ∈ l) : (y ∈ updateExt logical0 fn0 l ∧ y.logical ≠ logical0) ∨ (fn0 y ∈ updateExt logical0 fn0 l ∧ y.logical = logical0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateExt_yz_hh logical0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.logical = logical0
      · exact Or.inr ⟨by simp [updateExt, c], c⟩
      · exact Or.inl ⟨by simp [updateExt, c], c⟩
    · by_cases c : a0.logical = logical0
      · have e : y.logical ≠ logical0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateExt, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateExt, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateExt, c, q.1], q.2⟩
grind_pattern updateExt_NoDupNat_yi_hh => updateExt logical0 fn0 l, y ∈ l
theorem updateExt_NoDupNat_ye_hh (logical0 : Nat) (fn0 : BlockExtent → BlockExtent) (l : List BlockExtent) (e x : BlockExtent) (hf : ∀ y, (fn0 y).logical = y.logical) (hn : NoDupNat (l.map (·.logical))) (hm : e ∈ l) (hk : e.logical = logical0) (h : x ∈ updateExt logical0 fn0 l) : (x ∈ l ∧ x.logical ≠ logical0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateExt_logical_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_BlockExtent_logical_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateExt_NoDupNat_ye_hh => x ∈ updateExt logical0 fn0 l, e ∈ l
theorem updateExt_NoDupNat_yk (logical0 : Nat) (fn0 : BlockExtent → BlockExtent) (l : List BlockExtent) (hf : ∀ y, (fn0 y).logical = y.logical) (hn : NoDupNat (l.map (·.logical))) (x : BlockExtent) (h : x ∈ updateExt logical0 fn0 l) : (x ∈ l ∧ x.logical ≠ logical0) ∨ ∃ y ∈ l, y.logical = logical0 ∧ x = fn0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateExt_logical_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findExt_pk_hh (logical0 : Nat) (l : List BlockExtent) (e : BlockExtent) (h : findExt logical0 l = some e) : e ∈ l ∧ (e.logical == logical0) := by
  induction l generalizing e with
  | nil => simp [findExt] at h
  | cons a0 t ih => first | grind [findExt] | (simp only [findExt] at h; (repeat' split at h) <;> grind)
grind_pattern findExt_pk_hh => findExt logical0 l, some e
theorem findExt_pk (logical0 : Nat) (l : List BlockExtent) (e : BlockExtent) (h : findExt logical0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findExt] at h
  | cons a0 t ih => first | grind [findExt] | (simp only [findExt] at h; (repeat' split at h) <;> grind)
theorem updateExt_mp_hh (logical0 : Nat) (fn0 : BlockExtent → BlockExtent) (l : List BlockExtent) : updateExt logical0 fn0 l = l.map (fun y => (if y.logical == logical0 then fn0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updateExt, List.map_cons, ih]
theorem updateExt_mp_e_hh (logical0 : Nat) (fn0 : BlockExtent → BlockExtent) (l : List BlockExtent) (x : BlockExtent) (h : x ∈ updateExt logical0 fn0 l) : ∃ y ∈ l, x = (if y.logical == logical0 then fn0 y else y) := by
  rw [updateExt_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern updateExt_mp_e_hh => x ∈ updateExt logical0 fn0 l
set_option maxHeartbeats 0 in
theorem step_ok (s : ScrubState) (op : ScrubOp) (h : ValidScrub s) : ValidScrub (stepScrub s op) := by
  simp only [ValidScrub] at h
  cases op <;> (try simp only [stepScrub]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidScrub]); (repeat' apply And.intro)))
  · grind [findExt, findExt_mem, findExt_none, findExt_isNone, findExt_gs, findExt_gn, findExt_pk]
  · grind [NoDupNat, findExt, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, findExt_pk]
  · omega
  · omega
  · grind [NoDupNat, findExt, updateExt, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, updateExt_len_le, updateExt_len_eq, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, NoDupNat_logical_updateExt_id, updateExt_yw, updateExt_findExt_fs, updateExt_findExt_fo, updateExt_NoDupNat_yk, findExt_pk]
  · omega
  · omega
  · grind [NoDupNat, findExt, updateExt, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, updateExt_len_le, updateExt_len_eq, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, NoDupNat_logical_updateExt_id, updateExt_yw, updateExt_findExt_fs, updateExt_findExt_fo, updateExt_NoDupNat_yk, findExt_pk]
  · omega
  · omega
  · grind [NoDupNat, findExt, updateExt, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, updateExt_len_le, updateExt_len_eq, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, NoDupNat_logical_updateExt_id, updateExt_yw, updateExt_findExt_fs, updateExt_findExt_fo, updateExt_NoDupNat_yk, findExt_pk]
  · omega
  · omega
  · grind [NoDupNat, findExt, updateExt, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, updateExt_len_le, updateExt_len_eq, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, NoDupNat_logical_updateExt_id, updateExt_yw, updateExt_findExt_fs, updateExt_findExt_fo, updateExt_NoDupNat_yk, findExt_pk]
  · omega
  · omega
  · grind [NoDupNat, findExt, updateExt, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, updateExt_len_le, updateExt_len_eq, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, NoDupNat_logical_updateExt_id, updateExt_yw, updateExt_findExt_fs, updateExt_findExt_fo, updateExt_NoDupNat_yk, findExt_pk]
  · omega
  · omega
  · grind [NoDupNat, findExt, updateExt, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, updateExt_len_le, updateExt_len_eq, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, NoDupNat_logical_updateExt_id, updateExt_yw, updateExt_findExt_fs, updateExt_findExt_fo, updateExt_NoDupNat_yk, findExt_pk]
  · omega
  · omega
theorem run_ok (ops : List ScrubOp) : ∀ s, ValidScrub s → ValidScrub (runScrub s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidScrub (initScrub ) := by
  first | (simp [ValidScrub, initScrub, NoDupNat, findExt, updateExt, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, updateExt_len_le, updateExt_len_eq, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, NoDupNat_logical_updateExt_id, updateExt_yw, updateExt_findExt_fs, updateExt_findExt_fo, updateExt_NoDupNat_yk, findExt_pk]; done) | grind [ValidScrub, initScrub, NoDupNat, findExt, updateExt, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, updateExt_len_le, updateExt_len_eq, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, NoDupNat_logical_updateExt_id, updateExt_yw, updateExt_findExt_fs, updateExt_findExt_fo, updateExt_NoDupNat_yk, findExt_pk] | (simp [ValidScrub, initScrub, NoDupNat, findExt, updateExt, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, updateExt_len_le, updateExt_len_eq, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, NoDupNat_logical_updateExt_id, updateExt_yw, updateExt_findExt_fs, updateExt_findExt_fo, updateExt_NoDupNat_yk, findExt_pk]; omega)
theorem reach_ok  (ops : List ScrubOp) : ValidScrub (runScrub (initScrub ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runScrub (initScrub ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidScrub, initScrub, NoDupNat, findExt, updateExt, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, updateExt_len_le, updateExt_len_eq, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, NoDupNat_logical_updateExt_id, updateExt_yw, updateExt_findExt_fs, updateExt_findExt_fo, updateExt_NoDupNat_yk, findExt_pk]; done) | grind [ValidScrub, initScrub, NoDupNat, findExt, updateExt, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, updateExt_len_le, updateExt_len_eq, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, NoDupNat_logical_updateExt_id, updateExt_yw, updateExt_findExt_fs, updateExt_findExt_fo, updateExt_NoDupNat_yk, findExt_pk] | (simp [ValidScrub, initScrub, NoDupNat, findExt, updateExt, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, updateExt_len_le, updateExt_len_eq, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, NoDupNat_logical_updateExt_id, updateExt_yw, updateExt_findExt_fs, updateExt_findExt_fo, updateExt_NoDupNat_yk, findExt_pk]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepScrub]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findExt, updateExt, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, updateExt_len_le, updateExt_len_eq, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, NoDupNat_logical_updateExt_id, updateExt_yw, updateExt_findExt_fs, updateExt_findExt_fo, updateExt_NoDupNat_yk, findExt_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepScrub]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findExt, updateExt, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, updateExt_len_le, updateExt_len_eq, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, NoDupNat_logical_updateExt_id, updateExt_yw, updateExt_findExt_fs, updateExt_findExt_fo, updateExt_NoDupNat_yk, findExt_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepScrub]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findExt, updateExt, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, updateExt_len_le, updateExt_len_eq, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, NoDupNat_logical_updateExt_id, updateExt_yw, updateExt_findExt_fs, updateExt_findExt_fo, updateExt_NoDupNat_yk, findExt_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepScrub]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findExt, updateExt, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, updateExt_len_le, updateExt_len_eq, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, NoDupNat_logical_updateExt_id, updateExt_yw, updateExt_findExt_fs, updateExt_findExt_fo, updateExt_NoDupNat_yk, findExt_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepScrub]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findExt, updateExt, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, updateExt_len_le, updateExt_len_eq, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, NoDupNat_logical_updateExt_id, updateExt_yw, updateExt_findExt_fs, updateExt_findExt_fo, updateExt_NoDupNat_yk, findExt_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepScrub]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findExt, updateExt, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, updateExt_len_le, updateExt_len_eq, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, NoDupNat_logical_updateExt_id, updateExt_yw, updateExt_findExt_fs, updateExt_findExt_fo, updateExt_NoDupNat_yk, findExt_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepScrub]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findExt, updateExt, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, updateExt_len_le, updateExt_len_eq, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, NoDupNat_logical_updateExt_id, updateExt_yw, updateExt_findExt_fs, updateExt_findExt_fo, updateExt_NoDupNat_yk, findExt_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepScrub]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findExt, updateExt, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, updateExt_len_le, updateExt_len_eq, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, NoDupNat_logical_updateExt_id, updateExt_yw, updateExt_findExt_fs, updateExt_findExt_fo, updateExt_NoDupNat_yk, findExt_pk]))
  · grind [ValidScrub, stepScrub, NoDupNat, findExt, updateExt, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, updateExt_len_le, updateExt_len_eq, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, NoDupNat_logical_updateExt_id, updateExt_yw, updateExt_findExt_fs, updateExt_findExt_fo, updateExt_NoDupNat_yk, findExt_pk]
  · grind [ValidScrub, stepScrub, NoDupNat, findExt, updateExt, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, updateExt_len_le, updateExt_len_eq, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, NoDupNat_logical_updateExt_id, updateExt_yw, updateExt_findExt_fs, updateExt_findExt_fo, updateExt_NoDupNat_yk, findExt_pk]
  · grind [ValidScrub, stepScrub, NoDupNat, findExt, updateExt, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, updateExt_len_le, updateExt_len_eq, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, NoDupNat_logical_updateExt_id, updateExt_yw, updateExt_findExt_fs, updateExt_findExt_fo, updateExt_NoDupNat_yk, findExt_pk]
  · grind [ValidScrub, stepScrub, NoDupNat, findExt, updateExt, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, updateExt_len_le, updateExt_len_eq, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, NoDupNat_logical_updateExt_id, updateExt_yw, updateExt_findExt_fs, updateExt_findExt_fo, updateExt_NoDupNat_yk, findExt_pk]
  · (simp_all [NoDupNat, findExt, updateExt, initScrub, stepScrub, runScrub, ValidScrub, scrubWitness, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, updateExt_len_le, updateExt_len_eq, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, NoDupNat_logical_updateExt_id, updateExt_yw, updateExt_findExt_fs, updateExt_findExt_fo, updateExt_NoDupNat_yk, findExt_pk]; done)
  · (simp_all [NoDupNat, findExt, updateExt, initScrub, stepScrub, runScrub, ValidScrub, scrubWitness, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, updateExt_len_le, updateExt_len_eq, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, NoDupNat_logical_updateExt_id, updateExt_yw, updateExt_findExt_fs, updateExt_findExt_fo, updateExt_NoDupNat_yk, findExt_pk]; done)
  · (simp_all [NoDupNat, findExt, updateExt, initScrub, stepScrub, runScrub, ValidScrub, scrubWitness, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, updateExt_len_le, updateExt_len_eq, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, NoDupNat_logical_updateExt_id, updateExt_yw, updateExt_findExt_fs, updateExt_findExt_fo, updateExt_NoDupNat_yk, findExt_pk]; done)
  · (simp_all [NoDupNat, findExt, updateExt, initScrub, stepScrub, runScrub, ValidScrub, scrubWitness, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, updateExt_len_le, updateExt_len_eq, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, NoDupNat_logical_updateExt_id, updateExt_yw, updateExt_findExt_fs, updateExt_findExt_fo, updateExt_NoDupNat_yk, findExt_pk]; done)
  · (simp_all [NoDupNat, findExt, updateExt, initScrub, stepScrub, runScrub, ValidScrub, scrubWitness, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, updateExt_len_le, updateExt_len_eq, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, NoDupNat_logical_updateExt_id, updateExt_yw, updateExt_findExt_fs, updateExt_findExt_fo, updateExt_NoDupNat_yk, findExt_pk]; done)
  · (simp_all [NoDupNat, findExt, updateExt, initScrub, stepScrub, runScrub, ValidScrub, scrubWitness, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, updateExt_len_le, updateExt_len_eq, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, NoDupNat_logical_updateExt_id, updateExt_yw, updateExt_findExt_fs, updateExt_findExt_fo, updateExt_NoDupNat_yk, findExt_pk]; done)
  · (simp_all [NoDupNat, findExt, updateExt, initScrub, stepScrub, runScrub, ValidScrub, scrubWitness, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, updateExt_len_le, updateExt_len_eq, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, NoDupNat_logical_updateExt_id, updateExt_yw, updateExt_findExt_fs, updateExt_findExt_fo, updateExt_NoDupNat_yk, findExt_pk]; done)
  · (simp_all [NoDupNat, findExt, updateExt, initScrub, stepScrub, runScrub, ValidScrub, scrubWitness, findExt_mem, findExt_none, findExt_isNone, NoDupNat_append, updateExt_len_le, updateExt_len_eq, NoDupNat_app, NoDupNat_cat, findExt_gs, findExt_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_logical_ap_id, NoDupNat_logical_updateExt_id, updateExt_yw, updateExt_findExt_fs, updateExt_findExt_fo, updateExt_NoDupNat_yk, findExt_pk]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
