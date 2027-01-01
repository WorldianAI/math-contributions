/-
  AutoPrize (autoprize.org), problem linux-mm-page-writeback-bdi-dirty-conservation-thresh-clamp
  Accepted 2026-12-31, proof id 60144, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findBdi_mem (k : Nat) (l : List BdiWb) (e : BdiWb) (h : findBdi k l = some e) : e ∈ l ∧ e.bdiId = k := by
  induction l <;> first | grind [findBdi] | grind (splits := 20) [findBdi, Option.isSome]
theorem findBdi_none (k : Nat) (l : List BdiWb) (h : findBdi k l = none) : ∀ e ∈ l, e.bdiId ≠ k := by
  induction l <;> first | grind [findBdi] | grind (splits := 20) [findBdi, Option.isSome]
theorem findBdi_isNone (k : Nat) (l : List BdiWb) (h : (findBdi k l).isSome = false) : findBdi k l = none := by
  induction l <;> first | grind [findBdi, Option.isSome] | grind (splits := 20) [findBdi, Option.isSome, Option.isSome]
theorem findBdi_uniq (l : List BdiWb) (e : BdiWb) (hn : NoDupBdis l) (h : e ∈ l) : findBdi e.bdiId l = some e := by
  induction l <;> first | grind [findBdi, NoDupBdis] | grind (splits := 20) [findBdi, NoDupBdis, Option.isSome]
theorem updBdi_mem (k : Nat) (fn : BdiWb → BdiWb) (l : List BdiWb) (x : BdiWb) (h : x ∈ updBdi k fn l) : x ∈ l ∨ ∃ e, findBdi k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findBdi, updBdi] | grind (splits := 20) [findBdi, updBdi, Option.isSome]
theorem updBdi_same (k : Nat) (fn : BdiWb → BdiWb) (l : List BdiWb) (hf : ∀ e, (fn e).bdiId = e.bdiId) : findBdi k (updBdi k fn l) = (findBdi k l).map fn := by
  induction l <;> first | grind [findBdi, updBdi] | grind (splits := 20) [findBdi, updBdi, Option.isSome]
theorem updBdi_other (k j : Nat) (fn : BdiWb → BdiWb) (l : List BdiWb) (hf : ∀ e, (fn e).bdiId = e.bdiId) (h : j ≠ k) : findBdi j (updBdi k fn l) = findBdi j l := by
  induction l <;> first | grind [findBdi, updBdi] | grind (splits := 20) [findBdi, updBdi, Option.isSome]
theorem updBdi_memk (k : Nat) (fn : BdiWb → BdiWb) (l : List BdiWb) (x : BdiWb) (hf : ∀ e, (fn e).bdiId = e.bdiId) (hn : NoDupBdis l) (h : x ∈ updBdi k fn l) : (x ∈ l ∧ x.bdiId ≠ k) ∨ ∃ e, findBdi k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findBdi, updBdi, NoDupBdis, updBdi_mem, findBdi_mem] | grind (splits := 20) [findBdi, updBdi, NoDupBdis, updBdi_mem, findBdi_mem, Option.isSome]
theorem sumDirty_updBdi (k : Nat) (fn : BdiWb → BdiWb) (l : List BdiWb) (e : BdiWb) (h : findBdi k l = some e) : sumDirty (updBdi k fn l) + (e.wbDirty) = sumDirty l + ((fn e).wbDirty) := by
  induction l <;> first | grind [findBdi, updBdi, sumDirty] | grind (splits := 20) [findBdi, updBdi, sumDirty, Option.isSome]
theorem sumWriteback_updBdi (k : Nat) (fn : BdiWb → BdiWb) (l : List BdiWb) (e : BdiWb) (h : findBdi k l = some e) : sumWriteback (updBdi k fn l) + (e.wbWriteback) = sumWriteback l + ((fn e).wbWriteback) := by
  induction l <;> first | grind [findBdi, updBdi, sumWriteback] | grind (splits := 20) [findBdi, updBdi, sumWriteback, Option.isSome]
theorem sumWritten_updBdi (k : Nat) (fn : BdiWb → BdiWb) (l : List BdiWb) (e : BdiWb) (h : findBdi k l = some e) : sumWritten (updBdi k fn l) + (e.wbWritten) = sumWritten l + ((fn e).wbWritten) := by
  induction l <;> first | grind [findBdi, updBdi, sumWritten] | grind (splits := 20) [findBdi, updBdi, sumWritten, Option.isSome]
theorem sumMarked_updBdi (k : Nat) (fn : BdiWb → BdiWb) (l : List BdiWb) (e : BdiWb) (h : findBdi k l = some e) : sumMarked (updBdi k fn l) + (e.wbMarked) = sumMarked l + ((fn e).wbMarked) := by
  induction l <;> first | grind [findBdi, updBdi, sumMarked] | grind (splits := 20) [findBdi, updBdi, sumMarked, Option.isSome]
theorem sumDirty_findBdi_le (k : Nat) (l : List BdiWb) (e : BdiWb) (h : findBdi k l = some e) : (e.wbDirty) ≤ sumDirty l := by
  induction l <;> first | grind [findBdi, sumDirty] | grind (splits := 20) [findBdi, sumDirty, Option.isSome]
theorem sumWriteback_findBdi_le (k : Nat) (l : List BdiWb) (e : BdiWb) (h : findBdi k l = some e) : (e.wbWriteback) ≤ sumWriteback l := by
  induction l <;> first | grind [findBdi, sumWriteback] | grind (splits := 20) [findBdi, sumWriteback, Option.isSome]
theorem sumWritten_findBdi_le (k : Nat) (l : List BdiWb) (e : BdiWb) (h : findBdi k l = some e) : (e.wbWritten) ≤ sumWritten l := by
  induction l <;> first | grind [findBdi, sumWritten] | grind (splits := 20) [findBdi, sumWritten, Option.isSome]
theorem sumMarked_findBdi_le (k : Nat) (l : List BdiWb) (e : BdiWb) (h : findBdi k l = some e) : (e.wbMarked) ≤ sumMarked l := by
  induction l <;> first | grind [findBdi, sumMarked] | grind (splits := 20) [findBdi, sumMarked, Option.isSome]
theorem updBdi_length (k : Nat) (fn : BdiWb → BdiWb) (l : List BdiWb) : (updBdi k fn l).length = l.length := by
  induction l <;> first | grind [updBdi] | grind (splits := 20) [updBdi, Option.isSome]
theorem NoDupBdis_updBdi (k : Nat) (fn : BdiWb → BdiWb) (l : List BdiWb) (hf : ∀ e, (fn e).bdiId = e.bdiId) (h : NoDupBdis l) : NoDupBdis (updBdi k fn l) := by
  induction l <;> first | grind [updBdi, NoDupBdis, findBdi_mem, updBdi_mem] | grind (splits := 20) [updBdi, NoDupBdis, findBdi_mem, updBdi_mem, Option.isSome]
theorem sumDirty_append (l m : List BdiWb) : sumDirty (l ++ m) = sumDirty l + sumDirty m := by
  induction l <;> first | grind [sumDirty] | grind (splits := 20) [sumDirty, Option.isSome]
theorem sumWriteback_append (l m : List BdiWb) : sumWriteback (l ++ m) = sumWriteback l + sumWriteback m := by
  induction l <;> first | grind [sumWriteback] | grind (splits := 20) [sumWriteback, Option.isSome]
theorem sumWritten_append (l m : List BdiWb) : sumWritten (l ++ m) = sumWritten l + sumWritten m := by
  induction l <;> first | grind [sumWritten] | grind (splits := 20) [sumWritten, Option.isSome]
theorem sumMarked_append (l m : List BdiWb) : sumMarked (l ++ m) = sumMarked l + sumMarked m := by
  induction l <;> first | grind [sumMarked] | grind (splits := 20) [sumMarked, Option.isSome]
theorem NoDupBdis_append (l : List BdiWb) (a : BdiWb) (h : NoDupBdis l) (h2 : ∀ x ∈ l, x.bdiId ≠ a.bdiId) : NoDupBdis (l ++ [a]) := by
  induction l <;> first | grind [NoDupBdis] | grind (splits := 20) [NoDupBdis, Option.isSome]
theorem NoDupBdis_cat_bdiId (l m : List BdiWb) : NoDupBdis (l ++ m) ↔ NoDupBdis l ∧ NoDupBdis m ∧ ∀ x ∈ l, ∀ y ∈ m, x.bdiId ≠ y.bdiId := by
  induction l <;> first | grind [NoDupBdis] | grind (splits := 20) [NoDupBdis, Option.isSome]
theorem findBdi_gs (bid : Nat) (l : List BdiWb) (x : BdiWb) (h : findBdi bid l = some x) : x ∈ l ∧ (x.bdiId == bid) := by
  induction l <;> first | grind [findBdi] | grind (splits := 20) [findBdi, Option.isSome]
theorem findBdi_gn (bid : Nat) (l : List BdiWb) (h : findBdi bid l = none) : ∀ x ∈ l, ¬(x.bdiId == bid) := by
  induction l <;> first | grind [findBdi] | grind (splits := 20) [findBdi, Option.isSome]
theorem sumDirty_app_add  (l m : List BdiWb) : sumDirty  (l ++ m) = sumDirty  l + sumDirty  m := by
  induction l <;> first | grind [sumDirty] | grind (splits := 20) [sumDirty, Option.isSome]
theorem sumWriteback_app_add  (l m : List BdiWb) : sumWriteback  (l ++ m) = sumWriteback  l + sumWriteback  m := by
  induction l <;> first | grind [sumWriteback] | grind (splits := 20) [sumWriteback, Option.isSome]
theorem sumWritten_app_add  (l m : List BdiWb) : sumWritten  (l ++ m) = sumWritten  l + sumWritten  m := by
  induction l <;> first | grind [sumWritten] | grind (splits := 20) [sumWritten, Option.isSome]
theorem sumMarked_app_add  (l m : List BdiWb) : sumMarked  (l ++ m) = sumMarked  l + sumMarked  m := by
  induction l <;> first | grind [sumMarked] | grind (splits := 20) [sumMarked, Option.isSome]
theorem NoDupBdis_n_hh (l : List BdiWb) : (NoDupBdis l) ↔ (l.map (·.bdiId)).Nodup := by
  induction l with
  | nil => simp [NoDupBdis]
  | cons a0 t ih => simp only [NoDupBdis, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupBdis_ap_id (a : BdiWb) (l : List BdiWb) (h : NoDupBdis l) (h2 : ∀ x ∈ l, x.bdiId ≠ a.bdiId) : NoDupBdis (l ++ [a]) := by
  rw [NoDupBdis_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updBdi_bdiId_s_hh (bid : Nat) (fn : BdiWb → BdiWb) (l : List BdiWb) (hf_fn : ∀ x, (fn x).bdiId = x.bdiId) : ((updBdi bid fn l).map (·.bdiId)).Sublist (l.map (·.bdiId)) := by
  induction l with
  | nil => simp [updBdi]
  | cons a0 t ih =>
    simp only [updBdi, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupBdis_updBdi_id (bid : Nat) (fn : BdiWb → BdiWb) (l : List BdiWb) (hf_fn : ∀ x, (fn x).bdiId = x.bdiId) (h : NoDupBdis l) : NoDupBdis (updBdi bid fn l) := by
  rw [NoDupBdis_n_hh] at h ⊢; exact h.sublist (updBdi_bdiId_s_hh bid fn l hf_fn)
theorem sumDirty_findBdi_fle  (k0 : Nat) (l0 : List BdiWb) (e0 : BdiWb) (h : findBdi k0 l0 = some e0) : e0.wbDirty ≤ sumDirty l0 := by
  induction l0 with
  | nil => simp [findBdi] at h
  | cons a0 t0 ih =>
    simp only [findBdi] at h; split at h
    · cases h; simp only [sumDirty]; omega
    · have := ih h; simp only [sumDirty]; omega
theorem sumWriteback_findBdi_fle  (k0 : Nat) (l0 : List BdiWb) (e0 : BdiWb) (h : findBdi k0 l0 = some e0) : e0.wbWriteback ≤ sumWriteback l0 := by
  induction l0 with
  | nil => simp [findBdi] at h
  | cons a0 t0 ih =>
    simp only [findBdi] at h; split at h
    · cases h; simp only [sumWriteback]; omega
    · have := ih h; simp only [sumWriteback]; omega
theorem sumWritten_findBdi_fle  (k0 : Nat) (l0 : List BdiWb) (e0 : BdiWb) (h : findBdi k0 l0 = some e0) : e0.wbWritten ≤ sumWritten l0 := by
  induction l0 with
  | nil => simp [findBdi] at h
  | cons a0 t0 ih =>
    simp only [findBdi] at h; split at h
    · cases h; simp only [sumWritten]; omega
    · have := ih h; simp only [sumWritten]; omega
theorem sumMarked_findBdi_fle  (k0 : Nat) (l0 : List BdiWb) (e0 : BdiWb) (h : findBdi k0 l0 = some e0) : e0.wbMarked ≤ sumMarked l0 := by
  induction l0 with
  | nil => simp [findBdi] at h
  | cons a0 t0 ih =>
    simp only [findBdi] at h; split at h
    · cases h; simp only [sumMarked]; omega
    · have := ih h; simp only [sumMarked]; omega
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
theorem NoDupBdis_BdiWb_bdiId_uq_hh (l : List BdiWb) (hn : NoDupBdis l) (x y : BdiWb) (hx : x ∈ l) (hy : y ∈ l) (e : x.bdiId = y.bdiId) : x = y := by
  rw [NoDupBdis_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updBdi_yw (bid0 : Nat) (fn0 : BdiWb → BdiWb) (l : List BdiWb) (x : BdiWb) (h : x ∈ updBdi bid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.bdiId = bid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updBdi] at h
  | cons a0 t ih => simp only [updBdi] at h; grind
theorem updBdi_yz_hh (bid0 : Nat) (fn0 : BdiWb → BdiWb) (l : List BdiWb) (h : ∀ y ∈ l, y.bdiId ≠ bid0) : updBdi bid0 fn0 l = l := by
  induction l with
  | nil => simp [updBdi]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updBdi, *]
theorem updBdi_bdiId_yk_hh (bid0 : Nat) (fn0 : BdiWb → BdiWb) (l : List BdiWb) (hf : ∀ y, (fn0 y).bdiId = y.bdiId) (hn : (l.map (·.bdiId)).Nodup) (x : BdiWb) (h : x ∈ updBdi bid0 fn0 l) : (x ∈ l ∧ x.bdiId ≠ bid0) ∨ ∃ y ∈ l, y.bdiId = bid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updBdi] at h
  | cons a0 t ih => have hz := updBdi_yz_hh bid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updBdi] at h; grind
theorem sumDirty_updBdi_ym_hh  (bid0 : Nat) (fn0 : BdiWb → BdiWb) (l : List BdiWb) (e : BdiWb) (hn : (l.map (·.bdiId)).Nodup) (hm : e ∈ l) (hk : e.bdiId = bid0) : sumDirty  (updBdi bid0 fn0 l) + sumDirty  [e] = sumDirty  l + sumDirty  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updBdi_yz_hh bid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updBdi, sumDirty, w, hk]; try omega
    · have := i g; have c : ¬ (a0.bdiId = bid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updBdi, sumDirty, c] at *; omega
theorem sumDirty_updBdi_NoDupBdis_yp_hh  (bid0 : Nat) (fn0 : BdiWb → BdiWb) (l : List BdiWb) (e : BdiWb) (hn : NoDupBdis l) (hm : e ∈ l) (hk : e.bdiId = bid0) : sumDirty  (updBdi bid0 fn0 l) + sumDirty  [e] = sumDirty  l + sumDirty  [fn0 e] := by
  rw [NoDupBdis_n_hh] at hn; exact sumDirty_updBdi_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumDirty_updBdi_NoDupBdis_yp_hh => sumDirty  (updBdi bid0 fn0 l), e ∈ l
theorem sumWriteback_updBdi_ym_hh  (bid0 : Nat) (fn0 : BdiWb → BdiWb) (l : List BdiWb) (e : BdiWb) (hn : (l.map (·.bdiId)).Nodup) (hm : e ∈ l) (hk : e.bdiId = bid0) : sumWriteback  (updBdi bid0 fn0 l) + sumWriteback  [e] = sumWriteback  l + sumWriteback  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updBdi_yz_hh bid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updBdi, sumWriteback, w, hk]; try omega
    · have := i g; have c : ¬ (a0.bdiId = bid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updBdi, sumWriteback, c] at *; omega
theorem sumWriteback_updBdi_NoDupBdis_yp_hh  (bid0 : Nat) (fn0 : BdiWb → BdiWb) (l : List BdiWb) (e : BdiWb) (hn : NoDupBdis l) (hm : e ∈ l) (hk : e.bdiId = bid0) : sumWriteback  (updBdi bid0 fn0 l) + sumWriteback  [e] = sumWriteback  l + sumWriteback  [fn0 e] := by
  rw [NoDupBdis_n_hh] at hn; exact sumWriteback_updBdi_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumWriteback_updBdi_NoDupBdis_yp_hh => sumWriteback  (updBdi bid0 fn0 l), e ∈ l
theorem sumWritten_updBdi_ym_hh  (bid0 : Nat) (fn0 : BdiWb → BdiWb) (l : List BdiWb) (e : BdiWb) (hn : (l.map (·.bdiId)).Nodup) (hm : e ∈ l) (hk : e.bdiId = bid0) : sumWritten  (updBdi bid0 fn0 l) + sumWritten  [e] = sumWritten  l + sumWritten  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updBdi_yz_hh bid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updBdi, sumWritten, w, hk]; try omega
    · have := i g; have c : ¬ (a0.bdiId = bid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updBdi, sumWritten, c] at *; omega
theorem sumWritten_updBdi_NoDupBdis_yp_hh  (bid0 : Nat) (fn0 : BdiWb → BdiWb) (l : List BdiWb) (e : BdiWb) (hn : NoDupBdis l) (hm : e ∈ l) (hk : e.bdiId = bid0) : sumWritten  (updBdi bid0 fn0 l) + sumWritten  [e] = sumWritten  l + sumWritten  [fn0 e] := by
  rw [NoDupBdis_n_hh] at hn; exact sumWritten_updBdi_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumWritten_updBdi_NoDupBdis_yp_hh => sumWritten  (updBdi bid0 fn0 l), e ∈ l
theorem sumMarked_updBdi_ym_hh  (bid0 : Nat) (fn0 : BdiWb → BdiWb) (l : List BdiWb) (e : BdiWb) (hn : (l.map (·.bdiId)).Nodup) (hm : e ∈ l) (hk : e.bdiId = bid0) : sumMarked  (updBdi bid0 fn0 l) + sumMarked  [e] = sumMarked  l + sumMarked  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updBdi_yz_hh bid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updBdi, sumMarked, w, hk]; try omega
    · have := i g; have c : ¬ (a0.bdiId = bid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updBdi, sumMarked, c] at *; omega
theorem sumMarked_updBdi_NoDupBdis_yp_hh  (bid0 : Nat) (fn0 : BdiWb → BdiWb) (l : List BdiWb) (e : BdiWb) (hn : NoDupBdis l) (hm : e ∈ l) (hk : e.bdiId = bid0) : sumMarked  (updBdi bid0 fn0 l) + sumMarked  [e] = sumMarked  l + sumMarked  [fn0 e] := by
  rw [NoDupBdis_n_hh] at hn; exact sumMarked_updBdi_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumMarked_updBdi_NoDupBdis_yp_hh => sumMarked  (updBdi bid0 fn0 l), e ∈ l
theorem updBdi_findBdi_fs (bid0 : Nat) (fn0 : BdiWb → BdiWb) (l : List BdiWb) (hf : ∀ y, (fn0 y).bdiId = y.bdiId) : findBdi bid0 (updBdi bid0 fn0 l) = (findBdi bid0 l).map fn0 := by
  induction l with
  | nil => simp [updBdi, findBdi]
  | cons a0 t ih => by_cases c : a0.bdiId = bid0 <;> simp [updBdi, findBdi, c, hf, ih]
theorem updBdi_findBdi_fo (bid0 : Nat) (fn0 : BdiWb → BdiWb) (l : List BdiWb) (j : Nat) (hf : ∀ y, (fn0 y).bdiId = y.bdiId) (hj : j ≠ bid0) : findBdi j (updBdi bid0 fn0 l) = findBdi j l := by
  induction l with
  | nil => simp [updBdi, findBdi]
  | cons a0 t ih => by_cases c : a0.bdiId = bid0 <;> by_cases c2 : a0.bdiId = j <;> first | (simp [updBdi, findBdi, c, c2, hf, ih]; done) | (simp [updBdi, findBdi, c, c2, hf, ih] <;> simp_all; done) | grind [updBdi, findBdi]
theorem updBdi_NoDupBdis_yi_hh (bid0 : Nat) (fn0 : BdiWb → BdiWb) (l : List BdiWb) (y : BdiWb) (hn : NoDupBdis l) (h : y ∈ l) : (y ∈ updBdi bid0 fn0 l ∧ y.bdiId ≠ bid0) ∨ (fn0 y ∈ updBdi bid0 fn0 l ∧ y.bdiId = bid0) := by
  rw [NoDupBdis_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updBdi_yz_hh bid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.bdiId = bid0
      · exact Or.inr ⟨by simp [updBdi, c], c⟩
      · exact Or.inl ⟨by simp [updBdi, c], c⟩
    · by_cases c : a0.bdiId = bid0
      · have e : y.bdiId ≠ bid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updBdi, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updBdi, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updBdi, c, q.1], q.2⟩
grind_pattern updBdi_NoDupBdis_yi_hh => updBdi bid0 fn0 l, y ∈ l
theorem updBdi_NoDupBdis_ye_hh (bid0 : Nat) (fn0 : BdiWb → BdiWb) (l : List BdiWb) (e x : BdiWb) (hf : ∀ y, (fn0 y).bdiId = y.bdiId) (hn : NoDupBdis l) (hm : e ∈ l) (hk : e.bdiId = bid0) (h : x ∈ updBdi bid0 fn0 l) : (x ∈ l ∧ x.bdiId ≠ bid0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupBdis_n_hh] at q
  rcases updBdi_bdiId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupBdis_BdiWb_bdiId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updBdi_NoDupBdis_ye_hh => x ∈ updBdi bid0 fn0 l, e ∈ l
theorem updBdi_NoDupBdis_yk (bid0 : Nat) (fn0 : BdiWb → BdiWb) (l : List BdiWb) (hf : ∀ y, (fn0 y).bdiId = y.bdiId) (hn : NoDupBdis l) (x : BdiWb) (h : x ∈ updBdi bid0 fn0 l) : (x ∈ l ∧ x.bdiId ≠ bid0) ∨ ∃ y ∈ l, y.bdiId = bid0 ∧ x = fn0 y := by
  rw [NoDupBdis_n_hh] at hn; exact updBdi_bdiId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findBdi_pk_hh (bid0 : Nat) (l : List BdiWb) (e : BdiWb) (h : findBdi bid0 l = some e) : e ∈ l ∧ (e.bdiId == bid0) := by
  induction l generalizing e with
  | nil => simp [findBdi] at h
  | cons a0 t ih => first | grind [findBdi] | (simp only [findBdi] at h; (repeat' split at h) <;> grind)
grind_pattern findBdi_pk_hh => findBdi bid0 l, some e
theorem findBdi_pk (bid0 : Nat) (l : List BdiWb) (e : BdiWb) (h : findBdi bid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findBdi] at h
  | cons a0 t ih => first | grind [findBdi] | (simp only [findBdi] at h; (repeat' split at h) <;> grind)
theorem sumDirty_ml_hh  (l : List BdiWb) (e : BdiWb) (h : e ∈ l) : sumDirty  [e] ≤ sumDirty  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumDirty]; omega
                    · have := ih g; simp only [sumDirty] at *; omega
grind_pattern sumDirty_ml_hh => sumDirty  l, e ∈ l
theorem sumWriteback_ml_hh  (l : List BdiWb) (e : BdiWb) (h : e ∈ l) : sumWriteback  [e] ≤ sumWriteback  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumWriteback]; omega
                    · have := ih g; simp only [sumWriteback] at *; omega
grind_pattern sumWriteback_ml_hh => sumWriteback  l, e ∈ l
theorem sumWritten_ml_hh  (l : List BdiWb) (e : BdiWb) (h : e ∈ l) : sumWritten  [e] ≤ sumWritten  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumWritten]; omega
                    · have := ih g; simp only [sumWritten] at *; omega
grind_pattern sumWritten_ml_hh => sumWritten  l, e ∈ l
theorem sumMarked_ml_hh  (l : List BdiWb) (e : BdiWb) (h : e ∈ l) : sumMarked  [e] ≤ sumMarked  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumMarked]; omega
                    · have := ih g; simp only [sumMarked] at *; omega
grind_pattern sumMarked_ml_hh => sumMarked  l, e ∈ l
theorem NoDupBdis_pw_hh (l : List BdiWb) : NoDupBdis l ↔ l.Pairwise (fun uu vv => uu.bdiId ≠ vv.bdiId) := by
  induction l with
  | nil => simp [NoDupBdis]
  | cons a t ih => first | (simp only [NoDupBdis, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupBdis]
    | cons c u =>
      simp only [NoDupBdis] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupBdis_sl_hh (l m : List BdiWb) (h : m.Sublist l) (h2 : NoDupBdis l) : NoDupBdis m := by
  rw [NoDupBdis_pw_hh] at *; exact h2.sublist h
theorem NoDupBdis_tail_sq (l : List BdiWb) (h : NoDupBdis l) : NoDupBdis l.tail := NoDupBdis_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupBdis_dropLast_sq (l : List BdiWb) (h : NoDupBdis l) : NoDupBdis l.dropLast := NoDupBdis_sl_hh _ _ (List.dropLast_sublist _) h
--auto
theorem m_wbDirty (f : BdiWb → BdiWb) (hf : ∀ x, (f x).wbDirty = x.wbDirty) (l : List BdiWb) : sumDirty (l.map f) = sumDirty l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, sumDirty, hf, ih]
theorem m_wbWriteback (f : BdiWb → BdiWb) (hf : ∀ x, (f x).wbWriteback = x.wbWriteback) (l : List BdiWb) : sumWriteback (l.map f) = sumWriteback l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, sumWriteback, hf, ih]
theorem m_wbWritten (f : BdiWb → BdiWb) (hf : ∀ x, (f x).wbWritten = x.wbWritten) (l : List BdiWb) : sumWritten (l.map f) = sumWritten l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, sumWritten, hf, ih]
theorem m_wbMarked (f : BdiWb → BdiWb) (hf : ∀ x, (f x).wbMarked = x.wbMarked) (l : List BdiWb) : sumMarked (l.map f) = sumMarked l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, sumMarked, hf, ih]
theorem nm (f : BdiWb → BdiWb) (hf : ∀ x, (f x).bdiId = x.bdiId) (l : List BdiWb) (n : NoDupBdis l) : NoDupBdis (l.map f) := by
  induction l with
  | nil => exact n
  | cons a t ih => refine ⟨fun x hx => ?_, ih n.2⟩; obtain ⟨y, y1, y2⟩ := List.mem_map.1 hx; rw [← y2, hf, hf]; exact n.1 y y1
--nohint m_wbDirty
--nohint m_wbWriteback
--nohint m_wbWritten
--nohint m_wbMarked
--nohint nm

set_option maxHeartbeats 0 in
theorem step_ok (s : WbState) (op : WbOp) (h : ValidWb s) : ValidWb (stepWb s op) := by
  simp only [ValidWb] at h
  cases op <;> (try simp only [stepWb]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidWb]); (repeat' apply And.intro)))
  · omega
  · omega
  · grind [findBdi, findBdi_mem, findBdi_none, findBdi_isNone, findBdi_gs, findBdi_gn, findBdi_pk]
  · grind [findBdi, NoDupBdis, findBdi_mem, findBdi_none, findBdi_isNone, findBdi_uniq, NoDupBdis_append, NoDupBdis_cat_bdiId, findBdi_gs, findBdi_gn, NoDupBdis_ap_id, findBdi_pk, NoDupBdis_tail_sq, NoDupBdis_dropLast_sq]
  · grind [findBdi, findBdi_mem, findBdi_none, findBdi_isNone, findBdi_gs, findBdi_gn, findBdi_pk]
  · grind [findBdi, sumDirty, findBdi_mem, findBdi_none, findBdi_isNone, sumDirty_findBdi_le, sumDirty_append, findBdi_gs, findBdi_gn, sumDirty_app_add, sumDirty_findBdi_fle, findBdi_pk]
  · grind [findBdi, sumWriteback, findBdi_mem, findBdi_none, findBdi_isNone, sumWriteback_findBdi_le, sumWriteback_append, findBdi_gs, findBdi_gn, sumWriteback_app_add, sumWriteback_findBdi_fle, findBdi_pk]
  · grind [findBdi, sumWritten, findBdi_mem, findBdi_none, findBdi_isNone, sumWritten_findBdi_le, sumWritten_append, findBdi_gs, findBdi_gn, sumWritten_app_add, sumWritten_findBdi_fle, findBdi_pk]
  · grind [findBdi, sumMarked, findBdi_mem, findBdi_none, findBdi_isNone, sumMarked_findBdi_le, sumMarked_append, findBdi_gs, findBdi_gn, sumMarked_app_add, sumMarked_findBdi_fle, findBdi_pk]
  · omega
  · omega
  · grind [clampBgThresh]
  · exact nm _ (by intro x; rfl) _ h.2.2.1
  · grind [clampBgThresh]
  · rw [m_wbDirty _ (by intro x; rfl)]; exact h.2.2.2.2.1
  · rw [m_wbWriteback _ (by intro x; rfl)]; exact h.2.2.2.2.2.1
  · rw [m_wbWritten _ (by intro x; rfl)]; exact h.2.2.2.2.2.2.1
  · rw [m_wbMarked _ (by intro x; rfl)]; exact h.2.2.2.2.2.2.2.1
  · omega
  · omega
  · omega
  · grind [findBdi, updBdi, NoDupBdis, findBdi_mem, findBdi_none, findBdi_isNone, findBdi_uniq, updBdi_mem, updBdi_same, updBdi_other, updBdi_memk, updBdi_length, NoDupBdis_updBdi, NoDupBdis_append, NoDupBdis_cat_bdiId, findBdi_gs, findBdi_gn, NoDupBdis_ap_id, NoDupBdis_updBdi_id, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, updBdi_NoDupBdis_yk, findBdi_pk, NoDupBdis_tail_sq, NoDupBdis_dropLast_sq]
  · grind [findBdi, updBdi, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, updBdi_length, findBdi_gs, findBdi_gn, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updBdi, sumDirty, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, sumDirty_updBdi, sumDirty_findBdi_le, updBdi_length, sumDirty_append, findBdi_gs, findBdi_gn, sumDirty_app_add, sumDirty_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updBdi, sumWriteback, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, sumWriteback_updBdi, sumWriteback_findBdi_le, updBdi_length, sumWriteback_append, findBdi_gs, findBdi_gn, sumWriteback_app_add, sumWriteback_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updBdi, sumWritten, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, sumWritten_updBdi, sumWritten_findBdi_le, updBdi_length, sumWritten_append, findBdi_gs, findBdi_gn, sumWritten_app_add, sumWritten_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updBdi, sumMarked, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, sumMarked_updBdi, sumMarked_findBdi_le, updBdi_length, sumMarked_append, findBdi_gs, findBdi_gn, sumMarked_app_add, sumMarked_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · omega
  · omega
  · omega
  · grind [findBdi, updBdi, NoDupBdis, findBdi_mem, findBdi_none, findBdi_isNone, findBdi_uniq, updBdi_mem, updBdi_same, updBdi_other, updBdi_memk, updBdi_length, NoDupBdis_updBdi, NoDupBdis_append, NoDupBdis_cat_bdiId, findBdi_gs, findBdi_gn, NoDupBdis_ap_id, NoDupBdis_updBdi_id, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, updBdi_NoDupBdis_yk, findBdi_pk, NoDupBdis_tail_sq, NoDupBdis_dropLast_sq]
  · grind [findBdi, updBdi, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, updBdi_length, findBdi_gs, findBdi_gn, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updBdi, sumDirty, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, sumDirty_updBdi, sumDirty_findBdi_le, updBdi_length, sumDirty_append, findBdi_gs, findBdi_gn, sumDirty_app_add, sumDirty_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updBdi, sumWriteback, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, sumWriteback_updBdi, sumWriteback_findBdi_le, updBdi_length, sumWriteback_append, findBdi_gs, findBdi_gn, sumWriteback_app_add, sumWriteback_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updBdi, sumWritten, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, sumWritten_updBdi, sumWritten_findBdi_le, updBdi_length, sumWritten_append, findBdi_gs, findBdi_gn, sumWritten_app_add, sumWritten_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updBdi, sumMarked, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, sumMarked_updBdi, sumMarked_findBdi_le, updBdi_length, sumMarked_append, findBdi_gs, findBdi_gn, sumMarked_app_add, sumMarked_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · omega
  · omega
  · omega
  · grind [findBdi, updBdi, NoDupBdis, findBdi_mem, findBdi_none, findBdi_isNone, findBdi_uniq, updBdi_mem, updBdi_same, updBdi_other, updBdi_memk, updBdi_length, NoDupBdis_updBdi, NoDupBdis_append, NoDupBdis_cat_bdiId, findBdi_gs, findBdi_gn, NoDupBdis_ap_id, NoDupBdis_updBdi_id, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, updBdi_NoDupBdis_yk, findBdi_pk, NoDupBdis_tail_sq, NoDupBdis_dropLast_sq]
  · grind [findBdi, updBdi, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, updBdi_length, findBdi_gs, findBdi_gn, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updBdi, sumDirty, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, sumDirty_updBdi, sumDirty_findBdi_le, updBdi_length, sumDirty_append, findBdi_gs, findBdi_gn, sumDirty_app_add, sumDirty_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updBdi, sumWriteback, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, sumWriteback_updBdi, sumWriteback_findBdi_le, updBdi_length, sumWriteback_append, findBdi_gs, findBdi_gn, sumWriteback_app_add, sumWriteback_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updBdi, sumWritten, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, sumWritten_updBdi, sumWritten_findBdi_le, updBdi_length, sumWritten_append, findBdi_gs, findBdi_gn, sumWritten_app_add, sumWritten_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updBdi, sumMarked, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, sumMarked_updBdi, sumMarked_findBdi_le, updBdi_length, sumMarked_append, findBdi_gs, findBdi_gn, sumMarked_app_add, sumMarked_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · omega
  · omega
  · omega
  · grind [findBdi, updBdi, NoDupBdis, findBdi_mem, findBdi_none, findBdi_isNone, findBdi_uniq, updBdi_mem, updBdi_same, updBdi_other, updBdi_memk, updBdi_length, NoDupBdis_updBdi, NoDupBdis_append, NoDupBdis_cat_bdiId, findBdi_gs, findBdi_gn, NoDupBdis_ap_id, NoDupBdis_updBdi_id, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, updBdi_NoDupBdis_yk, findBdi_pk, NoDupBdis_tail_sq, NoDupBdis_dropLast_sq]
  · grind [findBdi, updBdi, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, updBdi_length, findBdi_gs, findBdi_gn, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updBdi, sumDirty, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, sumDirty_updBdi, sumDirty_findBdi_le, updBdi_length, sumDirty_append, findBdi_gs, findBdi_gn, sumDirty_app_add, sumDirty_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updBdi, sumWriteback, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, sumWriteback_updBdi, sumWriteback_findBdi_le, updBdi_length, sumWriteback_append, findBdi_gs, findBdi_gn, sumWriteback_app_add, sumWriteback_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updBdi, sumWritten, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, sumWritten_updBdi, sumWritten_findBdi_le, updBdi_length, sumWritten_append, findBdi_gs, findBdi_gn, sumWritten_app_add, sumWritten_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updBdi, sumMarked, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, sumMarked_updBdi, sumMarked_findBdi_le, updBdi_length, sumMarked_append, findBdi_gs, findBdi_gn, sumMarked_app_add, sumMarked_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · omega
  · omega
  · omega
  · grind [findBdi, updBdi, NoDupBdis, findBdi_mem, findBdi_none, findBdi_isNone, findBdi_uniq, updBdi_mem, updBdi_same, updBdi_other, updBdi_memk, updBdi_length, NoDupBdis_updBdi, NoDupBdis_append, NoDupBdis_cat_bdiId, findBdi_gs, findBdi_gn, NoDupBdis_ap_id, NoDupBdis_updBdi_id, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, updBdi_NoDupBdis_yk, findBdi_pk, NoDupBdis_tail_sq, NoDupBdis_dropLast_sq]
  · grind [findBdi, updBdi, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, updBdi_length, findBdi_gs, findBdi_gn, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updBdi, sumDirty, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, sumDirty_updBdi, sumDirty_findBdi_le, updBdi_length, sumDirty_append, findBdi_gs, findBdi_gn, sumDirty_app_add, sumDirty_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updBdi, sumWriteback, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, sumWriteback_updBdi, sumWriteback_findBdi_le, updBdi_length, sumWriteback_append, findBdi_gs, findBdi_gn, sumWriteback_app_add, sumWriteback_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updBdi, sumWritten, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, sumWritten_updBdi, sumWritten_findBdi_le, updBdi_length, sumWritten_append, findBdi_gs, findBdi_gn, sumWritten_app_add, sumWritten_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updBdi, sumMarked, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, sumMarked_updBdi, sumMarked_findBdi_le, updBdi_length, sumMarked_append, findBdi_gs, findBdi_gn, sumMarked_app_add, sumMarked_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, sumDirty, sumWriteback, sumWritten, sumMarked, findBdi_mem, findBdi_none, findBdi_isNone, findBdi_gs, findBdi_gn, findBdi_pk]
  · omega
  · omega
  · grind [findBdi, updBdi, NoDupBdis, findBdi_mem, findBdi_none, findBdi_isNone, findBdi_uniq, updBdi_mem, updBdi_same, updBdi_other, updBdi_memk, updBdi_length, NoDupBdis_updBdi, NoDupBdis_append, NoDupBdis_cat_bdiId, findBdi_gs, findBdi_gn, NoDupBdis_ap_id, NoDupBdis_updBdi_id, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, updBdi_NoDupBdis_yk, findBdi_pk, NoDupBdis_tail_sq, NoDupBdis_dropLast_sq]
  · grind [findBdi, updBdi, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, updBdi_length, findBdi_gs, findBdi_gn, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updBdi, sumDirty, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, sumDirty_updBdi, sumDirty_findBdi_le, updBdi_length, sumDirty_append, findBdi_gs, findBdi_gn, sumDirty_app_add, sumDirty_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updBdi, sumWriteback, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, sumWriteback_updBdi, sumWriteback_findBdi_le, updBdi_length, sumWriteback_append, findBdi_gs, findBdi_gn, sumWriteback_app_add, sumWriteback_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updBdi, sumWritten, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, sumWritten_updBdi, sumWritten_findBdi_le, updBdi_length, sumWritten_append, findBdi_gs, findBdi_gn, sumWritten_app_add, sumWritten_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updBdi, sumMarked, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, sumMarked_updBdi, sumMarked_findBdi_le, updBdi_length, sumMarked_append, findBdi_gs, findBdi_gn, sumMarked_app_add, sumMarked_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, sumDirty, sumWriteback, sumWritten, sumMarked, findBdi_mem, findBdi_none, findBdi_isNone, findBdi_gs, findBdi_gn, findBdi_pk]
  · omega
  · omega
  · grind [findBdi, updBdi, NoDupBdis, findBdi_mem, findBdi_none, findBdi_isNone, findBdi_uniq, updBdi_mem, updBdi_same, updBdi_other, updBdi_memk, updBdi_length, NoDupBdis_updBdi, NoDupBdis_append, NoDupBdis_cat_bdiId, findBdi_gs, findBdi_gn, NoDupBdis_ap_id, NoDupBdis_updBdi_id, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, updBdi_NoDupBdis_yk, findBdi_pk, NoDupBdis_tail_sq, NoDupBdis_dropLast_sq]
  · grind [findBdi, updBdi, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, updBdi_length, findBdi_gs, findBdi_gn, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updBdi, sumDirty, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, sumDirty_updBdi, sumDirty_findBdi_le, updBdi_length, sumDirty_append, findBdi_gs, findBdi_gn, sumDirty_app_add, sumDirty_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updBdi, sumWriteback, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, sumWriteback_updBdi, sumWriteback_findBdi_le, updBdi_length, sumWriteback_append, findBdi_gs, findBdi_gn, sumWriteback_app_add, sumWriteback_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updBdi, sumWritten, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, sumWritten_updBdi, sumWritten_findBdi_le, updBdi_length, sumWritten_append, findBdi_gs, findBdi_gn, sumWritten_app_add, sumWritten_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updBdi, sumMarked, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, sumMarked_updBdi, sumMarked_findBdi_le, updBdi_length, sumMarked_append, findBdi_gs, findBdi_gn, sumMarked_app_add, sumMarked_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · omega
  · omega
  · omega
  · grind [findBdi, updBdi, NoDupBdis, findBdi_mem, findBdi_none, findBdi_isNone, findBdi_uniq, updBdi_mem, updBdi_same, updBdi_other, updBdi_memk, updBdi_length, NoDupBdis_updBdi, NoDupBdis_append, NoDupBdis_cat_bdiId, findBdi_gs, findBdi_gn, NoDupBdis_ap_id, NoDupBdis_updBdi_id, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, updBdi_NoDupBdis_yk, findBdi_pk, NoDupBdis_tail_sq, NoDupBdis_dropLast_sq]
  · grind [findBdi, updBdi, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, updBdi_length, findBdi_gs, findBdi_gn, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updBdi, sumDirty, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, sumDirty_updBdi, sumDirty_findBdi_le, updBdi_length, sumDirty_append, findBdi_gs, findBdi_gn, sumDirty_app_add, sumDirty_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updBdi, sumWriteback, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, sumWriteback_updBdi, sumWriteback_findBdi_le, updBdi_length, sumWriteback_append, findBdi_gs, findBdi_gn, sumWriteback_app_add, sumWriteback_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updBdi, sumWritten, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, sumWritten_updBdi, sumWritten_findBdi_le, updBdi_length, sumWritten_append, findBdi_gs, findBdi_gn, sumWritten_app_add, sumWritten_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updBdi, sumMarked, findBdi_mem, findBdi_none, findBdi_isNone, updBdi_mem, updBdi_same, updBdi_other, sumMarked_updBdi, sumMarked_findBdi_le, updBdi_length, sumMarked_append, findBdi_gs, findBdi_gn, sumMarked_app_add, sumMarked_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, findBdi_pk]
  · omega
theorem run_ok (ops : List WbOp) : ∀ s, ValidWb s → ValidWb (runWb s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidWb, initWb, clampBgThresh, findBdi, updBdi, sumDirty, sumWriteback, sumWritten, sumMarked, NoDupBdis, findBdi_mem, findBdi_none, findBdi_isNone, findBdi_uniq, updBdi_mem, updBdi_same, updBdi_other, updBdi_memk, sumDirty_updBdi, sumWriteback_updBdi, sumWritten_updBdi, sumMarked_updBdi, sumDirty_findBdi_le, sumWriteback_findBdi_le, sumWritten_findBdi_le, sumMarked_findBdi_le, updBdi_length, NoDupBdis_updBdi, sumDirty_append, sumWriteback_append, sumWritten_append, sumMarked_append, NoDupBdis_append, NoDupBdis_cat_bdiId, findBdi_gs, findBdi_gn, sumDirty_app_add, sumWriteback_app_add, sumWritten_app_add, sumMarked_app_add, NoDupBdis_ap_id, NoDupBdis_updBdi_id, sumDirty_findBdi_fle, sumWriteback_findBdi_fle, sumWritten_findBdi_fle, sumMarked_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, updBdi_NoDupBdis_yk, findBdi_pk, NoDupBdis_tail_sq, NoDupBdis_dropLast_sq]; done) | grind [ValidWb, initWb, clampBgThresh, findBdi, updBdi, sumDirty, sumWriteback, sumWritten, sumMarked, NoDupBdis, findBdi_mem, findBdi_none, findBdi_isNone, findBdi_uniq, updBdi_mem, updBdi_same, updBdi_other, updBdi_memk, sumDirty_updBdi, sumWriteback_updBdi, sumWritten_updBdi, sumMarked_updBdi, sumDirty_findBdi_le, sumWriteback_findBdi_le, sumWritten_findBdi_le, sumMarked_findBdi_le, updBdi_length, NoDupBdis_updBdi, sumDirty_append, sumWriteback_append, sumWritten_append, sumMarked_append, NoDupBdis_append, NoDupBdis_cat_bdiId, findBdi_gs, findBdi_gn, sumDirty_app_add, sumWriteback_app_add, sumWritten_app_add, sumMarked_app_add, NoDupBdis_ap_id, NoDupBdis_updBdi_id, sumDirty_findBdi_fle, sumWriteback_findBdi_fle, sumWritten_findBdi_fle, sumMarked_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, updBdi_NoDupBdis_yk, findBdi_pk, NoDupBdis_tail_sq, NoDupBdis_dropLast_sq] | (simp [ValidWb, initWb, clampBgThresh, findBdi, updBdi, sumDirty, sumWriteback, sumWritten, sumMarked, NoDupBdis, findBdi_mem, findBdi_none, findBdi_isNone, findBdi_uniq, updBdi_mem, updBdi_same, updBdi_other, updBdi_memk, sumDirty_updBdi, sumWriteback_updBdi, sumWritten_updBdi, sumMarked_updBdi, sumDirty_findBdi_le, sumWriteback_findBdi_le, sumWritten_findBdi_le, sumMarked_findBdi_le, updBdi_length, NoDupBdis_updBdi, sumDirty_append, sumWriteback_append, sumWritten_append, sumMarked_append, NoDupBdis_append, NoDupBdis_cat_bdiId, findBdi_gs, findBdi_gn, sumDirty_app_add, sumWriteback_app_add, sumWritten_app_add, sumMarked_app_add, NoDupBdis_ap_id, NoDupBdis_updBdi_id, sumDirty_findBdi_fle, sumWriteback_findBdi_fle, sumWritten_findBdi_fle, sumMarked_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, updBdi_NoDupBdis_yk, findBdi_pk, NoDupBdis_tail_sq, NoDupBdis_dropLast_sq]; omega))
  · grind [ValidWb, stepWb, clampBgThresh, findBdi, updBdi, sumDirty, sumWriteback, sumWritten, sumMarked, NoDupBdis, findBdi_mem, findBdi_none, findBdi_isNone, findBdi_uniq, updBdi_mem, updBdi_same, updBdi_other, updBdi_memk, sumDirty_updBdi, sumWriteback_updBdi, sumWritten_updBdi, sumMarked_updBdi, sumDirty_findBdi_le, sumWriteback_findBdi_le, sumWritten_findBdi_le, sumMarked_findBdi_le, updBdi_length, NoDupBdis_updBdi, sumDirty_append, sumWriteback_append, sumWritten_append, sumMarked_append, NoDupBdis_append, NoDupBdis_cat_bdiId, findBdi_gs, findBdi_gn, sumDirty_app_add, sumWriteback_app_add, sumWritten_app_add, sumMarked_app_add, NoDupBdis_ap_id, NoDupBdis_updBdi_id, sumDirty_findBdi_fle, sumWriteback_findBdi_fle, sumWritten_findBdi_fle, sumMarked_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, updBdi_NoDupBdis_yk, findBdi_pk, NoDupBdis_tail_sq, NoDupBdis_dropLast_sq]
  · grind [ValidWb, stepWb, clampBgThresh, findBdi, updBdi, sumDirty, sumWriteback, sumWritten, sumMarked, NoDupBdis, findBdi_mem, findBdi_none, findBdi_isNone, findBdi_uniq, updBdi_mem, updBdi_same, updBdi_other, updBdi_memk, sumDirty_updBdi, sumWriteback_updBdi, sumWritten_updBdi, sumMarked_updBdi, sumDirty_findBdi_le, sumWriteback_findBdi_le, sumWritten_findBdi_le, sumMarked_findBdi_le, updBdi_length, NoDupBdis_updBdi, sumDirty_append, sumWriteback_append, sumWritten_append, sumMarked_append, NoDupBdis_append, NoDupBdis_cat_bdiId, findBdi_gs, findBdi_gn, sumDirty_app_add, sumWriteback_app_add, sumWritten_app_add, sumMarked_app_add, NoDupBdis_ap_id, NoDupBdis_updBdi_id, sumDirty_findBdi_fle, sumWriteback_findBdi_fle, sumWritten_findBdi_fle, sumMarked_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, updBdi_NoDupBdis_yk, findBdi_pk, NoDupBdis_tail_sq, NoDupBdis_dropLast_sq]
  · grind [ValidWb, stepWb, clampBgThresh, findBdi, updBdi, sumDirty, sumWriteback, sumWritten, sumMarked, NoDupBdis, findBdi_mem, findBdi_none, findBdi_isNone, findBdi_uniq, updBdi_mem, updBdi_same, updBdi_other, updBdi_memk, sumDirty_updBdi, sumWriteback_updBdi, sumWritten_updBdi, sumMarked_updBdi, sumDirty_findBdi_le, sumWriteback_findBdi_le, sumWritten_findBdi_le, sumMarked_findBdi_le, updBdi_length, NoDupBdis_updBdi, sumDirty_append, sumWriteback_append, sumWritten_append, sumMarked_append, NoDupBdis_append, NoDupBdis_cat_bdiId, findBdi_gs, findBdi_gn, sumDirty_app_add, sumWriteback_app_add, sumWritten_app_add, sumMarked_app_add, NoDupBdis_ap_id, NoDupBdis_updBdi_id, sumDirty_findBdi_fle, sumWriteback_findBdi_fle, sumWritten_findBdi_fle, sumMarked_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, updBdi_NoDupBdis_yk, findBdi_pk, NoDupBdis_tail_sq, NoDupBdis_dropLast_sq]
  · grind [ValidWb, stepWb, clampBgThresh, findBdi, updBdi, sumDirty, sumWriteback, sumWritten, sumMarked, NoDupBdis, findBdi_mem, findBdi_none, findBdi_isNone, findBdi_uniq, updBdi_mem, updBdi_same, updBdi_other, updBdi_memk, sumDirty_updBdi, sumWriteback_updBdi, sumWritten_updBdi, sumMarked_updBdi, sumDirty_findBdi_le, sumWriteback_findBdi_le, sumWritten_findBdi_le, sumMarked_findBdi_le, updBdi_length, NoDupBdis_updBdi, sumDirty_append, sumWriteback_append, sumWritten_append, sumMarked_append, NoDupBdis_append, NoDupBdis_cat_bdiId, findBdi_gs, findBdi_gn, sumDirty_app_add, sumWriteback_app_add, sumWritten_app_add, sumMarked_app_add, NoDupBdis_ap_id, NoDupBdis_updBdi_id, sumDirty_findBdi_fle, sumWriteback_findBdi_fle, sumWritten_findBdi_fle, sumMarked_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, updBdi_NoDupBdis_yk, findBdi_pk, NoDupBdis_tail_sq, NoDupBdis_dropLast_sq]
  · grind [ValidWb, stepWb, clampBgThresh, findBdi, updBdi, sumDirty, sumWriteback, sumWritten, sumMarked, NoDupBdis, findBdi_mem, findBdi_none, findBdi_isNone, findBdi_uniq, updBdi_mem, updBdi_same, updBdi_other, updBdi_memk, sumDirty_updBdi, sumWriteback_updBdi, sumWritten_updBdi, sumMarked_updBdi, sumDirty_findBdi_le, sumWriteback_findBdi_le, sumWritten_findBdi_le, sumMarked_findBdi_le, updBdi_length, NoDupBdis_updBdi, sumDirty_append, sumWriteback_append, sumWritten_append, sumMarked_append, NoDupBdis_append, NoDupBdis_cat_bdiId, findBdi_gs, findBdi_gn, sumDirty_app_add, sumWriteback_app_add, sumWritten_app_add, sumMarked_app_add, NoDupBdis_ap_id, NoDupBdis_updBdi_id, sumDirty_findBdi_fle, sumWriteback_findBdi_fle, sumWritten_findBdi_fle, sumMarked_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, updBdi_NoDupBdis_yk, findBdi_pk, NoDupBdis_tail_sq, NoDupBdis_dropLast_sq]
  · grind [ValidWb, stepWb, clampBgThresh, findBdi, updBdi, sumDirty, sumWriteback, sumWritten, sumMarked, NoDupBdis, findBdi_mem, findBdi_none, findBdi_isNone, findBdi_uniq, updBdi_mem, updBdi_same, updBdi_other, updBdi_memk, sumDirty_updBdi, sumWriteback_updBdi, sumWritten_updBdi, sumMarked_updBdi, sumDirty_findBdi_le, sumWriteback_findBdi_le, sumWritten_findBdi_le, sumMarked_findBdi_le, updBdi_length, NoDupBdis_updBdi, sumDirty_append, sumWriteback_append, sumWritten_append, sumMarked_append, NoDupBdis_append, NoDupBdis_cat_bdiId, findBdi_gs, findBdi_gn, sumDirty_app_add, sumWriteback_app_add, sumWritten_app_add, sumMarked_app_add, NoDupBdis_ap_id, NoDupBdis_updBdi_id, sumDirty_findBdi_fle, sumWriteback_findBdi_fle, sumWritten_findBdi_fle, sumMarked_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, updBdi_NoDupBdis_yk, findBdi_pk, NoDupBdis_tail_sq, NoDupBdis_dropLast_sq]
  · (simp_all [clampBgThresh, findBdi, updBdi, sumDirty, sumWriteback, sumWritten, sumMarked, initWb, stepWb, runWb, NoDupBdis, ValidWb, wbWitnessTrace, findBdi_mem, findBdi_none, findBdi_isNone, findBdi_uniq, updBdi_mem, updBdi_same, updBdi_other, updBdi_memk, sumDirty_updBdi, sumWriteback_updBdi, sumWritten_updBdi, sumMarked_updBdi, sumDirty_findBdi_le, sumWriteback_findBdi_le, sumWritten_findBdi_le, sumMarked_findBdi_le, updBdi_length, NoDupBdis_updBdi, sumDirty_append, sumWriteback_append, sumWritten_append, sumMarked_append, NoDupBdis_append, NoDupBdis_cat_bdiId, findBdi_gs, findBdi_gn, sumDirty_app_add, sumWriteback_app_add, sumWritten_app_add, sumMarked_app_add, NoDupBdis_ap_id, NoDupBdis_updBdi_id, sumDirty_findBdi_fle, sumWriteback_findBdi_fle, sumWritten_findBdi_fle, sumMarked_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, updBdi_NoDupBdis_yk, findBdi_pk, NoDupBdis_tail_sq, NoDupBdis_dropLast_sq]; done)
  · (simp_all [clampBgThresh, findBdi, updBdi, sumDirty, sumWriteback, sumWritten, sumMarked, initWb, stepWb, runWb, NoDupBdis, ValidWb, wbWitnessTrace, findBdi_mem, findBdi_none, findBdi_isNone, findBdi_uniq, updBdi_mem, updBdi_same, updBdi_other, updBdi_memk, sumDirty_updBdi, sumWriteback_updBdi, sumWritten_updBdi, sumMarked_updBdi, sumDirty_findBdi_le, sumWriteback_findBdi_le, sumWritten_findBdi_le, sumMarked_findBdi_le, updBdi_length, NoDupBdis_updBdi, sumDirty_append, sumWriteback_append, sumWritten_append, sumMarked_append, NoDupBdis_append, NoDupBdis_cat_bdiId, findBdi_gs, findBdi_gn, sumDirty_app_add, sumWriteback_app_add, sumWritten_app_add, sumMarked_app_add, NoDupBdis_ap_id, NoDupBdis_updBdi_id, sumDirty_findBdi_fle, sumWriteback_findBdi_fle, sumWritten_findBdi_fle, sumMarked_findBdi_fle, updBdi_yw, updBdi_findBdi_fs, updBdi_findBdi_fo, updBdi_NoDupBdis_yk, findBdi_pk, NoDupBdis_tail_sq, NoDupBdis_dropLast_sq]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
