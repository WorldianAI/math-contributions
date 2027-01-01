/-
  AutoPrize (autoprize.org), problem linux-net-sched-qfq-agg-group-elig-vfinish-order
  Accepted 2026-12-31, proof id 61226, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findAgg_mem (k : Nat) (l : List QfqAgg) (e : QfqAgg) (h : findAgg k l = some e) : e ∈ l ∧ e.aid = k := by
  induction l <;> first | grind [findAgg] | grind (splits := 20) [findAgg, Option.isSome]
theorem findAgg_none (k : Nat) (l : List QfqAgg) (h : findAgg k l = none) : ∀ e ∈ l, e.aid ≠ k := by
  induction l <;> first | grind [findAgg] | grind (splits := 20) [findAgg, Option.isSome]
theorem findAgg_isNone (k : Nat) (l : List QfqAgg) (h : (findAgg k l).isSome = false) : findAgg k l = none := by
  induction l <;> first | grind [findAgg, Option.isSome] | grind (splits := 20) [findAgg, Option.isSome, Option.isSome]
theorem modAgg_mem (k : Nat) (fn : QfqAgg → QfqAgg) (l : List QfqAgg) (x : QfqAgg) (h : x ∈ modAgg k fn l) : x ∈ l ∨ ∃ e, findAgg k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findAgg, modAgg] | grind (splits := 20) [findAgg, modAgg, Option.isSome]
theorem modAgg_same (k : Nat) (fn : QfqAgg → QfqAgg) (l : List QfqAgg) (hf : ∀ e, (fn e).aid = e.aid) : findAgg k (modAgg k fn l) = (findAgg k l).map fn := by
  induction l <;> first | grind [findAgg, modAgg] | grind (splits := 20) [findAgg, modAgg, Option.isSome]
theorem modAgg_other (k j : Nat) (fn : QfqAgg → QfqAgg) (l : List QfqAgg) (hf : ∀ e, (fn e).aid = e.aid) (h : j ≠ k) : findAgg j (modAgg k fn l) = findAgg j l := by
  induction l <;> first | grind [findAgg, modAgg] | grind (splits := 20) [findAgg, modAgg, Option.isSome]
theorem sumAggLens_modAgg (k : Nat) (fn : QfqAgg → QfqAgg) (l : List QfqAgg) (e : QfqAgg) (h : findAgg k l = some e) : sumAggLens (modAgg k fn l) + (e.queue.length) = sumAggLens l + ((fn e).queue.length) := by
  induction l <;> first | grind [findAgg, modAgg, sumAggLens] | grind (splits := 20) [findAgg, modAgg, sumAggLens, Option.isSome]
theorem sumAggBytes_modAgg (k : Nat) (fn : QfqAgg → QfqAgg) (l : List QfqAgg) (e : QfqAgg) (h : findAgg k l = some e) : sumAggBytes (modAgg k fn l) + (sumNatList e.queue) = sumAggBytes l + (sumNatList (fn e).queue) := by
  induction l <;> first | grind [findAgg, modAgg, sumAggBytes] | grind (splits := 20) [findAgg, modAgg, sumAggBytes, Option.isSome]
theorem sumAggLens_findAgg_le (k : Nat) (l : List QfqAgg) (e : QfqAgg) (h : findAgg k l = some e) : (e.queue.length) ≤ sumAggLens l := by
  induction l <;> first | grind [findAgg, sumAggLens] | grind (splits := 20) [findAgg, sumAggLens, Option.isSome]
theorem sumAggBytes_findAgg_le (k : Nat) (l : List QfqAgg) (e : QfqAgg) (h : findAgg k l = some e) : (sumNatList e.queue) ≤ sumAggBytes l := by
  induction l <;> first | grind [findAgg, sumAggBytes] | grind (splits := 20) [findAgg, sumAggBytes, Option.isSome]
theorem modAgg_length (k : Nat) (fn : QfqAgg → QfqAgg) (l : List QfqAgg) : (modAgg k fn l).length = l.length := by
  induction l <;> first | grind [modAgg] | grind (splits := 20) [modAgg, Option.isSome]
theorem sumNatList_append (l m : List Nat) : sumNatList (l ++ m) = sumNatList l + sumNatList m := by
  induction l <;> first | grind [sumNatList] | grind (splits := 20) [sumNatList, Option.isSome]
theorem sumAggLens_append (l m : List QfqAgg) : sumAggLens (l ++ m) = sumAggLens l + sumAggLens m := by
  induction l <;> first | grind [sumAggLens] | grind (splits := 20) [sumAggLens, Option.isSome]
theorem sumAggBytes_append (l m : List QfqAgg) : sumAggBytes (l ++ m) = sumAggBytes l + sumAggBytes m := by
  induction l <;> first | grind [sumAggBytes] | grind (splits := 20) [sumAggBytes, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findAgg_gs (aid : Nat) (l : List QfqAgg) (x : QfqAgg) (h : findAgg aid l = some x) : x ∈ l ∧ (x.aid == aid) := by
  induction l <;> first | grind [findAgg] | grind (splits := 20) [findAgg, Option.isSome]
theorem findAgg_gn (aid : Nat) (l : List QfqAgg) (h : findAgg aid l = none) : ∀ x ∈ l, ¬(x.aid == aid) := by
  induction l <;> first | grind [findAgg] | grind (splits := 20) [findAgg, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem sumNatList_app_add  (l m : List Nat) : sumNatList  (l ++ m) = sumNatList  l + sumNatList  m := by
  induction l <;> first | grind [sumNatList] | grind (splits := 20) [sumNatList, Option.isSome]
theorem sumAggLens_app_add  (l m : List QfqAgg) : sumAggLens  (l ++ m) = sumAggLens  l + sumAggLens  m := by
  induction l <;> first | grind [sumAggLens] | grind (splits := 20) [sumAggLens, Option.isSome]
theorem sumAggBytes_app_add  (l m : List QfqAgg) : sumAggBytes  (l ++ m) = sumAggBytes  l + sumAggBytes  m := by
  induction l <;> first | grind [sumAggBytes] | grind (splits := 20) [sumAggBytes, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_aid_ap_id (a : QfqAgg) (l : List QfqAgg) (h : NoDupNat (l.map (·.aid))) (h2 : ∀ x ∈ l, x.aid ≠ a.aid) : NoDupNat ((l ++ [a]).map (·.aid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem modAgg_aid_s_hh (aid : Nat) (f : QfqAgg → QfqAgg) (l : List QfqAgg) (hf_f : ∀ x, (f x).aid = x.aid) : ((modAgg aid f l).map (·.aid)).Sublist (l.map (·.aid)) := by
  induction l with
  | nil => simp [modAgg]
  | cons a0 t ih =>
    simp only [modAgg, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_aid_modAgg_id (aid : Nat) (f : QfqAgg → QfqAgg) (l : List QfqAgg) (hf_f : ∀ x, (f x).aid = x.aid) (h : NoDupNat (l.map (·.aid))) : NoDupNat ((modAgg aid f l).map (·.aid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (modAgg_aid_s_hh aid f l hf_f)
theorem sumAggLens_findAgg_fle  (k0 : Nat) (l0 : List QfqAgg) (e0 : QfqAgg) (h : findAgg k0 l0 = some e0) : e0.queue.length ≤ sumAggLens l0 := by
  induction l0 with
  | nil => simp [findAgg] at h
  | cons a0 t0 ih =>
    simp only [findAgg] at h; split at h
    · cases h; simp only [sumAggLens]; omega
    · have := ih h; simp only [sumAggLens]; omega
theorem sumAggBytes_findAgg_fle  (k0 : Nat) (l0 : List QfqAgg) (e0 : QfqAgg) (h : findAgg k0 l0 = some e0) : sumNatList e0.queue ≤ sumAggBytes l0 := by
  induction l0 with
  | nil => simp [findAgg] at h
  | cons a0 t0 ih =>
    simp only [findAgg] at h; split at h
    · cases h; simp only [sumAggBytes]; omega
    · have := ih h; simp only [sumAggBytes]; omega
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
theorem NoDupNat_QfqAgg_aid_uq_hh (l : List QfqAgg) (hn : NoDupNat (l.map (·.aid))) (x y : QfqAgg) (hx : x ∈ l) (hy : y ∈ l) (e : x.aid = y.aid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_QfqAgg_aid_ax_hh (l : List QfqAgg) (a : QfqAgg) (hn : NoDupNat (l.map (·.aid))) (h : ∀ y ∈ l, y.aid ≠ a.aid) : NoDupNat ((l ++ [a]).map (·.aid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_QfqAgg_bytesSent_uq_hh (l : List QfqAgg) (hn : NoDupNat (l.map (·.bytesSent))) (x y : QfqAgg) (hx : x ∈ l) (hy : y ∈ l) (e : x.bytesSent = y.bytesSent) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_QfqAgg_bytesSent_ax_hh (l : List QfqAgg) (a : QfqAgg) (hn : NoDupNat (l.map (·.bytesSent))) (h : ∀ y ∈ l, y.bytesSent ≠ a.bytesSent) : NoDupNat ((l ++ [a]).map (·.bytesSent)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_QfqAgg_rounds_uq_hh (l : List QfqAgg) (hn : NoDupNat (l.map (·.rounds))) (x y : QfqAgg) (hx : x ∈ l) (hy : y ∈ l) (e : x.rounds = y.rounds) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_QfqAgg_rounds_ax_hh (l : List QfqAgg) (a : QfqAgg) (hn : NoDupNat (l.map (·.rounds))) (h : ∀ y ∈ l, y.rounds ≠ a.rounds) : NoDupNat ((l ++ [a]).map (·.rounds)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem modAgg_yw (aid0 : Nat) (f0 : QfqAgg → QfqAgg) (l : List QfqAgg) (x : QfqAgg) (h : x ∈ modAgg aid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.aid = aid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [modAgg] at h
  | cons a0 t ih => simp only [modAgg] at h; grind
theorem modAgg_yz_hh (aid0 : Nat) (f0 : QfqAgg → QfqAgg) (l : List QfqAgg) (h : ∀ y ∈ l, y.aid ≠ aid0) : modAgg aid0 f0 l = l := by
  induction l with
  | nil => simp [modAgg]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [modAgg, *]
theorem modAgg_aid_yk_hh (aid0 : Nat) (f0 : QfqAgg → QfqAgg) (l : List QfqAgg) (hf : ∀ y, (f0 y).aid = y.aid) (hn : (l.map (·.aid)).Nodup) (x : QfqAgg) (h : x ∈ modAgg aid0 f0 l) : (x ∈ l ∧ x.aid ≠ aid0) ∨ ∃ y ∈ l, y.aid = aid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [modAgg] at h
  | cons a0 t ih => have hz := modAgg_yz_hh aid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [modAgg] at h; grind
theorem sumAggLens_modAgg_ym_hh  (aid0 : Nat) (f0 : QfqAgg → QfqAgg) (l : List QfqAgg) (e : QfqAgg) (hn : (l.map (·.aid)).Nodup) (hm : e ∈ l) (hk : e.aid = aid0) : sumAggLens  (modAgg aid0 f0 l) + sumAggLens  [e] = sumAggLens  l + sumAggLens  [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := modAgg_yz_hh aid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [modAgg, sumAggLens, w, hk]; try omega
    · have := i g; have c : ¬ (a0.aid = aid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [modAgg, sumAggLens, c] at *; omega
theorem sumAggLens_modAgg_NoDupNat_yp_hh  (aid0 : Nat) (f0 : QfqAgg → QfqAgg) (l : List QfqAgg) (e : QfqAgg) (hn : NoDupNat (l.map (·.aid))) (hm : e ∈ l) (hk : e.aid = aid0) : sumAggLens  (modAgg aid0 f0 l) + sumAggLens  [e] = sumAggLens  l + sumAggLens  [f0 e] := by
  rw [NoDupNat_n_hh] at hn; exact sumAggLens_modAgg_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumAggLens_modAgg_NoDupNat_yp_hh => sumAggLens  (modAgg aid0 f0 l), e ∈ l
theorem sumAggBytes_modAgg_ym_hh  (aid0 : Nat) (f0 : QfqAgg → QfqAgg) (l : List QfqAgg) (e : QfqAgg) (hn : (l.map (·.aid)).Nodup) (hm : e ∈ l) (hk : e.aid = aid0) : sumAggBytes  (modAgg aid0 f0 l) + sumAggBytes  [e] = sumAggBytes  l + sumAggBytes  [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := modAgg_yz_hh aid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [modAgg, sumAggBytes, w, hk]; try omega
    · have := i g; have c : ¬ (a0.aid = aid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [modAgg, sumAggBytes, c] at *; omega
theorem sumAggBytes_modAgg_NoDupNat_yp_hh  (aid0 : Nat) (f0 : QfqAgg → QfqAgg) (l : List QfqAgg) (e : QfqAgg) (hn : NoDupNat (l.map (·.aid))) (hm : e ∈ l) (hk : e.aid = aid0) : sumAggBytes  (modAgg aid0 f0 l) + sumAggBytes  [e] = sumAggBytes  l + sumAggBytes  [f0 e] := by
  rw [NoDupNat_n_hh] at hn; exact sumAggBytes_modAgg_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumAggBytes_modAgg_NoDupNat_yp_hh => sumAggBytes  (modAgg aid0 f0 l), e ∈ l
theorem modAgg_findAgg_fs (aid0 : Nat) (f0 : QfqAgg → QfqAgg) (l : List QfqAgg) (hf : ∀ y, (f0 y).aid = y.aid) : findAgg aid0 (modAgg aid0 f0 l) = (findAgg aid0 l).map f0 := by
  induction l with
  | nil => simp [modAgg, findAgg]
  | cons a0 t ih => by_cases c : a0.aid = aid0 <;> simp [modAgg, findAgg, c, hf, ih]
theorem modAgg_findAgg_fo (aid0 : Nat) (f0 : QfqAgg → QfqAgg) (l : List QfqAgg) (j : Nat) (hf : ∀ y, (f0 y).aid = y.aid) (hj : j ≠ aid0) : findAgg j (modAgg aid0 f0 l) = findAgg j l := by
  induction l with
  | nil => simp [modAgg, findAgg]
  | cons a0 t ih => by_cases c : a0.aid = aid0 <;> by_cases c2 : a0.aid = j <;> first | (simp [modAgg, findAgg, c, c2, hf, ih]; done) | (simp [modAgg, findAgg, c, c2, hf, ih] <;> simp_all; done) | grind [modAgg, findAgg]
theorem modAgg_NoDupNat_yi_hh (aid0 : Nat) (f0 : QfqAgg → QfqAgg) (l : List QfqAgg) (y : QfqAgg) (hn : NoDupNat (l.map (·.aid))) (h : y ∈ l) : (y ∈ modAgg aid0 f0 l ∧ y.aid ≠ aid0) ∨ (f0 y ∈ modAgg aid0 f0 l ∧ y.aid = aid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := modAgg_yz_hh aid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.aid = aid0
      · exact Or.inr ⟨by simp [modAgg, c], c⟩
      · exact Or.inl ⟨by simp [modAgg, c], c⟩
    · by_cases c : a0.aid = aid0
      · have e : y.aid ≠ aid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [modAgg, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [modAgg, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [modAgg, c, q.1], q.2⟩
grind_pattern modAgg_NoDupNat_yi_hh => modAgg aid0 f0 l, y ∈ l
theorem modAgg_NoDupNat_ye_hh (aid0 : Nat) (f0 : QfqAgg → QfqAgg) (l : List QfqAgg) (e x : QfqAgg) (hf : ∀ y, (f0 y).aid = y.aid) (hn : NoDupNat (l.map (·.aid))) (hm : e ∈ l) (hk : e.aid = aid0) (h : x ∈ modAgg aid0 f0 l) : (x ∈ l ∧ x.aid ≠ aid0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases modAgg_aid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_QfqAgg_aid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern modAgg_NoDupNat_ye_hh => x ∈ modAgg aid0 f0 l, e ∈ l
theorem modAgg_NoDupNat_yk (aid0 : Nat) (f0 : QfqAgg → QfqAgg) (l : List QfqAgg) (hf : ∀ y, (f0 y).aid = y.aid) (hn : NoDupNat (l.map (·.aid))) (x : QfqAgg) (h : x ∈ modAgg aid0 f0 l) : (x ∈ l ∧ x.aid ≠ aid0) ∨ ∃ y ∈ l, y.aid = aid0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact modAgg_aid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findAgg_pk_hh (aid0 : Nat) (l : List QfqAgg) (e : QfqAgg) (h : findAgg aid0 l = some e) : e ∈ l ∧ (e.aid == aid0) := by
  induction l generalizing e with
  | nil => simp [findAgg] at h
  | cons a0 t ih => first | grind [findAgg] | (simp only [findAgg] at h; (repeat' split at h) <;> grind)
grind_pattern findAgg_pk_hh => findAgg aid0 l, some e
theorem findAgg_pk (aid0 : Nat) (l : List QfqAgg) (e : QfqAgg) (h : findAgg aid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findAgg] at h
  | cons a0 t ih => first | grind [findAgg] | (simp only [findAgg] at h; (repeat' split at h) <;> grind)
theorem pickEligibleAux_pk (sysV0 : Nat)  (l : List QfqAgg) : ∀ (best0 : Option QfqAgg) (e : QfqAgg) (h : pickEligibleAux sysV0 best0 l = some e), best0 = some e ∨ e ∈ l := by
  induction l with
  | nil => intro o e h; simp [pickEligibleAux] at h; simp [h]
  | cons a0 t ih => intro o e h; first | grind [pickEligibleAux] | (cases o <;> simp only [pickEligibleAux] at h <;> grind)
theorem pickEligibleMinFinish_pk (sysV0 : Nat) (aggs0 : List QfqAgg) (e : QfqAgg) (h : pickEligibleMinFinish sysV0 aggs0 = some e) : e ∈ aggs0 := by
  grind [pickEligibleMinFinish, findAgg_pk, pickEligibleAux_pk, List.mem_filter]
theorem sumAggLens_ml_hh  (l : List QfqAgg) (e : QfqAgg) (h : e ∈ l) : sumAggLens  [e] ≤ sumAggLens  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumAggLens]; omega
                    · have := ih g; simp only [sumAggLens] at *; omega
grind_pattern sumAggLens_ml_hh => sumAggLens  l, e ∈ l
theorem sumAggBytes_ml_hh  (l : List QfqAgg) (e : QfqAgg) (h : e ∈ l) : sumAggBytes  [e] ≤ sumAggBytes  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumAggBytes]; omega
                    · have := ih g; simp only [sumAggBytes] at *; omega
grind_pattern sumAggBytes_ml_hh => sumAggBytes  l, e ∈ l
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
def cn (g : QfqAgg → Nat) : List QfqAgg → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : QfqAgg → Nat) (l : List QfqAgg) (x : QfqAgg) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem ku (i : Nat) (f : QfqAgg → QfqAgg) (l : List QfqAgg) (p : QfqAgg) (h : findAgg i l = some p) (n : NoDupNat (l.map (·.aid))) (hk : (f p).aid = p.aid) : (p ∈ l ∧ p.aid = i) ∧ (modAgg i f l).map (·.aid) = l.map (·.aid) ∧ (∀ x ∈ modAgg i f l, x = f p ∨ (x ∈ l ∧ x.aid ≠ i)) ∧ (∀ g : QfqAgg → Nat, cn g (modAgg i f l) + g p = cn g l + g (f p)) ∧ findAgg i (modAgg i f l) = some (f p) ∧ f p ∈ modAgg i f l ∧ ∀ y ∈ l, y.aid ≠ i → y ∈ modAgg i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findAgg] at h; simp only [modAgg]; split at h
    · rename_i z; cases h; have z' : p.aid = i := by simpa using z
      rw [if_pos z]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [findAgg]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.aid ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [findAgg]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem gn (i : Nat) (l : List QfqAgg) (h : findAgg i l = none) : ∀ r ∈ l, r.aid ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [findAgg] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List QfqAgg) (h : findAgg i l = none) : i ∉ l.map (·.aid) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem mf (l : List QfqAgg) (h : NoDupNat (l.map (·.aid))) (d : QfqAgg) (m : d ∈ l) : findAgg d.aid l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [findAgg]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
theorem s1 (l : List QfqAgg) : sumAggLens l = cn (fun a => a.queue.length) l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [sumAggLens, cn, ih]
theorem s2 (l : List QfqAgg) : sumAggBytes l = cn (fun a => sumNatList a.queue) l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [sumAggBytes, cn, ih]
def El (v : Nat) (a : QfqAgg) : Prop := a.queue ≠ [] ∧ a.vStart ≤ v
def le' (x a : QfqAgg) : Prop := x.vFinish < a.vFinish ∨ (x.vFinish = a.vFinish ∧ x.aid ≤ a.aid)
theorem lt3 {a b c : QfqAgg} (h : le' a b) (g : le' b c) : le' a c := by unfold le' at *; omega
theorem el (v : Nat) (a : QfqAgg) : (!a.queue.isEmpty && decide (a.vStart ≤ v)) = true ↔ El v a := by simp [El]
theorem pa (v : Nat) (l : List QfqAgg) (b : Option QfqAgg) (hb : ∀ x, b = some x → El v x) : (pickEligibleAux v b l = none → b = none ∧ ∀ a ∈ l, ¬ El v a) ∧ ∀ x, pickEligibleAux v b l = some x → El v x ∧ (b = some x ∨ x ∈ l) ∧ (∀ y, b = some y → le' x y) ∧ ∀ a ∈ l, El v a → le' x a := by
  induction l generalizing b with
  | nil => exact ⟨fun h => ⟨h, fun a m => (by cases m)⟩, fun x h => ⟨hb x h, Or.inl h, fun y k => by rw [show b = some x from h] at k; cases k; exact Or.inr ⟨rfl, Nat.le_refl _⟩, fun a m => (by cases m)⟩⟩
  | cons a t ih =>
    simp only [pickEligibleAux]; split
    · rename_i z; have z := (el v a).1 z; cases b with
      | none => obtain ⟨p, q⟩ := ih (some a) (fun x k => by cases k; exact z); refine ⟨fun h => (by cases (p h).1), fun x h => ?_⟩
                obtain ⟨q1, q2, q3, q4⟩ := q x h; refine ⟨q1, Or.inr ?_, fun y k => (by cases k), fun y m e => ?_⟩
                · rcases q2 with q2 | q2
                  · cases q2; simp
                  · exact List.mem_cons_of_mem _ q2
                · rcases List.mem_cons.1 m with m | m
                  · rw [m]; exact q3 a rfl
                  · exact q4 y m e
      | some b => (try dsimp only); split
                  · rename_i c; have c : le' a b := by simp only [betterEligible, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at c; unfold le'; omega
                    obtain ⟨p, q⟩ := ih (some a) (fun x k => by cases k; exact z); refine ⟨fun h => (by cases (p h).1), fun x h => ?_⟩
                    obtain ⟨q1, q2, q3, q4⟩ := q x h; refine ⟨q1, Or.inr ?_, fun y k => by cases k; exact lt3 (q3 a rfl) c, fun y m e => ?_⟩
                    · rcases q2 with q2 | q2
                      · cases q2; simp
                      · exact List.mem_cons_of_mem _ q2
                    · rcases List.mem_cons.1 m with m | m
                      · rw [m]; exact q3 a rfl
                      · exact q4 y m e
                  · rename_i c; have c : le' b a := by simp only [betterEligible, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at c; unfold le'; omega
                    obtain ⟨p, q⟩ := ih (some b) hb; refine ⟨fun h => (by cases (p h).1), fun x h => ?_⟩
                    obtain ⟨q1, q2, q3, q4⟩ := q x h; refine ⟨q1, q2.imp id (List.mem_cons_of_mem _), q3, fun y m e => ?_⟩
                    rcases List.mem_cons.1 m with m | m
                    · rw [m]; exact lt3 (q3 b rfl) c
                    · exact q4 y m e
    · rename_i z; have z := fun k => z ((el v a).2 k); obtain ⟨p, q⟩ := ih b hb; refine ⟨fun h => ⟨(p h).1, fun y m => ?_⟩, fun x h => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact z
        · exact (p h).2 y m
      · obtain ⟨q1, q2, q3, q4⟩ := q x h; refine ⟨q1, q2.imp id (List.mem_cons_of_mem _), q3, fun y m e => ?_⟩
        rcases List.mem_cons.1 m with m | m
        · rw [m] at e; exact absurd e z
        · exact q4 y m e
theorem mi (l : List QfqAgg) (c : Option Nat) : (minActiveStartAux c l = none → c = none ∧ ∀ a ∈ l, a.queue = []) ∧ ∀ v, minActiveStartAux c l = some v → c = some v ∨ ∃ a ∈ l, a.queue ≠ [] ∧ a.vStart = v := by
  induction l generalizing c with
  | nil => exact ⟨fun h => ⟨h, fun a m => (by cases m)⟩, fun v h => Or.inl h⟩
  | cons a t ih =>
    simp only [minActiveStartAux]; split
    · rename_i z; have z : a.queue ≠ [] := by simpa using z
      cases c with
      | none => obtain ⟨p, q⟩ := ih (some a.vStart); refine ⟨fun h => (by cases (p h).1), fun v h => Or.inr ?_⟩
                rcases q v h with q | ⟨x, m, q⟩
                · cases q; exact ⟨a, by simp, z, rfl⟩
                · exact ⟨x, List.mem_cons_of_mem _ m, q⟩
      | some c => obtain ⟨p, q⟩ := ih (some (Nat.min c a.vStart)); refine ⟨fun h => (by cases (p h).1), fun v h => ?_⟩
                  rcases q v h with q | ⟨x, m, q⟩
                  · have q := Option.some.inj q; rcases Nat.le_total c a.vStart with k | k
                    · exact Or.inl (by rw [← q]; exact congrArg some (Nat.min_eq_left k).symm)
                    · exact Or.inr ⟨a, by simp, z, by rw [← q]; exact (Nat.min_eq_right k).symm⟩
                  · exact Or.inr ⟨x, List.mem_cons_of_mem _ m, q⟩
    · rename_i z; have z : a.queue = [] := by simpa using z
      obtain ⟨p, q⟩ := ih c; refine ⟨fun h => ⟨(p h).1, fun y m => ?_⟩, fun v h => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact z
        · exact (p h).2 y m
      · rcases q v h with q | ⟨x, m, q⟩
        · exact Or.inl q
        · exact Or.inr ⟨x, List.mem_cons_of_mem _ m, q⟩
theorem pk (v : Nat) (l : List QfqAgg) : (pickEligibleMinFinish v l = none → ∀ a ∈ l, ¬ El v a) ∧ ∀ x, pickEligibleMinFinish v l = some x → El v x ∧ x ∈ l ∧ ∀ a ∈ l, El v a → le' x a := by
  obtain ⟨p, q⟩ := pa v l none (fun x k => (by cases k)); exact ⟨fun h => (p h).2, fun x h => ⟨(q x h).1, (q x h).2.1.resolve_left (fun k => (by cases k)), (q x h).2.2.2⟩⟩
theorem nv (s : QfqState) (v : Nat) (a : pickEligibleMinFinish s.sysV s.aggs = none) (b : minActiveStartAux none s.aggs = some v) : s.sysV < v := by
  rcases (mi _ _).2 v b with q | ⟨x, m, q, r⟩
  · cases q
  · have := (pk _ _).1 a x m; exact Nat.lt_of_not_le fun k => this ⟨q, by rw [r]; exact k⟩
def G (a : QfqAgg) : Prop := a.grp < qfqMaxGroups ∧ a.budgetMax ≥ 1 ∧ a.budget ≤ a.budgetMax ∧ a.vStart ≤ a.vFinish ∧ (∀ p ∈ a.queue, 1 ≤ p ∧ p ≤ a.budgetMax) ∧ (a.queue ≠ [] → a.vFinish = a.vStart + a.budgetMax * slotWidth a.grp)
theorem up (s : QfqState) (h : ValidQfq s) (i : Nat) (a b : QfqAgg) (e : findAgg i s.aggs = some a) (k : b.aid = a.aid) (g : G b) (v x y z w j : Nat) (l : x + a.queue.length + s.totalDequeued = s.totalEnqueued + b.queue.length + y) (r : z + sumNatList a.queue + s.totalDequeuedBytes = s.totalEnqueuedBytes + sumNatList b.queue + w) : ValidQfq ⟨v, modAgg i (fun _ => b) s.aggs, x, y, z, w, j⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := h; obtain ⟨⟨a1, a0⟩, a2, a3, a4, -⟩ := ku i (fun _ => b) _ a e h1 k
  have c1 := a4 (fun a => a.queue.length); have c2 := a4 (fun a => sumNatList a.queue); rw [s1] at h3; rw [s2] at h4; (try dsimp only at c1 c2)
  exact ⟨by (try dsimp only); rw [a2]; exact h1, fun x m => (a3 x m).elim (fun q => by rw [q]; exact g) fun q => h2 x q.1, by (try dsimp only); rw [s1]; omega, by (try dsimp only); rw [s2]; omega⟩
theorem sv (s : QfqState) (h : ValidQfq s) (v : Nat) (j : Bool) (a : QfqAgg) (m : a ∈ s.aggs) : ValidQfq (serveAgg s v j a) := by
  have g := h.2.1 a m; have e := mf _ h.1 a m; unfold serveAgg; split
  · exact h
  · rename_i p q z; rw [z] at g; obtain ⟨g1, g2, g3, g4, g5, g6⟩ := g; have g6 := g6 (by simp); have p1 := g5 p (by simp)
    have g5 : ∀ p ∈ q, 1 ≤ p ∧ p ≤ a.budgetMax := fun p m => g5 p (List.mem_cons_of_mem _ m)
    (try dsimp only); split
    · exact up s h _ a _ e (by rfl) (by exact ⟨g1, g2, by (try dsimp only); omega, g4, g5, fun _ => g6⟩) _ _ _ _ _ _ (by rw [z]; simp only [List.length_cons]; omega) (by rw [z]; simp only [sumNatList]; omega)
    · exact up s h _ a _ e (by rfl) (by exact ⟨g1, g2, by (try dsimp only); omega, Nat.le_add_right _ _, g5, fun _ => rfl⟩) _ _ _ _ _ _ (by rw [z]; simp only [List.length_cons]; omega) (by rw [z]; simp only [sumNatList]; omega)
theorem sa (l : List Nat) (x : Nat) : sumNatList (l ++ [x]) = sumNatList l + x := by
  induction l with
  | nil => simp [sumNatList]
  | cons a t ih => simp only [List.cons_append, sumNatList, ih]; omega
theorem step_ok (s : QfqState) (o : QfqOp) (h : ValidQfq s) : ValidQfq (stepQfq s o) := by
  have ⟨h1, h2, h3, h4⟩ := h
  cases o with
  | addAgg i g b =>
    simp only [stepQfq]; split
    · exact h
    · rename_i z; split
      · exact h
      · rename_i e; refine ⟨by (try dsimp only); rw [List.map_append]; exact na _ _ h1 (gk _ _ e), fun x m => ?_, by (try dsimp only); rw [s1, ca, ← s1]; exact h3, by (try dsimp only); rw [s2, ca, ← s2]; exact h4⟩
        rcases List.mem_append.1 m with m | m
        · exact h2 x m
        · rw [List.mem_singleton.1 m]; exact ⟨Nat.lt_of_not_le z, Nat.le_max_left _ _, Nat.zero_le _, Nat.le_refl _, fun p k => (by cases k), fun k => absurd rfl k⟩
  | enqueue i p =>
    simp only [stepQfq]; split
    · exact h
    · rename_i z; have z : p ≠ 0 := by simpa using z
      split
      · exact h
      · rename_i a e; have m := (ku i id _ a e h1 rfl).1; have ⟨g1, g2, g3, g4, g5, g6⟩ := h2 a m.1; split
        · exact h
        · rename_i y; split
          · rename_i q; have q : a.queue = [] := by simpa using q
            exact up s h _ a _ e (by rfl) (by exact ⟨g1, g2, Nat.le_refl _, Nat.le_add_right _ _, fun x k => by rw [List.mem_singleton.1 k]; (try dsimp only); omega, fun _ => rfl⟩) _ _ _ _ _ _ (by rw [q]; simp only [List.length_cons, List.length_nil] <;> omega) (by rw [q]; simp only [sumNatList] <;> omega)
          · rename_i q; have q : a.queue ≠ [] := by simpa using q
            exact up s h _ a _ e (by rfl) (by exact ⟨g1, g2, g3, g4, fun x k => (List.mem_append.1 k).elim (g5 x) fun k => by rw [List.mem_singleton.1 k]; (try dsimp only); omega, fun _ => g6 q⟩) _ _ _ _ _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) (by simp only [sa]; omega)
  | dequeue =>
    simp only [stepQfq]; split
    · rename_i b e; exact sv s h _ _ b ((pk _ _).2 b e).2.1
    · split
      · exact h
      · split
        · exact h
        · rename_i b e; exact sv s h _ _ b ((pk _ _).2 b e).2.1
theorem ss' (s : QfqState) (v : Nat) (j : Bool) (a : QfqAgg) (h : s.sysV ≤ v) : (serveAgg s v j a).sysV ≥ s.sysV := by
  unfold serveAgg; split
  · exact Nat.le_refl _
  · (try dsimp only); omega
theorem cA (s : QfqState) (o : QfqOp) : (stepQfq s o).sysV ≥ s.sysV := by
  cases o with
  | addAgg i g b => simp only [stepQfq]; repeat' split
                    all_goals exact Nat.le_refl _
  | enqueue i p => simp only [stepQfq]; repeat' split
                   all_goals exact Nat.le_refl _
  | dequeue => simp only [stepQfq]; split
               · exact ss' _ _ _ _ (Nat.le_refl _)
               · rename_i e; split
                 · exact Nat.le_refl _
                 · rename_i v q; split
                   · exact Nat.le_refl _
                   · exact ss' _ _ _ _ (Nat.le_of_lt (nv s v e q))
theorem cB (s : QfqState) (b : QfqAgg) (e : pickEligibleMinFinish s.sysV s.aggs = some b) : b ∈ s.aggs ∧ b.queue ≠ [] ∧ b.vStart ≤ s.sysV ∧ ∀ a ∈ s.aggs, a.queue ≠ [] → a.vStart ≤ s.sysV → b.vFinish ≤ a.vFinish ∧ (b.vFinish = a.vFinish → b.aid ≤ a.aid) := by
  obtain ⟨p, q, r⟩ := (pk _ _).2 b e; refine ⟨q, p.1, p.2, fun a m u v => ?_⟩; have := r a m ⟨u, v⟩; unfold le' at this; omega
theorem cC (s : QfqState) (a : ∃ a ∈ s.aggs, a.queue ≠ []) (e : pickEligibleMinFinish s.sysV s.aggs = none) : (stepQfq s .dequeue).sysV > s.sysV ∧ (stepQfq s .dequeue).vTimeJumps = s.vTimeJumps + 1 ∧ (stepQfq s .dequeue).totalDequeued = s.totalDequeued + 1 := by
  obtain ⟨a, m, q⟩ := a; simp only [stepQfq, e]; split
  · rename_i z; exact absurd (((mi _ _).1 z).2 a m) q
  · rename_i v z; have n := nv s v e z; split
    · rename_i y; rcases (mi _ _).2 v z with k | ⟨x, m, k, r⟩
      · cases k
      · exact absurd ⟨k, Nat.le_of_eq r⟩ ((pk _ _).1 y x m)
    · rename_i b y; have B := ((pk _ _).2 b y).1.1; unfold serveAgg; split
      · rename_i k; exact absurd k B
      · exact ⟨by (try dsimp only); omega, by simp, rfl⟩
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
--nohint El
--nohint le
--nohint lt3
--nohint el
--nohint pa
--nohint mi
--nohint pk
--nohint nv
--nohint G
--nohint up
--nohint sv
--nohint sa
--nohint ss
--nohint cA
--nohint cB
--nohint cC



theorem run_ok (ops : List QfqOp) : ∀ s, ValidQfq s → ValidQfq (runQfq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidQfq (initQfq ) := by
  first | (simp [ValidQfq, initQfq, qfqMaxGroups, NoDupNat, slotWidth, findAgg, modAgg, sumNatList, sumAggLens, sumAggBytes, betterEligible, pickEligibleAux, pickEligibleMinFinish, minActiveStartAux, serveAgg, findAgg_mem, findAgg_none, findAgg_isNone, modAgg_mem, modAgg_same, modAgg_other, sumAggLens_modAgg, sumAggBytes_modAgg, sumAggLens_findAgg_le, sumAggBytes_findAgg_le, modAgg_length, sumNatList_append, sumAggLens_append, sumAggBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findAgg_gs, findAgg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumNatList_app_add, sumAggLens_app_add, sumAggBytes_app_add, NoDupNat_aid_ap_id, NoDupNat_aid_modAgg_id, sumAggLens_findAgg_fle, sumAggBytes_findAgg_fle, modAgg_yw, modAgg_findAgg_fs, modAgg_findAgg_fo, modAgg_NoDupNat_yk, findAgg_pk, pickEligibleAux_pk, pickEligibleMinFinish_pk]; done) | grind [ValidQfq, initQfq, qfqMaxGroups, NoDupNat, slotWidth, findAgg, modAgg, sumNatList, sumAggLens, sumAggBytes, betterEligible, pickEligibleAux, pickEligibleMinFinish, minActiveStartAux, serveAgg, findAgg_mem, findAgg_none, findAgg_isNone, modAgg_mem, modAgg_same, modAgg_other, sumAggLens_modAgg, sumAggBytes_modAgg, sumAggLens_findAgg_le, sumAggBytes_findAgg_le, modAgg_length, sumNatList_append, sumAggLens_append, sumAggBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findAgg_gs, findAgg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumNatList_app_add, sumAggLens_app_add, sumAggBytes_app_add, NoDupNat_aid_ap_id, NoDupNat_aid_modAgg_id, sumAggLens_findAgg_fle, sumAggBytes_findAgg_fle, modAgg_yw, modAgg_findAgg_fs, modAgg_findAgg_fo, modAgg_NoDupNat_yk, findAgg_pk, pickEligibleAux_pk, pickEligibleMinFinish_pk] | (simp [ValidQfq, initQfq, qfqMaxGroups, NoDupNat, slotWidth, findAgg, modAgg, sumNatList, sumAggLens, sumAggBytes, betterEligible, pickEligibleAux, pickEligibleMinFinish, minActiveStartAux, serveAgg, findAgg_mem, findAgg_none, findAgg_isNone, modAgg_mem, modAgg_same, modAgg_other, sumAggLens_modAgg, sumAggBytes_modAgg, sumAggLens_findAgg_le, sumAggBytes_findAgg_le, modAgg_length, sumNatList_append, sumAggLens_append, sumAggBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findAgg_gs, findAgg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumNatList_app_add, sumAggLens_app_add, sumAggBytes_app_add, NoDupNat_aid_ap_id, NoDupNat_aid_modAgg_id, sumAggLens_findAgg_fle, sumAggBytes_findAgg_fle, modAgg_yw, modAgg_findAgg_fs, modAgg_findAgg_fo, modAgg_NoDupNat_yk, findAgg_pk, pickEligibleAux_pk, pickEligibleMinFinish_pk]; omega)
theorem reach_ok  (ops : List QfqOp) : ValidQfq (runQfq (initQfq ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runQfq (initQfq ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidQfq, initQfq, qfqMaxGroups, NoDupNat, slotWidth, findAgg, modAgg, sumNatList, sumAggLens, sumAggBytes, betterEligible, pickEligibleAux, pickEligibleMinFinish, minActiveStartAux, serveAgg, findAgg_mem, findAgg_none, findAgg_isNone, modAgg_mem, modAgg_same, modAgg_other, sumAggLens_modAgg, sumAggBytes_modAgg, sumAggLens_findAgg_le, sumAggBytes_findAgg_le, modAgg_length, sumNatList_append, sumAggLens_append, sumAggBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findAgg_gs, findAgg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumNatList_app_add, sumAggLens_app_add, sumAggBytes_app_add, NoDupNat_aid_ap_id, NoDupNat_aid_modAgg_id, sumAggLens_findAgg_fle, sumAggBytes_findAgg_fle, modAgg_yw, modAgg_findAgg_fs, modAgg_findAgg_fo, modAgg_NoDupNat_yk, findAgg_pk, pickEligibleAux_pk, pickEligibleMinFinish_pk]; done) | grind [ValidQfq, initQfq, qfqMaxGroups, NoDupNat, slotWidth, findAgg, modAgg, sumNatList, sumAggLens, sumAggBytes, betterEligible, pickEligibleAux, pickEligibleMinFinish, minActiveStartAux, serveAgg, findAgg_mem, findAgg_none, findAgg_isNone, modAgg_mem, modAgg_same, modAgg_other, sumAggLens_modAgg, sumAggBytes_modAgg, sumAggLens_findAgg_le, sumAggBytes_findAgg_le, modAgg_length, sumNatList_append, sumAggLens_append, sumAggBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findAgg_gs, findAgg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumNatList_app_add, sumAggLens_app_add, sumAggBytes_app_add, NoDupNat_aid_ap_id, NoDupNat_aid_modAgg_id, sumAggLens_findAgg_fle, sumAggBytes_findAgg_fle, modAgg_yw, modAgg_findAgg_fs, modAgg_findAgg_fo, modAgg_NoDupNat_yk, findAgg_pk, pickEligibleAux_pk, pickEligibleMinFinish_pk] | (simp [ValidQfq, initQfq, qfqMaxGroups, NoDupNat, slotWidth, findAgg, modAgg, sumNatList, sumAggLens, sumAggBytes, betterEligible, pickEligibleAux, pickEligibleMinFinish, minActiveStartAux, serveAgg, findAgg_mem, findAgg_none, findAgg_isNone, modAgg_mem, modAgg_same, modAgg_other, sumAggLens_modAgg, sumAggBytes_modAgg, sumAggLens_findAgg_le, sumAggBytes_findAgg_le, modAgg_length, sumNatList_append, sumAggLens_append, sumAggBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findAgg_gs, findAgg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumNatList_app_add, sumAggLens_app_add, sumAggBytes_app_add, NoDupNat_aid_ap_id, NoDupNat_aid_modAgg_id, sumAggLens_findAgg_fle, sumAggBytes_findAgg_fle, modAgg_yw, modAgg_findAgg_fs, modAgg_findAgg_fo, modAgg_NoDupNat_yk, findAgg_pk, pickEligibleAux_pk, pickEligibleMinFinish_pk]; omega))
  · exact cA _ _
  · grind [ValidQfq, stepQfq, qfqMaxGroups, NoDupNat, slotWidth, findAgg, modAgg, sumNatList, sumAggLens, sumAggBytes, betterEligible, pickEligibleAux, pickEligibleMinFinish, minActiveStartAux, serveAgg, findAgg_mem, findAgg_none, findAgg_isNone, modAgg_mem, modAgg_same, modAgg_other, sumAggLens_modAgg, sumAggBytes_modAgg, sumAggLens_findAgg_le, sumAggBytes_findAgg_le, modAgg_length, sumNatList_append, sumAggLens_append, sumAggBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findAgg_gs, findAgg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumNatList_app_add, sumAggLens_app_add, sumAggBytes_app_add, NoDupNat_aid_ap_id, NoDupNat_aid_modAgg_id, sumAggLens_findAgg_fle, sumAggBytes_findAgg_fle, modAgg_yw, modAgg_findAgg_fs, modAgg_findAgg_fo, modAgg_NoDupNat_yk, findAgg_pk, pickEligibleAux_pk, pickEligibleMinFinish_pk]
  · rename_i h e q; exact (cB _ _ e).2.1 q
  · rename_i h e; exact (cB _ _ e).2.2.1
  · rename_i h e a m u v; exact ((cB _ _ e).2.2.2 a m u v).1
  · rename_i h e a m u v w; exact ((cB _ _ e).2.2.2 a m u v).2 w
  · rename_i h a e; exact (cC _ a e).1
  · rename_i h a e; exact (cC _ a e).2.1
  · rename_i h a e; exact (cC _ a e).2.2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
