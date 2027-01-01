/-
  AutoPrize (autoprize.org), problem linux-mm-balloon-compaction-page-conservation-migrate-safety
  Accepted 2026-12-31, proof id 60102, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findBalloonPage_mem (k : Nat) (l : List BalloonPage) (e : BalloonPage) (h : findBalloonPage k l = some e) : e ∈ l ∧ e.pfn = k := by
  induction l <;> first | grind [findBalloonPage] | grind (splits := 20) [findBalloonPage, Option.isSome]
theorem findBalloonPage_none (k : Nat) (l : List BalloonPage) (h : findBalloonPage k l = none) : ∀ e ∈ l, e.pfn ≠ k := by
  induction l <;> first | grind [findBalloonPage] | grind (splits := 20) [findBalloonPage, Option.isSome]
theorem findBalloonPage_isNone (k : Nat) (l : List BalloonPage) (h : (findBalloonPage k l).isSome = false) : findBalloonPage k l = none := by
  induction l <;> first | grind [findBalloonPage, Option.isSome] | grind (splits := 20) [findBalloonPage, Option.isSome, Option.isSome]
theorem findBalloonPage_uniq (l : List BalloonPage) (e : BalloonPage) (hn : NoDupPfn l) (h : e ∈ l) : findBalloonPage e.pfn l = some e := by
  induction l <;> first | grind [findBalloonPage, NoDupPfn] | grind (splits := 20) [findBalloonPage, NoDupPfn, Option.isSome]
theorem updBalloonPage_mem (k : Nat) (fn : BalloonPage → BalloonPage) (l : List BalloonPage) (x : BalloonPage) (h : x ∈ updBalloonPage k fn l) : x ∈ l ∨ ∃ e, findBalloonPage k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findBalloonPage, updBalloonPage] | grind (splits := 20) [findBalloonPage, updBalloonPage, Option.isSome]
theorem updBalloonPage_same (k : Nat) (fn : BalloonPage → BalloonPage) (l : List BalloonPage) (hf : ∀ e, (fn e).pfn = e.pfn) : findBalloonPage k (updBalloonPage k fn l) = (findBalloonPage k l).map fn := by
  induction l <;> first | grind [findBalloonPage, updBalloonPage] | grind (splits := 20) [findBalloonPage, updBalloonPage, Option.isSome]
theorem updBalloonPage_other (k j : Nat) (fn : BalloonPage → BalloonPage) (l : List BalloonPage) (hf : ∀ e, (fn e).pfn = e.pfn) (h : j ≠ k) : findBalloonPage j (updBalloonPage k fn l) = findBalloonPage j l := by
  induction l <;> first | grind [findBalloonPage, updBalloonPage] | grind (splits := 20) [findBalloonPage, updBalloonPage, Option.isSome]
theorem updBalloonPage_memk (k : Nat) (fn : BalloonPage → BalloonPage) (l : List BalloonPage) (x : BalloonPage) (hf : ∀ e, (fn e).pfn = e.pfn) (hn : NoDupPfn l) (h : x ∈ updBalloonPage k fn l) : (x ∈ l ∧ x.pfn ≠ k) ∨ ∃ e, findBalloonPage k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findBalloonPage, updBalloonPage, NoDupPfn, updBalloonPage_mem, findBalloonPage_mem] | grind (splits := 20) [findBalloonPage, updBalloonPage, NoDupPfn, updBalloonPage_mem, findBalloonPage_mem, Option.isSome]
theorem countIsolated_updBalloonPage (k : Nat) (fn : BalloonPage → BalloonPage) (l : List BalloonPage) (e : BalloonPage) (h : findBalloonPage k l = some e) : countIsolated (updBalloonPage k fn l) + ((if e.isolated then 1 else 0)) = countIsolated l + ((if (fn e).isolated then 1 else 0)) := by
  induction l <;> first | grind [findBalloonPage, updBalloonPage, countIsolated] | grind (splits := 20) [findBalloonPage, updBalloonPage, countIsolated, Option.isSome]
theorem countIsolated_findBalloonPage_le (k : Nat) (l : List BalloonPage) (e : BalloonPage) (h : findBalloonPage k l = some e) : ((if e.isolated then 1 else 0)) ≤ countIsolated l := by
  induction l <;> first | grind [findBalloonPage, countIsolated] | grind (splits := 20) [findBalloonPage, countIsolated, Option.isSome]
theorem countIsolated_removeBalloonPage (k : Nat) (l : List BalloonPage) (e : BalloonPage) (h : findBalloonPage k l = some e) : countIsolated (removeBalloonPage k l) + ((if e.isolated then 1 else 0)) = countIsolated l := by
  induction l <;> first | grind [findBalloonPage, removeBalloonPage, countIsolated] | grind (splits := 20) [findBalloonPage, removeBalloonPage, countIsolated, Option.isSome]
theorem removeBalloonPage_len (k : Nat) (l : List BalloonPage) (e : BalloonPage) (h : findBalloonPage k l = some e) : (removeBalloonPage k l).length + 1 = l.length := by
  induction l <;> first | grind [findBalloonPage, removeBalloonPage] | grind (splits := 20) [findBalloonPage, removeBalloonPage, Option.isSome]
theorem updBalloonPage_length (k : Nat) (fn : BalloonPage → BalloonPage) (l : List BalloonPage) : (updBalloonPage k fn l).length = l.length := by
  induction l <;> first | grind [updBalloonPage] | grind (splits := 20) [updBalloonPage, Option.isSome]
theorem NoDupPfn_updBalloonPage (k : Nat) (fn : BalloonPage → BalloonPage) (l : List BalloonPage) (hf : ∀ e, (fn e).pfn = e.pfn) (h : NoDupPfn l) : NoDupPfn (updBalloonPage k fn l) := by
  induction l <;> first | grind [updBalloonPage, NoDupPfn, findBalloonPage_mem, updBalloonPage_mem] | grind (splits := 20) [updBalloonPage, NoDupPfn, findBalloonPage_mem, updBalloonPage_mem, Option.isSome]
theorem removeBalloonPage_mem (k : Nat) (l : List BalloonPage) (x : BalloonPage) (h : x ∈ removeBalloonPage k l) : x ∈ l := by
  induction l <;> first | grind [removeBalloonPage] | grind (splits := 20) [removeBalloonPage, Option.isSome]
theorem NoDupPfn_removeBalloonPage (k : Nat) (l : List BalloonPage) (h : NoDupPfn l) : NoDupPfn (removeBalloonPage k l) := by
  induction l <;> first | grind [removeBalloonPage, NoDupPfn, removeBalloonPage_mem] | grind (splits := 20) [removeBalloonPage, NoDupPfn, removeBalloonPage_mem, Option.isSome]
theorem removeBalloonPage_ne (k : Nat) (l : List BalloonPage) (x : BalloonPage) (hn : NoDupPfn l) (h : x ∈ removeBalloonPage k l) : x.pfn ≠ k := by
  induction l <;> first | grind [removeBalloonPage, NoDupPfn, removeBalloonPage_mem] | grind (splits := 20) [removeBalloonPage, NoDupPfn, removeBalloonPage_mem, Option.isSome]
theorem countIsolated_append (l m : List BalloonPage) : countIsolated (l ++ m) = countIsolated l + countIsolated m := by
  induction l <;> first | grind [countIsolated] | grind (splits := 20) [countIsolated, Option.isSome]
theorem NoDupPfn_append (l : List BalloonPage) (a : BalloonPage) (h : NoDupPfn l) (h2 : ∀ x ∈ l, x.pfn ≠ a.pfn) : NoDupPfn (l ++ [a]) := by
  induction l <;> first | grind [NoDupPfn] | grind (splits := 20) [NoDupPfn, Option.isSome]
theorem NoDupPfn_cat_pfn (l m : List BalloonPage) : NoDupPfn (l ++ m) ↔ NoDupPfn l ∧ NoDupPfn m ∧ ∀ x ∈ l, ∀ y ∈ m, x.pfn ≠ y.pfn := by
  induction l <;> first | grind [NoDupPfn] | grind (splits := 20) [NoDupPfn, Option.isSome]
theorem findBalloonPage_gs (pfn : Nat) (l : List BalloonPage) (x : BalloonPage) (h : findBalloonPage pfn l = some x) : x ∈ l ∧ (x.pfn == pfn) := by
  induction l <;> first | grind [findBalloonPage] | grind (splits := 20) [findBalloonPage, Option.isSome]
theorem findBalloonPage_gn (pfn : Nat) (l : List BalloonPage) (h : findBalloonPage pfn l = none) : ∀ x ∈ l, ¬(x.pfn == pfn) := by
  induction l <;> first | grind [findBalloonPage] | grind (splits := 20) [findBalloonPage, Option.isSome]
theorem removeBalloonPage_gm (pfn : Nat) (l : List BalloonPage) (x : BalloonPage) (h : x ∈ removeBalloonPage pfn l) : x ∈ l := by
  induction l <;> first | grind [removeBalloonPage] | grind (splits := 20) [removeBalloonPage, Option.isSome]
theorem removeBalloonPage_gk (pfn : Nat) (l : List BalloonPage) (x : BalloonPage) (h : x ∈ l) (hc : ¬(x.pfn == pfn)) : x ∈ removeBalloonPage pfn l := by
  induction l <;> first | grind [removeBalloonPage] | grind (splits := 20) [removeBalloonPage, Option.isSome]
theorem removeBalloonPage_findBalloonPage_gl (pfn : Nat) (l : List BalloonPage) (h : (findBalloonPage pfn l).isSome = true) : (removeBalloonPage pfn l).length + 1 = l.length := by
  induction l <;> first | grind [removeBalloonPage, findBalloonPage, Option.isSome] | grind (splits := 20) [removeBalloonPage, findBalloonPage, Option.isSome, Option.isSome]
theorem countIsolated_app_add  (l m : List BalloonPage) : countIsolated  (l ++ m) = countIsolated  l + countIsolated  m := by
  induction l <;> first | grind [countIsolated] | grind (splits := 20) [countIsolated, Option.isSome]
theorem removeBalloonPage_idn (k : Nat) (l : List BalloonPage) (h : ∀ e ∈ l, e.pfn ≠ k) : removeBalloonPage k l = l := by
  induction l <;> first | grind [removeBalloonPage] | grind (splits := 20) [removeBalloonPage, Option.isSome]
theorem removeBalloonPage_findBalloonPage_l (k : Nat) (l : List BalloonPage) (e : BalloonPage) (h : NoDupPfn l) (h2 : findBalloonPage k l = some e) : (removeBalloonPage k l).length + 1 = l.length := by
  induction l <;> first | grind [NoDupPfn, removeBalloonPage, findBalloonPage, removeBalloonPage_idn] | grind (splits := 20) [NoDupPfn, removeBalloonPage, findBalloonPage, removeBalloonPage_idn, Option.isSome]
theorem NoDupPfn_n_hh (l : List BalloonPage) : (NoDupPfn l) ↔ (l.map (·.pfn)).Nodup := by
  induction l with
  | nil => simp [NoDupPfn]
  | cons a0 t ih => simp only [NoDupPfn, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupPfn_ap_id (a : BalloonPage) (l : List BalloonPage) (h : NoDupPfn l) (h2 : ∀ x ∈ l, x.pfn ≠ a.pfn) : NoDupPfn (l ++ [a]) := by
  rw [NoDupPfn_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updBalloonPage_pfn_s_hh (pfn : Nat) (fn : BalloonPage → BalloonPage) (l : List BalloonPage) (hf_fn : ∀ x, (fn x).pfn = x.pfn) : ((updBalloonPage pfn fn l).map (·.pfn)).Sublist (l.map (·.pfn)) := by
  induction l with
  | nil => simp [updBalloonPage]
  | cons a0 t ih =>
    simp only [updBalloonPage, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupPfn_updBalloonPage_id (pfn : Nat) (fn : BalloonPage → BalloonPage) (l : List BalloonPage) (hf_fn : ∀ x, (fn x).pfn = x.pfn) (h : NoDupPfn l) : NoDupPfn (updBalloonPage pfn fn l) := by
  rw [NoDupPfn_n_hh] at h ⊢; exact h.sublist (updBalloonPage_pfn_s_hh pfn fn l hf_fn)
theorem removeBalloonPage_pfn_s_hh (pfn : Nat) (l : List BalloonPage) : ((removeBalloonPage pfn l).map (·.pfn)).Sublist (l.map (·.pfn)) := by
  induction l with
  | nil => simp [removeBalloonPage]
  | cons a0 t ih =>
    simp only [removeBalloonPage, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupPfn_removeBalloonPage_id (pfn : Nat) (l : List BalloonPage) (h : NoDupPfn l) : NoDupPfn (removeBalloonPage pfn l) := by
  rw [NoDupPfn_n_hh] at h ⊢; exact h.sublist (removeBalloonPage_pfn_s_hh pfn l)
theorem countIsolated_findBalloonPage_fle  (k0 : Nat) (l0 : List BalloonPage) (e0 : BalloonPage) (h : findBalloonPage k0 l0 = some e0) : (if e0.isolated then 1 else 0) ≤ countIsolated l0 := by
  induction l0 with
  | nil => simp [findBalloonPage] at h
  | cons a0 t0 ih =>
    simp only [findBalloonPage] at h; split at h
    · cases h; simp only [countIsolated]; omega
    · have := ih h; simp only [countIsolated]; omega
theorem countIsolated_removeBalloonPage_frm  (k0 : Nat) (l0 : List BalloonPage) (e0 : BalloonPage) (h : findBalloonPage k0 l0 = some e0) : countIsolated (removeBalloonPage k0 l0) + (if e0.isolated then 1 else 0) = countIsolated l0 := by
  induction l0 with
  | nil => simp [findBalloonPage] at h
  | cons a0 t0 ih =>
    simp only [findBalloonPage] at h; simp only [removeBalloonPage]; split at h
    · rename_i c; cases h; simp only [c, if_true, countIsolated]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, countIsolated]; omega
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
theorem NoDupPfn_BalloonPage_pfn_uq_hh (l : List BalloonPage) (hn : NoDupPfn l) (x y : BalloonPage) (hx : x ∈ l) (hy : y ∈ l) (e : x.pfn = y.pfn) : x = y := by
  rw [NoDupPfn_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updBalloonPage_yw (pfn0 : Nat) (fn0 : BalloonPage → BalloonPage) (l : List BalloonPage) (x : BalloonPage) (h : x ∈ updBalloonPage pfn0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.pfn = pfn0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updBalloonPage] at h
  | cons a0 t ih => simp only [updBalloonPage] at h; grind
theorem updBalloonPage_yz_hh (pfn0 : Nat) (fn0 : BalloonPage → BalloonPage) (l : List BalloonPage) (h : ∀ y ∈ l, y.pfn ≠ pfn0) : updBalloonPage pfn0 fn0 l = l := by
  induction l with
  | nil => simp [updBalloonPage]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updBalloonPage, *]
theorem updBalloonPage_pfn_yk_hh (pfn0 : Nat) (fn0 : BalloonPage → BalloonPage) (l : List BalloonPage) (hf : ∀ y, (fn0 y).pfn = y.pfn) (hn : (l.map (·.pfn)).Nodup) (x : BalloonPage) (h : x ∈ updBalloonPage pfn0 fn0 l) : (x ∈ l ∧ x.pfn ≠ pfn0) ∨ ∃ y ∈ l, y.pfn = pfn0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updBalloonPage] at h
  | cons a0 t ih => have hz := updBalloonPage_yz_hh pfn0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updBalloonPage] at h; grind
theorem countIsolated_updBalloonPage_ym_hh  (pfn0 : Nat) (fn0 : BalloonPage → BalloonPage) (l : List BalloonPage) (e : BalloonPage) (hn : (l.map (·.pfn)).Nodup) (hm : e ∈ l) (hk : e.pfn = pfn0) : countIsolated  (updBalloonPage pfn0 fn0 l) + countIsolated  [e] = countIsolated  l + countIsolated  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updBalloonPage_yz_hh pfn0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updBalloonPage, countIsolated, w, hk]; try omega
    · have := i g; have c : ¬ (a0.pfn = pfn0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updBalloonPage, countIsolated, c] at *; omega
theorem countIsolated_updBalloonPage_NoDupPfn_yp_hh  (pfn0 : Nat) (fn0 : BalloonPage → BalloonPage) (l : List BalloonPage) (e : BalloonPage) (hn : NoDupPfn l) (hm : e ∈ l) (hk : e.pfn = pfn0) : countIsolated  (updBalloonPage pfn0 fn0 l) + countIsolated  [e] = countIsolated  l + countIsolated  [fn0 e] := by
  rw [NoDupPfn_n_hh] at hn; exact countIsolated_updBalloonPage_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countIsolated_updBalloonPage_NoDupPfn_yp_hh => countIsolated  (updBalloonPage pfn0 fn0 l), e ∈ l
theorem updBalloonPage_findBalloonPage_fs (pfn0 : Nat) (fn0 : BalloonPage → BalloonPage) (l : List BalloonPage) (hf : ∀ y, (fn0 y).pfn = y.pfn) : findBalloonPage pfn0 (updBalloonPage pfn0 fn0 l) = (findBalloonPage pfn0 l).map fn0 := by
  induction l with
  | nil => simp [updBalloonPage, findBalloonPage]
  | cons a0 t ih => by_cases c : a0.pfn = pfn0 <;> simp [updBalloonPage, findBalloonPage, c, hf, ih]
theorem updBalloonPage_findBalloonPage_fo (pfn0 : Nat) (fn0 : BalloonPage → BalloonPage) (l : List BalloonPage) (j : Nat) (hf : ∀ y, (fn0 y).pfn = y.pfn) (hj : j ≠ pfn0) : findBalloonPage j (updBalloonPage pfn0 fn0 l) = findBalloonPage j l := by
  induction l with
  | nil => simp [updBalloonPage, findBalloonPage]
  | cons a0 t ih => by_cases c : a0.pfn = pfn0 <;> by_cases c2 : a0.pfn = j <;> first | (simp [updBalloonPage, findBalloonPage, c, c2, hf, ih]; done) | (simp [updBalloonPage, findBalloonPage, c, c2, hf, ih] <;> simp_all; done) | grind [updBalloonPage, findBalloonPage]
theorem updBalloonPage_NoDupPfn_yi_hh (pfn0 : Nat) (fn0 : BalloonPage → BalloonPage) (l : List BalloonPage) (y : BalloonPage) (hn : NoDupPfn l) (h : y ∈ l) : (y ∈ updBalloonPage pfn0 fn0 l ∧ y.pfn ≠ pfn0) ∨ (fn0 y ∈ updBalloonPage pfn0 fn0 l ∧ y.pfn = pfn0) := by
  rw [NoDupPfn_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updBalloonPage_yz_hh pfn0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.pfn = pfn0
      · exact Or.inr ⟨by simp [updBalloonPage, c], c⟩
      · exact Or.inl ⟨by simp [updBalloonPage, c], c⟩
    · by_cases c : a0.pfn = pfn0
      · have e : y.pfn ≠ pfn0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updBalloonPage, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updBalloonPage, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updBalloonPage, c, q.1], q.2⟩
grind_pattern updBalloonPage_NoDupPfn_yi_hh => updBalloonPage pfn0 fn0 l, y ∈ l
theorem updBalloonPage_NoDupPfn_ye_hh (pfn0 : Nat) (fn0 : BalloonPage → BalloonPage) (l : List BalloonPage) (e x : BalloonPage) (hf : ∀ y, (fn0 y).pfn = y.pfn) (hn : NoDupPfn l) (hm : e ∈ l) (hk : e.pfn = pfn0) (h : x ∈ updBalloonPage pfn0 fn0 l) : (x ∈ l ∧ x.pfn ≠ pfn0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupPfn_n_hh] at q
  rcases updBalloonPage_pfn_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupPfn_BalloonPage_pfn_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updBalloonPage_NoDupPfn_ye_hh => x ∈ updBalloonPage pfn0 fn0 l, e ∈ l
theorem updBalloonPage_NoDupPfn_yk (pfn0 : Nat) (fn0 : BalloonPage → BalloonPage) (l : List BalloonPage) (hf : ∀ y, (fn0 y).pfn = y.pfn) (hn : NoDupPfn l) (x : BalloonPage) (h : x ∈ updBalloonPage pfn0 fn0 l) : (x ∈ l ∧ x.pfn ≠ pfn0) ∨ ∃ y ∈ l, y.pfn = pfn0 ∧ x = fn0 y := by
  rw [NoDupPfn_n_hh] at hn; exact updBalloonPage_pfn_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findBalloonPage_pk_hh (pfn0 : Nat) (l : List BalloonPage) (e : BalloonPage) (h : findBalloonPage pfn0 l = some e) : e ∈ l ∧ (e.pfn == pfn0) := by
  induction l generalizing e with
  | nil => simp [findBalloonPage] at h
  | cons a0 t ih => first | grind [findBalloonPage] | (simp only [findBalloonPage] at h; (repeat' split at h) <;> grind)
grind_pattern findBalloonPage_pk_hh => findBalloonPage pfn0 l, some e
theorem findBalloonPage_pk (pfn0 : Nat) (l : List BalloonPage) (e : BalloonPage) (h : findBalloonPage pfn0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findBalloonPage] at h
  | cons a0 t ih => first | grind [findBalloonPage] | (simp only [findBalloonPage] at h; (repeat' split at h) <;> grind)
theorem countIsolated_ml_hh  (l : List BalloonPage) (e : BalloonPage) (h : e ∈ l) : countIsolated  [e] ≤ countIsolated  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countIsolated]; omega
                    · have := ih g; simp only [countIsolated] at *; omega
grind_pattern countIsolated_ml_hh => countIsolated  l, e ∈ l
theorem removeBalloonPage_rz_hh (pfn0 : Nat) (l : List BalloonPage) (h : ∀ y ∈ l, y.pfn ≠ pfn0) : removeBalloonPage pfn0 l = l := by
  induction l with
  | nil => simp [removeBalloonPage]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeBalloonPage, *]
theorem removeBalloonPage_rk_hh (pfn0 : Nat) (l : List BalloonPage) (hn : (l.map (·.pfn)).Nodup) (x : BalloonPage) : x ∈ removeBalloonPage pfn0 l ↔ x ∈ l ∧ x.pfn ≠ pfn0 := by
  induction l with
  | nil => simp [removeBalloonPage]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeBalloonPage_rz_hh pfn0 t; have hm : ∀ y ∈ t, y.pfn ≠ a0.pfn := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.pfn = pfn0
    · have w := hz (by rw [← c]; exact hm); simp [removeBalloonPage, c, w]; grind
    · simp [removeBalloonPage, c, i]; grind
theorem countIsolated_removeBalloonPage_rm_hh  (pfn0 : Nat) (l : List BalloonPage) (e : BalloonPage) (hn : (l.map (·.pfn)).Nodup) (hm : e ∈ l) (hk : e.pfn = pfn0) : countIsolated  (removeBalloonPage pfn0 l) + countIsolated  [e] = countIsolated  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeBalloonPage_rz_hh pfn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeBalloonPage, countIsolated, w, hk]; try omega
    · have := i g; have c : ¬ (a0.pfn = pfn0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeBalloonPage, countIsolated, c] at *; omega
theorem List_length_removeBalloonPage_rm_hh  (pfn0 : Nat) (l : List BalloonPage) (e : BalloonPage) (hn : (l.map (·.pfn)).Nodup) (hm : e ∈ l) (hk : e.pfn = pfn0) : List.length  (removeBalloonPage pfn0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeBalloonPage_rz_hh pfn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeBalloonPage, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.pfn = pfn0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeBalloonPage, List.length_cons, c] at *; omega
theorem removeBalloonPage_NoDupPfn_ri (pfn0 : Nat) (l : List BalloonPage) (hn : NoDupPfn l) (x : BalloonPage) (h : x ∈ removeBalloonPage pfn0 l) : x ∈ l ∧ x.pfn ≠ pfn0 := by
  rw [NoDupPfn_n_hh] at hn; exact (removeBalloonPage_rk_hh _ l hn x).1 h
theorem countIsolated_removeBalloonPage_NoDupPfn_rp_hh  (pfn0 : Nat) (l : List BalloonPage) (e : BalloonPage) (hn : NoDupPfn l) (hm : e ∈ l) (hk : e.pfn = pfn0) : countIsolated  (removeBalloonPage pfn0 l) + countIsolated  [e] = countIsolated  l := by
  rw [NoDupPfn_n_hh] at hn; exact countIsolated_removeBalloonPage_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countIsolated_removeBalloonPage_NoDupPfn_rp_hh => countIsolated  (removeBalloonPage pfn0 l), e ∈ l
theorem List_length_removeBalloonPage_NoDupPfn_rp_hh  (pfn0 : Nat) (l : List BalloonPage) (e : BalloonPage) (hn : NoDupPfn l) (hm : e ∈ l) (hk : e.pfn = pfn0) : List.length  (removeBalloonPage pfn0 l) + List.length  [e] = List.length  l := by
  rw [NoDupPfn_n_hh] at hn; exact List_length_removeBalloonPage_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeBalloonPage_NoDupPfn_rp_hh => List.length  (removeBalloonPage pfn0 l), e ∈ l
theorem countIsolated_removeBalloonPage_lx_hh  (pfn0 : Nat) (l : List BalloonPage) : countIsolated  (removeBalloonPage pfn0 l) ≤ countIsolated  l := by
  induction l with
  | nil => simp [removeBalloonPage, countIsolated]
  | cons a0 t ih => simp only [removeBalloonPage, countIsolated]; (repeat' split) <;> simp_all [countIsolated] <;> omega
grind_pattern countIsolated_removeBalloonPage_lx_hh => countIsolated  (removeBalloonPage pfn0 l)
theorem NoDupPfn_pw_hh (l : List BalloonPage) : NoDupPfn l ↔ l.Pairwise (fun uu vv => uu.pfn ≠ vv.pfn) := by
  induction l with
  | nil => simp [NoDupPfn]
  | cons a t ih => first | (simp only [NoDupPfn, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupPfn]
    | cons c u =>
      simp only [NoDupPfn] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupPfn_sl_hh (l m : List BalloonPage) (h : m.Sublist l) (h2 : NoDupPfn l) : NoDupPfn m := by
  rw [NoDupPfn_pw_hh] at *; exact h2.sublist h
theorem NoDupPfn_tail_sq (l : List BalloonPage) (h : NoDupPfn l) : NoDupPfn l.tail := NoDupPfn_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupPfn_dropLast_sq (l : List BalloonPage) (h : NoDupPfn l) : NoDupPfn l.dropLast := NoDupPfn_sl_hh _ _ (List.dropLast_sublist _) h
theorem removeBalloonPage_sb_hh (pfn0 : Nat) (l : List BalloonPage) : (removeBalloonPage pfn0 l).Sublist l := by
  induction l with
  | nil => simp [removeBalloonPage]
  | cons a0 t ih => simp only [removeBalloonPage]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | exact List.Sublist.refl _
theorem NoDupPfn_removeBalloonPage_sq (pfn0 : Nat) (l : List BalloonPage) (h : NoDupPfn l) : NoDupPfn (removeBalloonPage pfn0 l) := NoDupPfn_sl_hh _ _ (removeBalloonPage_sb_hh pfn0 l) h
--auto
theorem ci (l : List BalloonPage) : countIsolated l ≤ l.length := by
  induction l with
  | nil => simp [countIsolated]
  | cons a t ih => simp only [countIsolated, List.length_cons]; split <;> omega
theorem cj (k : Nat) (l : List BalloonPage) (p : BalloonPage) (h : findBalloonPage k l = some p) (hp : ¬ p.isolated = true) : countIsolated l + 1 ≤ l.length := by
  induction l with
  | nil => simp [findBalloonPage] at h
  | cons a t ih => simp only [findBalloonPage] at h; simp only [countIsolated, List.length_cons]; split at h
                   · cases h; have := ci t; rw [if_neg hp]; omega
                   · have := ih h; split <;> omega
theorem fz (k : Nat) (l : List BalloonPage) (h : findBalloonPage k l = none) : ∀ x ∈ l, x.pfn ≠ k := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [findBalloonPage] at h; split at h
                   · cases h
                   · rename_i c; intro x hx; rcases List.mem_cons.1 hx with g | g
                     · subst g; simpa using c
                     · exact ih h x g
theorem um (k n : Nat) (f : BalloonPage → BalloonPage) (hf : ∀ x, (f x).pfn = n) (l : List BalloonPage) (x : BalloonPage) (h : x ∈ updBalloonPage k f l) : x.pfn = n ∨ x ∈ l := by
  induction l with
  | nil => simp [updBalloonPage] at h
  | cons a t ih => simp only [updBalloonPage] at h; split at h
                   · rcases List.mem_cons.1 h with g | g
                     · subst g; exact Or.inl (hf a)
                     · simp [g]
                   · rcases List.mem_cons.1 h with g | g
                     · simp [g]
                     · rcases ih g with q | q <;> simp [q]
theorem un (k n : Nat) (f : BalloonPage → BalloonPage) (hf : ∀ x, (f x).pfn = n) (l : List BalloonPage) (hn : NoDupPfn l) (h : findBalloonPage n l = none) : NoDupPfn (updBalloonPage k f l) := by
  have z := fz _ _ h; clear h
  induction l with
  | nil => exact hn
  | cons a t ih => simp only [NoDupPfn] at hn; simp only [updBalloonPage]; split
                   · simp only [NoDupPfn, hf]; exact ⟨fun x hx e => z x (by simp [hx]) e.symm, hn.2⟩
                   · simp only [NoDupPfn]; refine ⟨fun x hx => ?_, ih hn.2 (fun x hx => z x (by simp [hx]))⟩; rcases um _ _ f hf _ _ hx with q | q
                     · rw [q]; exact z a (by simp)
                     · exact hn.1 x q
theorem fu (k n : Nat) (f : BalloonPage → BalloonPage) (hf : ∀ x, (f x).pfn = n) (l : List BalloonPage) (p : BalloonPage) (hn : NoDupPfn l) (h : findBalloonPage n l = none) (hk : findBalloonPage k l = some p) : findBalloonPage n (updBalloonPage k f l) = some (f p) ∧ findBalloonPage k (updBalloonPage k f l) = none := by
  have z := fz _ _ h; clear h
  induction l with
  | nil => simp [findBalloonPage] at hk
  | cons a t ih =>
    simp only [NoDupPfn] at hn; simp only [findBalloonPage] at hk; simp only [updBalloonPage]; split at hk
    · rename_i c; rw [if_pos c]; cases hk; simp at c; have q := z _ List.mem_cons_self; have q2 : ¬ n = k := fun e => q (by rw [c, e])
      simp only [findBalloonPage, hf]; simp [q2]
      have y : ∀ u : List BalloonPage, (∀ x ∈ u, x.pfn ≠ k) → findBalloonPage k u = none := by
        intro u; induction u with
        | nil => intro _; rfl
        | cons b v iv => intro w; have := w b (by simp); simp [findBalloonPage, this]; exact iv (fun x hx => w x (by simp [hx]))
      exact y t (fun x hx e => hn.1 x hx (by rw [c, e]))
    · rename_i c; rw [if_neg c]; have i := ih hn.2 hk (fun x hx => z x (by simp [hx])); have q := z a (by simp)
      simp only [findBalloonPage]; rw [if_neg (by simpa using q), if_neg c]; exact i
--nohint ci
--nohint cj
--nohint fz
--nohint um
--nohint un
--nohint fu

set_option maxHeartbeats 0 in
theorem step_ok (s : BalloonState) (op : BalloonOp) (h : ValidBalloon s) : ValidBalloon (stepBalloon s op) := by
  simp only [ValidBalloon] at h
  cases op <;> (try simp only [stepBalloon]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidBalloon]); (repeat' apply And.intro)))
  · omega
  · grind [findBalloonPage, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, findBalloonPage_gs, findBalloonPage_gn, findBalloonPage_pk]
  · grind [findBalloonPage, NoDupPfn, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, findBalloonPage_uniq, NoDupPfn_append, NoDupPfn_cat_pfn, findBalloonPage_gs, findBalloonPage_gn, NoDupPfn_ap_id, findBalloonPage_pk, NoDupPfn_tail_sq, NoDupPfn_dropLast_sq]
  · grind [findBalloonPage, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, findBalloonPage_gs, findBalloonPage_gn, findBalloonPage_pk]
  · grind [findBalloonPage, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, findBalloonPage_gs, findBalloonPage_gn, findBalloonPage_pk]
  · grind [findBalloonPage, countIsolated, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, countIsolated_findBalloonPage_le, countIsolated_append, findBalloonPage_gs, findBalloonPage_gn, countIsolated_app_add, countIsolated_findBalloonPage_fle, findBalloonPage_pk]
  · omega
  · omega
  · omega
  · omega
  · grind [findBalloonPage, removeBalloonPage, NoDupPfn, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, findBalloonPage_uniq, removeBalloonPage_len, removeBalloonPage_mem, NoDupPfn_removeBalloonPage, removeBalloonPage_ne, NoDupPfn_append, NoDupPfn_cat_pfn, findBalloonPage_gs, findBalloonPage_gn, removeBalloonPage_gm, removeBalloonPage_gk, removeBalloonPage_findBalloonPage_gl, removeBalloonPage_idn, removeBalloonPage_findBalloonPage_l, NoDupPfn_ap_id, NoDupPfn_removeBalloonPage_id, findBalloonPage_pk, removeBalloonPage_NoDupPfn_ri, NoDupPfn_tail_sq, NoDupPfn_dropLast_sq, NoDupPfn_removeBalloonPage_sq]
  · grind [findBalloonPage, removeBalloonPage, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, removeBalloonPage_len, removeBalloonPage_mem, findBalloonPage_gs, findBalloonPage_gn, removeBalloonPage_gm, removeBalloonPage_gk, removeBalloonPage_findBalloonPage_gl, removeBalloonPage_idn, findBalloonPage_pk]
  · grind [findBalloonPage, removeBalloonPage, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, removeBalloonPage_len, removeBalloonPage_mem, findBalloonPage_gs, findBalloonPage_gn, removeBalloonPage_gm, removeBalloonPage_gk, removeBalloonPage_findBalloonPage_gl, removeBalloonPage_idn, findBalloonPage_pk]
  · grind [findBalloonPage, removeBalloonPage, countIsolated, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, countIsolated_findBalloonPage_le, countIsolated_removeBalloonPage, removeBalloonPage_len, removeBalloonPage_mem, countIsolated_append, findBalloonPage_gs, findBalloonPage_gn, removeBalloonPage_gm, removeBalloonPage_gk, removeBalloonPage_findBalloonPage_gl, countIsolated_app_add, removeBalloonPage_idn, countIsolated_findBalloonPage_fle, countIsolated_removeBalloonPage_frm, findBalloonPage_pk]
  · have := cj _ _ _ (by assumption) (by assumption); have := h.2.2.2.1; have := h.2.2.2.2.1; omega
  · omega
  · omega
  · omega
  · grind [findBalloonPage, updBalloonPage, NoDupPfn, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, findBalloonPage_uniq, updBalloonPage_mem, updBalloonPage_same, updBalloonPage_other, updBalloonPage_memk, updBalloonPage_length, NoDupPfn_updBalloonPage, NoDupPfn_append, NoDupPfn_cat_pfn, findBalloonPage_gs, findBalloonPage_gn, NoDupPfn_ap_id, NoDupPfn_updBalloonPage_id, updBalloonPage_yw, updBalloonPage_findBalloonPage_fs, updBalloonPage_findBalloonPage_fo, updBalloonPage_NoDupPfn_yk, findBalloonPage_pk, NoDupPfn_tail_sq, NoDupPfn_dropLast_sq]
  · grind [findBalloonPage, updBalloonPage, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, updBalloonPage_mem, updBalloonPage_same, updBalloonPage_other, updBalloonPage_length, findBalloonPage_gs, findBalloonPage_gn, updBalloonPage_yw, updBalloonPage_findBalloonPage_fs, updBalloonPage_findBalloonPage_fo, findBalloonPage_pk]
  · grind [findBalloonPage, updBalloonPage, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, updBalloonPage_mem, updBalloonPage_same, updBalloonPage_other, updBalloonPage_length, findBalloonPage_gs, findBalloonPage_gn, updBalloonPage_yw, updBalloonPage_findBalloonPage_fs, updBalloonPage_findBalloonPage_fo, findBalloonPage_pk]
  · grind [findBalloonPage, updBalloonPage, countIsolated, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, updBalloonPage_mem, updBalloonPage_same, updBalloonPage_other, countIsolated_updBalloonPage, countIsolated_findBalloonPage_le, updBalloonPage_length, countIsolated_append, findBalloonPage_gs, findBalloonPage_gn, countIsolated_app_add, countIsolated_findBalloonPage_fle, updBalloonPage_yw, updBalloonPage_findBalloonPage_fs, updBalloonPage_findBalloonPage_fo, findBalloonPage_pk]
  · have := cj _ _ _ (by assumption) (by assumption); have := h.2.2.2.1; have := h.2.2.2.2.1; omega
  · omega
  · omega
  · omega
  · grind [findBalloonPage, updBalloonPage, NoDupPfn, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, findBalloonPage_uniq, updBalloonPage_mem, updBalloonPage_same, updBalloonPage_other, updBalloonPage_memk, updBalloonPage_length, NoDupPfn_updBalloonPage, NoDupPfn_append, NoDupPfn_cat_pfn, findBalloonPage_gs, findBalloonPage_gn, NoDupPfn_ap_id, NoDupPfn_updBalloonPage_id, updBalloonPage_yw, updBalloonPage_findBalloonPage_fs, updBalloonPage_findBalloonPage_fo, updBalloonPage_NoDupPfn_yk, findBalloonPage_pk, NoDupPfn_tail_sq, NoDupPfn_dropLast_sq]
  · grind [findBalloonPage, updBalloonPage, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, updBalloonPage_mem, updBalloonPage_same, updBalloonPage_other, updBalloonPage_length, findBalloonPage_gs, findBalloonPage_gn, updBalloonPage_yw, updBalloonPage_findBalloonPage_fs, updBalloonPage_findBalloonPage_fo, findBalloonPage_pk]
  · grind [findBalloonPage, updBalloonPage, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, updBalloonPage_mem, updBalloonPage_same, updBalloonPage_other, updBalloonPage_length, findBalloonPage_gs, findBalloonPage_gn, updBalloonPage_yw, updBalloonPage_findBalloonPage_fs, updBalloonPage_findBalloonPage_fo, findBalloonPage_pk]
  · grind [findBalloonPage, updBalloonPage, countIsolated, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, updBalloonPage_mem, updBalloonPage_same, updBalloonPage_other, countIsolated_updBalloonPage, countIsolated_findBalloonPage_le, updBalloonPage_length, countIsolated_append, findBalloonPage_gs, findBalloonPage_gn, countIsolated_app_add, countIsolated_findBalloonPage_fle, updBalloonPage_yw, updBalloonPage_findBalloonPage_fs, updBalloonPage_findBalloonPage_fo, findBalloonPage_pk]
  · omega
  · omega
  · omega
  · omega
  · rename_i o n _ _ _ _ c; simp at c; exact un _ n _ (fun _ => rfl) _ h.2.1 c.2
  · grind [findBalloonPage, updBalloonPage, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, updBalloonPage_mem, updBalloonPage_same, updBalloonPage_other, updBalloonPage_length, findBalloonPage_gs, findBalloonPage_gn, updBalloonPage_yw, updBalloonPage_findBalloonPage_fs, updBalloonPage_findBalloonPage_fo, findBalloonPage_pk]
  · grind [findBalloonPage, updBalloonPage, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, updBalloonPage_mem, updBalloonPage_same, updBalloonPage_other, updBalloonPage_length, findBalloonPage_gs, findBalloonPage_gn, updBalloonPage_yw, updBalloonPage_findBalloonPage_fs, updBalloonPage_findBalloonPage_fo, findBalloonPage_pk]
  · grind [findBalloonPage, updBalloonPage, countIsolated, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, updBalloonPage_mem, updBalloonPage_same, updBalloonPage_other, countIsolated_updBalloonPage, countIsolated_findBalloonPage_le, updBalloonPage_length, countIsolated_append, findBalloonPage_gs, findBalloonPage_gn, countIsolated_app_add, countIsolated_findBalloonPage_fle, updBalloonPage_yw, updBalloonPage_findBalloonPage_fs, updBalloonPage_findBalloonPage_fo, findBalloonPage_pk]
  · omega
  · omega
  · omega
theorem run_ok (ops : List BalloonOp) : ∀ s, ValidBalloon s → ValidBalloon (runBalloon s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidBalloon, initBalloon, findBalloonPage, updBalloonPage, removeBalloonPage, countIsolated, NoDupPfn, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, findBalloonPage_uniq, updBalloonPage_mem, updBalloonPage_same, updBalloonPage_other, updBalloonPage_memk, countIsolated_updBalloonPage, countIsolated_findBalloonPage_le, countIsolated_removeBalloonPage, removeBalloonPage_len, updBalloonPage_length, NoDupPfn_updBalloonPage, removeBalloonPage_mem, NoDupPfn_removeBalloonPage, removeBalloonPage_ne, countIsolated_append, NoDupPfn_append, NoDupPfn_cat_pfn, findBalloonPage_gs, findBalloonPage_gn, removeBalloonPage_gm, removeBalloonPage_gk, removeBalloonPage_findBalloonPage_gl, countIsolated_app_add, removeBalloonPage_idn, removeBalloonPage_findBalloonPage_l, NoDupPfn_ap_id, NoDupPfn_updBalloonPage_id, NoDupPfn_removeBalloonPage_id, countIsolated_findBalloonPage_fle, countIsolated_removeBalloonPage_frm, updBalloonPage_yw, updBalloonPage_findBalloonPage_fs, updBalloonPage_findBalloonPage_fo, updBalloonPage_NoDupPfn_yk, findBalloonPage_pk, removeBalloonPage_NoDupPfn_ri, NoDupPfn_tail_sq, NoDupPfn_dropLast_sq, NoDupPfn_removeBalloonPage_sq]; done) | grind [ValidBalloon, initBalloon, findBalloonPage, updBalloonPage, removeBalloonPage, countIsolated, NoDupPfn, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, findBalloonPage_uniq, updBalloonPage_mem, updBalloonPage_same, updBalloonPage_other, updBalloonPage_memk, countIsolated_updBalloonPage, countIsolated_findBalloonPage_le, countIsolated_removeBalloonPage, removeBalloonPage_len, updBalloonPage_length, NoDupPfn_updBalloonPage, removeBalloonPage_mem, NoDupPfn_removeBalloonPage, removeBalloonPage_ne, countIsolated_append, NoDupPfn_append, NoDupPfn_cat_pfn, findBalloonPage_gs, findBalloonPage_gn, removeBalloonPage_gm, removeBalloonPage_gk, removeBalloonPage_findBalloonPage_gl, countIsolated_app_add, removeBalloonPage_idn, removeBalloonPage_findBalloonPage_l, NoDupPfn_ap_id, NoDupPfn_updBalloonPage_id, NoDupPfn_removeBalloonPage_id, countIsolated_findBalloonPage_fle, countIsolated_removeBalloonPage_frm, updBalloonPage_yw, updBalloonPage_findBalloonPage_fs, updBalloonPage_findBalloonPage_fo, updBalloonPage_NoDupPfn_yk, findBalloonPage_pk, removeBalloonPage_NoDupPfn_ri, NoDupPfn_tail_sq, NoDupPfn_dropLast_sq, NoDupPfn_removeBalloonPage_sq] | (simp [ValidBalloon, initBalloon, findBalloonPage, updBalloonPage, removeBalloonPage, countIsolated, NoDupPfn, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, findBalloonPage_uniq, updBalloonPage_mem, updBalloonPage_same, updBalloonPage_other, updBalloonPage_memk, countIsolated_updBalloonPage, countIsolated_findBalloonPage_le, countIsolated_removeBalloonPage, removeBalloonPage_len, updBalloonPage_length, NoDupPfn_updBalloonPage, removeBalloonPage_mem, NoDupPfn_removeBalloonPage, removeBalloonPage_ne, countIsolated_append, NoDupPfn_append, NoDupPfn_cat_pfn, findBalloonPage_gs, findBalloonPage_gn, removeBalloonPage_gm, removeBalloonPage_gk, removeBalloonPage_findBalloonPage_gl, countIsolated_app_add, removeBalloonPage_idn, removeBalloonPage_findBalloonPage_l, NoDupPfn_ap_id, NoDupPfn_updBalloonPage_id, NoDupPfn_removeBalloonPage_id, countIsolated_findBalloonPage_fle, countIsolated_removeBalloonPage_frm, updBalloonPage_yw, updBalloonPage_findBalloonPage_fs, updBalloonPage_findBalloonPage_fo, updBalloonPage_NoDupPfn_yk, findBalloonPage_pk, removeBalloonPage_NoDupPfn_ri, NoDupPfn_tail_sq, NoDupPfn_dropLast_sq, NoDupPfn_removeBalloonPage_sq]; omega))
  · (simp_all [findBalloonPage, updBalloonPage, removeBalloonPage, countIsolated, initBalloon, stepBalloon, runBalloon, NoDupPfn, ValidBalloon, balloonWitnessTrace, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, findBalloonPage_uniq, updBalloonPage_mem, updBalloonPage_same, updBalloonPage_other, updBalloonPage_memk, countIsolated_updBalloonPage, countIsolated_findBalloonPage_le, countIsolated_removeBalloonPage, removeBalloonPage_len, updBalloonPage_length, NoDupPfn_updBalloonPage, removeBalloonPage_mem, NoDupPfn_removeBalloonPage, removeBalloonPage_ne, countIsolated_append, NoDupPfn_append, NoDupPfn_cat_pfn, findBalloonPage_gs, findBalloonPage_gn, removeBalloonPage_gm, removeBalloonPage_gk, removeBalloonPage_findBalloonPage_gl, countIsolated_app_add, removeBalloonPage_idn, removeBalloonPage_findBalloonPage_l, NoDupPfn_ap_id, NoDupPfn_updBalloonPage_id, NoDupPfn_removeBalloonPage_id, countIsolated_findBalloonPage_fle, countIsolated_removeBalloonPage_frm, updBalloonPage_yw, updBalloonPage_findBalloonPage_fs, updBalloonPage_findBalloonPage_fo, updBalloonPage_NoDupPfn_yk, findBalloonPage_pk, removeBalloonPage_NoDupPfn_ri, NoDupPfn_tail_sq, NoDupPfn_dropLast_sq, NoDupPfn_removeBalloonPage_sq]; done)
  · (simp_all [findBalloonPage, updBalloonPage, removeBalloonPage, countIsolated, initBalloon, stepBalloon, runBalloon, NoDupPfn, ValidBalloon, balloonWitnessTrace, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, findBalloonPage_uniq, updBalloonPage_mem, updBalloonPage_same, updBalloonPage_other, updBalloonPage_memk, countIsolated_updBalloonPage, countIsolated_findBalloonPage_le, countIsolated_removeBalloonPage, removeBalloonPage_len, updBalloonPage_length, NoDupPfn_updBalloonPage, removeBalloonPage_mem, NoDupPfn_removeBalloonPage, removeBalloonPage_ne, countIsolated_append, NoDupPfn_append, NoDupPfn_cat_pfn, findBalloonPage_gs, findBalloonPage_gn, removeBalloonPage_gm, removeBalloonPage_gk, removeBalloonPage_findBalloonPage_gl, countIsolated_app_add, removeBalloonPage_idn, removeBalloonPage_findBalloonPage_l, NoDupPfn_ap_id, NoDupPfn_updBalloonPage_id, NoDupPfn_removeBalloonPage_id, countIsolated_findBalloonPage_fle, countIsolated_removeBalloonPage_frm, updBalloonPage_yw, updBalloonPage_findBalloonPage_fs, updBalloonPage_findBalloonPage_fo, updBalloonPage_NoDupPfn_yk, findBalloonPage_pk, removeBalloonPage_NoDupPfn_ri, NoDupPfn_tail_sq, NoDupPfn_dropLast_sq, NoDupPfn_removeBalloonPage_sq]; done)
  · (simp_all [findBalloonPage, updBalloonPage, removeBalloonPage, countIsolated, initBalloon, stepBalloon, runBalloon, NoDupPfn, ValidBalloon, balloonWitnessTrace, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, findBalloonPage_uniq, updBalloonPage_mem, updBalloonPage_same, updBalloonPage_other, updBalloonPage_memk, countIsolated_updBalloonPage, countIsolated_findBalloonPage_le, countIsolated_removeBalloonPage, removeBalloonPage_len, updBalloonPage_length, NoDupPfn_updBalloonPage, removeBalloonPage_mem, NoDupPfn_removeBalloonPage, removeBalloonPage_ne, countIsolated_append, NoDupPfn_append, NoDupPfn_cat_pfn, findBalloonPage_gs, findBalloonPage_gn, removeBalloonPage_gm, removeBalloonPage_gk, removeBalloonPage_findBalloonPage_gl, countIsolated_app_add, removeBalloonPage_idn, removeBalloonPage_findBalloonPage_l, NoDupPfn_ap_id, NoDupPfn_updBalloonPage_id, NoDupPfn_removeBalloonPage_id, countIsolated_findBalloonPage_fle, countIsolated_removeBalloonPage_frm, updBalloonPage_yw, updBalloonPage_findBalloonPage_fs, updBalloonPage_findBalloonPage_fo, updBalloonPage_NoDupPfn_yk, findBalloonPage_pk, removeBalloonPage_NoDupPfn_ri, NoDupPfn_tail_sq, NoDupPfn_dropLast_sq, NoDupPfn_removeBalloonPage_sq]; done)
  · (simp_all [findBalloonPage, updBalloonPage, removeBalloonPage, countIsolated, initBalloon, stepBalloon, runBalloon, NoDupPfn, ValidBalloon, balloonWitnessTrace, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, findBalloonPage_uniq, updBalloonPage_mem, updBalloonPage_same, updBalloonPage_other, updBalloonPage_memk, countIsolated_updBalloonPage, countIsolated_findBalloonPage_le, countIsolated_removeBalloonPage, removeBalloonPage_len, updBalloonPage_length, NoDupPfn_updBalloonPage, removeBalloonPage_mem, NoDupPfn_removeBalloonPage, removeBalloonPage_ne, countIsolated_append, NoDupPfn_append, NoDupPfn_cat_pfn, findBalloonPage_gs, findBalloonPage_gn, removeBalloonPage_gm, removeBalloonPage_gk, removeBalloonPage_findBalloonPage_gl, countIsolated_app_add, removeBalloonPage_idn, removeBalloonPage_findBalloonPage_l, NoDupPfn_ap_id, NoDupPfn_updBalloonPage_id, NoDupPfn_removeBalloonPage_id, countIsolated_findBalloonPage_fle, countIsolated_removeBalloonPage_frm, updBalloonPage_yw, updBalloonPage_findBalloonPage_fs, updBalloonPage_findBalloonPage_fo, updBalloonPage_NoDupPfn_yk, findBalloonPage_pk, removeBalloonPage_NoDupPfn_ri, NoDupPfn_tail_sq, NoDupPfn_dropLast_sq, NoDupPfn_removeBalloonPage_sq]; done)
  · (simp_all [findBalloonPage, updBalloonPage, removeBalloonPage, countIsolated, initBalloon, stepBalloon, runBalloon, NoDupPfn, ValidBalloon, balloonWitnessTrace, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, findBalloonPage_uniq, updBalloonPage_mem, updBalloonPage_same, updBalloonPage_other, updBalloonPage_memk, countIsolated_updBalloonPage, countIsolated_findBalloonPage_le, countIsolated_removeBalloonPage, removeBalloonPage_len, updBalloonPage_length, NoDupPfn_updBalloonPage, removeBalloonPage_mem, NoDupPfn_removeBalloonPage, removeBalloonPage_ne, countIsolated_append, NoDupPfn_append, NoDupPfn_cat_pfn, findBalloonPage_gs, findBalloonPage_gn, removeBalloonPage_gm, removeBalloonPage_gk, removeBalloonPage_findBalloonPage_gl, countIsolated_app_add, removeBalloonPage_idn, removeBalloonPage_findBalloonPage_l, NoDupPfn_ap_id, NoDupPfn_updBalloonPage_id, NoDupPfn_removeBalloonPage_id, countIsolated_findBalloonPage_fle, countIsolated_removeBalloonPage_frm, updBalloonPage_yw, updBalloonPage_findBalloonPage_fs, updBalloonPage_findBalloonPage_fo, updBalloonPage_NoDupPfn_yk, findBalloonPage_pk, removeBalloonPage_NoDupPfn_ri, NoDupPfn_tail_sq, NoDupPfn_dropLast_sq, NoDupPfn_removeBalloonPage_sq]; done)
  · (simp_all [findBalloonPage, updBalloonPage, removeBalloonPage, countIsolated, initBalloon, stepBalloon, runBalloon, NoDupPfn, ValidBalloon, balloonWitnessTrace, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, findBalloonPage_uniq, updBalloonPage_mem, updBalloonPage_same, updBalloonPage_other, updBalloonPage_memk, countIsolated_updBalloonPage, countIsolated_findBalloonPage_le, countIsolated_removeBalloonPage, removeBalloonPage_len, updBalloonPage_length, NoDupPfn_updBalloonPage, removeBalloonPage_mem, NoDupPfn_removeBalloonPage, removeBalloonPage_ne, countIsolated_append, NoDupPfn_append, NoDupPfn_cat_pfn, findBalloonPage_gs, findBalloonPage_gn, removeBalloonPage_gm, removeBalloonPage_gk, removeBalloonPage_findBalloonPage_gl, countIsolated_app_add, removeBalloonPage_idn, removeBalloonPage_findBalloonPage_l, NoDupPfn_ap_id, NoDupPfn_updBalloonPage_id, NoDupPfn_removeBalloonPage_id, countIsolated_findBalloonPage_fle, countIsolated_removeBalloonPage_frm, updBalloonPage_yw, updBalloonPage_findBalloonPage_fs, updBalloonPage_findBalloonPage_fo, updBalloonPage_NoDupPfn_yk, findBalloonPage_pk, removeBalloonPage_NoDupPfn_ri, NoDupPfn_tail_sq, NoDupPfn_dropLast_sq, NoDupPfn_removeBalloonPage_sq]; done)
  · (simp_all [findBalloonPage, updBalloonPage, removeBalloonPage, countIsolated, initBalloon, stepBalloon, runBalloon, NoDupPfn, ValidBalloon, balloonWitnessTrace, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, findBalloonPage_uniq, updBalloonPage_mem, updBalloonPage_same, updBalloonPage_other, updBalloonPage_memk, countIsolated_updBalloonPage, countIsolated_findBalloonPage_le, countIsolated_removeBalloonPage, removeBalloonPage_len, updBalloonPage_length, NoDupPfn_updBalloonPage, removeBalloonPage_mem, NoDupPfn_removeBalloonPage, removeBalloonPage_ne, countIsolated_append, NoDupPfn_append, NoDupPfn_cat_pfn, findBalloonPage_gs, findBalloonPage_gn, removeBalloonPage_gm, removeBalloonPage_gk, removeBalloonPage_findBalloonPage_gl, countIsolated_app_add, removeBalloonPage_idn, removeBalloonPage_findBalloonPage_l, NoDupPfn_ap_id, NoDupPfn_updBalloonPage_id, NoDupPfn_removeBalloonPage_id, countIsolated_findBalloonPage_fle, countIsolated_removeBalloonPage_frm, updBalloonPage_yw, updBalloonPage_findBalloonPage_fs, updBalloonPage_findBalloonPage_fo, updBalloonPage_NoDupPfn_yk, findBalloonPage_pk, removeBalloonPage_NoDupPfn_ri, NoDupPfn_tail_sq, NoDupPfn_dropLast_sq, NoDupPfn_removeBalloonPage_sq]; done)
  · grind [ValidBalloon, stepBalloon, findBalloonPage, updBalloonPage, removeBalloonPage, countIsolated, NoDupPfn, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, findBalloonPage_uniq, updBalloonPage_mem, updBalloonPage_same, updBalloonPage_other, updBalloonPage_memk, countIsolated_updBalloonPage, countIsolated_findBalloonPage_le, countIsolated_removeBalloonPage, removeBalloonPage_len, updBalloonPage_length, NoDupPfn_updBalloonPage, removeBalloonPage_mem, NoDupPfn_removeBalloonPage, removeBalloonPage_ne, countIsolated_append, NoDupPfn_append, NoDupPfn_cat_pfn, findBalloonPage_gs, findBalloonPage_gn, removeBalloonPage_gm, removeBalloonPage_gk, removeBalloonPage_findBalloonPage_gl, countIsolated_app_add, removeBalloonPage_idn, removeBalloonPage_findBalloonPage_l, NoDupPfn_ap_id, NoDupPfn_updBalloonPage_id, NoDupPfn_removeBalloonPage_id, countIsolated_findBalloonPage_fle, countIsolated_removeBalloonPage_frm, updBalloonPage_yw, updBalloonPage_findBalloonPage_fs, updBalloonPage_findBalloonPage_fo, updBalloonPage_NoDupPfn_yk, findBalloonPage_pk, removeBalloonPage_NoDupPfn_ri, NoDupPfn_tail_sq, NoDupPfn_dropLast_sq, NoDupPfn_removeBalloonPage_sq]
  · grind [ValidBalloon, stepBalloon, findBalloonPage, updBalloonPage, removeBalloonPage, countIsolated, NoDupPfn, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, findBalloonPage_uniq, updBalloonPage_mem, updBalloonPage_same, updBalloonPage_other, updBalloonPage_memk, countIsolated_updBalloonPage, countIsolated_findBalloonPage_le, countIsolated_removeBalloonPage, removeBalloonPage_len, updBalloonPage_length, NoDupPfn_updBalloonPage, removeBalloonPage_mem, NoDupPfn_removeBalloonPage, removeBalloonPage_ne, countIsolated_append, NoDupPfn_append, NoDupPfn_cat_pfn, findBalloonPage_gs, findBalloonPage_gn, removeBalloonPage_gm, removeBalloonPage_gk, removeBalloonPage_findBalloonPage_gl, countIsolated_app_add, removeBalloonPage_idn, removeBalloonPage_findBalloonPage_l, NoDupPfn_ap_id, NoDupPfn_updBalloonPage_id, NoDupPfn_removeBalloonPage_id, countIsolated_findBalloonPage_fle, countIsolated_removeBalloonPage_frm, updBalloonPage_yw, updBalloonPage_findBalloonPage_fs, updBalloonPage_findBalloonPage_fo, updBalloonPage_NoDupPfn_yk, findBalloonPage_pk, removeBalloonPage_NoDupPfn_ri, NoDupPfn_tail_sq, NoDupPfn_dropLast_sq, NoDupPfn_removeBalloonPage_sq]
  · rename_i s o n p v e i r z; simp only [stepBalloon, e, i]; rw [if_neg (by simp), if_neg (by simp [z]; omega)]
    exact (fu o n (fun x => { pfn := n, devId := x.devId, isolated := false }) (fun _ => rfl) _ _ v.2.1 z e).2
  · rename_i s o n p v e i r z; simp only [stepBalloon, e, i]; rw [if_neg (by simp), if_neg (by simp [z]; omega)]
    exact ⟨_, (fu o n (fun x => { pfn := n, devId := x.devId, isolated := false }) (fun _ => rfl) _ _ v.2.1 z e).1, by simp⟩
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBalloon]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findBalloonPage, updBalloonPage, removeBalloonPage, countIsolated, NoDupPfn, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, findBalloonPage_uniq, updBalloonPage_mem, updBalloonPage_same, updBalloonPage_other, updBalloonPage_memk, countIsolated_updBalloonPage, countIsolated_findBalloonPage_le, countIsolated_removeBalloonPage, removeBalloonPage_len, updBalloonPage_length, NoDupPfn_updBalloonPage, removeBalloonPage_mem, NoDupPfn_removeBalloonPage, removeBalloonPage_ne, countIsolated_append, NoDupPfn_append, NoDupPfn_cat_pfn, findBalloonPage_gs, findBalloonPage_gn, removeBalloonPage_gm, removeBalloonPage_gk, removeBalloonPage_findBalloonPage_gl, countIsolated_app_add, removeBalloonPage_idn, removeBalloonPage_findBalloonPage_l, NoDupPfn_ap_id, NoDupPfn_updBalloonPage_id, NoDupPfn_removeBalloonPage_id, countIsolated_findBalloonPage_fle, countIsolated_removeBalloonPage_frm, updBalloonPage_yw, updBalloonPage_findBalloonPage_fs, updBalloonPage_findBalloonPage_fo, updBalloonPage_NoDupPfn_yk, findBalloonPage_pk, removeBalloonPage_NoDupPfn_ri, NoDupPfn_tail_sq, NoDupPfn_dropLast_sq, NoDupPfn_removeBalloonPage_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBalloon]) <;> (repeat' split) <;> first | rfl | grind [findBalloonPage, updBalloonPage, removeBalloonPage, countIsolated, NoDupPfn, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, findBalloonPage_uniq, updBalloonPage_mem, updBalloonPage_same, updBalloonPage_other, updBalloonPage_memk, countIsolated_updBalloonPage, countIsolated_findBalloonPage_le, countIsolated_removeBalloonPage, removeBalloonPage_len, updBalloonPage_length, NoDupPfn_updBalloonPage, removeBalloonPage_mem, NoDupPfn_removeBalloonPage, removeBalloonPage_ne, countIsolated_append, NoDupPfn_append, NoDupPfn_cat_pfn, findBalloonPage_gs, findBalloonPage_gn, removeBalloonPage_gm, removeBalloonPage_gk, removeBalloonPage_findBalloonPage_gl, countIsolated_app_add, removeBalloonPage_idn, removeBalloonPage_findBalloonPage_l, NoDupPfn_ap_id, NoDupPfn_updBalloonPage_id, NoDupPfn_removeBalloonPage_id, countIsolated_findBalloonPage_fle, countIsolated_removeBalloonPage_frm, updBalloonPage_yw, updBalloonPage_findBalloonPage_fs, updBalloonPage_findBalloonPage_fo, updBalloonPage_NoDupPfn_yk, findBalloonPage_pk, removeBalloonPage_NoDupPfn_ri, NoDupPfn_tail_sq, NoDupPfn_dropLast_sq, NoDupPfn_removeBalloonPage_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBalloon]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findBalloonPage, updBalloonPage, removeBalloonPage, countIsolated, NoDupPfn, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, findBalloonPage_uniq, updBalloonPage_mem, updBalloonPage_same, updBalloonPage_other, updBalloonPage_memk, countIsolated_updBalloonPage, countIsolated_findBalloonPage_le, countIsolated_removeBalloonPage, removeBalloonPage_len, updBalloonPage_length, NoDupPfn_updBalloonPage, removeBalloonPage_mem, NoDupPfn_removeBalloonPage, removeBalloonPage_ne, countIsolated_append, NoDupPfn_append, NoDupPfn_cat_pfn, findBalloonPage_gs, findBalloonPage_gn, removeBalloonPage_gm, removeBalloonPage_gk, removeBalloonPage_findBalloonPage_gl, countIsolated_app_add, removeBalloonPage_idn, removeBalloonPage_findBalloonPage_l, NoDupPfn_ap_id, NoDupPfn_updBalloonPage_id, NoDupPfn_removeBalloonPage_id, countIsolated_findBalloonPage_fle, countIsolated_removeBalloonPage_frm, updBalloonPage_yw, updBalloonPage_findBalloonPage_fs, updBalloonPage_findBalloonPage_fo, updBalloonPage_NoDupPfn_yk, findBalloonPage_pk, removeBalloonPage_NoDupPfn_ri, NoDupPfn_tail_sq, NoDupPfn_dropLast_sq, NoDupPfn_removeBalloonPage_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBalloon]) <;> (repeat' split) <;> first | rfl | grind [findBalloonPage, updBalloonPage, removeBalloonPage, countIsolated, NoDupPfn, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, findBalloonPage_uniq, updBalloonPage_mem, updBalloonPage_same, updBalloonPage_other, updBalloonPage_memk, countIsolated_updBalloonPage, countIsolated_findBalloonPage_le, countIsolated_removeBalloonPage, removeBalloonPage_len, updBalloonPage_length, NoDupPfn_updBalloonPage, removeBalloonPage_mem, NoDupPfn_removeBalloonPage, removeBalloonPage_ne, countIsolated_append, NoDupPfn_append, NoDupPfn_cat_pfn, findBalloonPage_gs, findBalloonPage_gn, removeBalloonPage_gm, removeBalloonPage_gk, removeBalloonPage_findBalloonPage_gl, countIsolated_app_add, removeBalloonPage_idn, removeBalloonPage_findBalloonPage_l, NoDupPfn_ap_id, NoDupPfn_updBalloonPage_id, NoDupPfn_removeBalloonPage_id, countIsolated_findBalloonPage_fle, countIsolated_removeBalloonPage_frm, updBalloonPage_yw, updBalloonPage_findBalloonPage_fs, updBalloonPage_findBalloonPage_fo, updBalloonPage_NoDupPfn_yk, findBalloonPage_pk, removeBalloonPage_NoDupPfn_ri, NoDupPfn_tail_sq, NoDupPfn_dropLast_sq, NoDupPfn_removeBalloonPage_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBalloon]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findBalloonPage, updBalloonPage, removeBalloonPage, countIsolated, NoDupPfn, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, findBalloonPage_uniq, updBalloonPage_mem, updBalloonPage_same, updBalloonPage_other, updBalloonPage_memk, countIsolated_updBalloonPage, countIsolated_findBalloonPage_le, countIsolated_removeBalloonPage, removeBalloonPage_len, updBalloonPage_length, NoDupPfn_updBalloonPage, removeBalloonPage_mem, NoDupPfn_removeBalloonPage, removeBalloonPage_ne, countIsolated_append, NoDupPfn_append, NoDupPfn_cat_pfn, findBalloonPage_gs, findBalloonPage_gn, removeBalloonPage_gm, removeBalloonPage_gk, removeBalloonPage_findBalloonPage_gl, countIsolated_app_add, removeBalloonPage_idn, removeBalloonPage_findBalloonPage_l, NoDupPfn_ap_id, NoDupPfn_updBalloonPage_id, NoDupPfn_removeBalloonPage_id, countIsolated_findBalloonPage_fle, countIsolated_removeBalloonPage_frm, updBalloonPage_yw, updBalloonPage_findBalloonPage_fs, updBalloonPage_findBalloonPage_fo, updBalloonPage_NoDupPfn_yk, findBalloonPage_pk, removeBalloonPage_NoDupPfn_ri, NoDupPfn_tail_sq, NoDupPfn_dropLast_sq, NoDupPfn_removeBalloonPage_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBalloon]) <;> (repeat' split) <;> first | rfl | grind [findBalloonPage, updBalloonPage, removeBalloonPage, countIsolated, NoDupPfn, findBalloonPage_mem, findBalloonPage_none, findBalloonPage_isNone, findBalloonPage_uniq, updBalloonPage_mem, updBalloonPage_same, updBalloonPage_other, updBalloonPage_memk, countIsolated_updBalloonPage, countIsolated_findBalloonPage_le, countIsolated_removeBalloonPage, removeBalloonPage_len, updBalloonPage_length, NoDupPfn_updBalloonPage, removeBalloonPage_mem, NoDupPfn_removeBalloonPage, removeBalloonPage_ne, countIsolated_append, NoDupPfn_append, NoDupPfn_cat_pfn, findBalloonPage_gs, findBalloonPage_gn, removeBalloonPage_gm, removeBalloonPage_gk, removeBalloonPage_findBalloonPage_gl, countIsolated_app_add, removeBalloonPage_idn, removeBalloonPage_findBalloonPage_l, NoDupPfn_ap_id, NoDupPfn_updBalloonPage_id, NoDupPfn_removeBalloonPage_id, countIsolated_findBalloonPage_fle, countIsolated_removeBalloonPage_frm, updBalloonPage_yw, updBalloonPage_findBalloonPage_fs, updBalloonPage_findBalloonPage_fo, updBalloonPage_NoDupPfn_yk, findBalloonPage_pk, removeBalloonPage_NoDupPfn_ri, NoDupPfn_tail_sq, NoDupPfn_dropLast_sq, NoDupPfn_removeBalloonPage_sq]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
