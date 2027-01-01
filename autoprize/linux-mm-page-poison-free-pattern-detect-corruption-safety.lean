/-
  AutoPrize (autoprize.org), problem linux-mm-page-poison-free-pattern-detect-corruption-safety
  Accepted 2026-12-31, proof id 60060, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findPoisonPage_mem (k : Nat) (l : List PoisonPage) (e : PoisonPage) (h : findPoisonPage k l = some e) : e ∈ l ∧ e.pfn = k := by
  induction l <;> first | grind [findPoisonPage] | grind (splits := 20) [findPoisonPage, Option.isSome]
theorem findPoisonPage_none (k : Nat) (l : List PoisonPage) (h : findPoisonPage k l = none) : ∀ e ∈ l, e.pfn ≠ k := by
  induction l <;> first | grind [findPoisonPage] | grind (splits := 20) [findPoisonPage, Option.isSome]
theorem findPoisonPage_isNone (k : Nat) (l : List PoisonPage) (h : (findPoisonPage k l).isSome = false) : findPoisonPage k l = none := by
  induction l <;> first | grind [findPoisonPage, Option.isSome] | grind (splits := 20) [findPoisonPage, Option.isSome, Option.isSome]
theorem findPoisonPage_uniq (l : List PoisonPage) (e : PoisonPage) (hn : NoDupPfns l) (h : e ∈ l) : findPoisonPage e.pfn l = some e := by
  induction l <;> first | grind [findPoisonPage, NoDupPfns] | grind (splits := 20) [findPoisonPage, NoDupPfns, Option.isSome]
theorem updPoisonPage_mem (k : Nat) (fn : PoisonPage → PoisonPage) (l : List PoisonPage) (x : PoisonPage) (h : x ∈ updPoisonPage k fn l) : x ∈ l ∨ ∃ e, findPoisonPage k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findPoisonPage, updPoisonPage] | grind (splits := 20) [findPoisonPage, updPoisonPage, Option.isSome]
theorem updPoisonPage_same (k : Nat) (fn : PoisonPage → PoisonPage) (l : List PoisonPage) (hf : ∀ e, (fn e).pfn = e.pfn) : findPoisonPage k (updPoisonPage k fn l) = (findPoisonPage k l).map fn := by
  induction l <;> first | grind [findPoisonPage, updPoisonPage] | grind (splits := 20) [findPoisonPage, updPoisonPage, Option.isSome]
theorem updPoisonPage_other (k j : Nat) (fn : PoisonPage → PoisonPage) (l : List PoisonPage) (hf : ∀ e, (fn e).pfn = e.pfn) (h : j ≠ k) : findPoisonPage j (updPoisonPage k fn l) = findPoisonPage j l := by
  induction l <;> first | grind [findPoisonPage, updPoisonPage] | grind (splits := 20) [findPoisonPage, updPoisonPage, Option.isSome]
theorem updPoisonPage_memk (k : Nat) (fn : PoisonPage → PoisonPage) (l : List PoisonPage) (x : PoisonPage) (hf : ∀ e, (fn e).pfn = e.pfn) (hn : NoDupPfns l) (h : x ∈ updPoisonPage k fn l) : (x ∈ l ∧ x.pfn ≠ k) ∨ ∃ e, findPoisonPage k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findPoisonPage, updPoisonPage, NoDupPfns, updPoisonPage_mem, findPoisonPage_mem] | grind (splits := 20) [findPoisonPage, updPoisonPage, NoDupPfns, updPoisonPage_mem, findPoisonPage_mem, Option.isSome]
theorem updPoisonPage_length (k : Nat) (fn : PoisonPage → PoisonPage) (l : List PoisonPage) : (updPoisonPage k fn l).length = l.length := by
  induction l <;> first | grind [updPoisonPage] | grind (splits := 20) [updPoisonPage, Option.isSome]
theorem NoDupPfns_updPoisonPage (k : Nat) (fn : PoisonPage → PoisonPage) (l : List PoisonPage) (hf : ∀ e, (fn e).pfn = e.pfn) (h : NoDupPfns l) : NoDupPfns (updPoisonPage k fn l) := by
  induction l <;> first | grind [updPoisonPage, NoDupPfns, findPoisonPage_mem, updPoisonPage_mem] | grind (splits := 20) [updPoisonPage, NoDupPfns, findPoisonPage_mem, updPoisonPage_mem, Option.isSome]
theorem NoDupPfns_append (l : List PoisonPage) (a : PoisonPage) (h : NoDupPfns l) (h2 : ∀ x ∈ l, x.pfn ≠ a.pfn) : NoDupPfns (l ++ [a]) := by
  induction l <;> first | grind [NoDupPfns] | grind (splits := 20) [NoDupPfns, Option.isSome]
theorem NoDupPfns_cat_pfn (l m : List PoisonPage) : NoDupPfns (l ++ m) ↔ NoDupPfns l ∧ NoDupPfns m ∧ ∀ x ∈ l, ∀ y ∈ m, x.pfn ≠ y.pfn := by
  induction l <;> first | grind [NoDupPfns] | grind (splits := 20) [NoDupPfns, Option.isSome]
theorem findPoisonPage_gs (pfn : Nat) (l : List PoisonPage) (x : PoisonPage) (h : findPoisonPage pfn l = some x) : x ∈ l ∧ (x.pfn == pfn) := by
  induction l <;> first | grind [findPoisonPage] | grind (splits := 20) [findPoisonPage, Option.isSome]
theorem findPoisonPage_gn (pfn : Nat) (l : List PoisonPage) (h : findPoisonPage pfn l = none) : ∀ x ∈ l, ¬(x.pfn == pfn) := by
  induction l <;> first | grind [findPoisonPage] | grind (splits := 20) [findPoisonPage, Option.isSome]
theorem countPoisonState_app_add (st : PoisonPageState) (l m : List PoisonPage) : countPoisonState st (l ++ m) = countPoisonState st l + countPoisonState st m := by
  induction l <;> first | grind [countPoisonState] | grind (splits := 20) [countPoisonState, Option.isSome]
theorem countPoisonState_updPoisonPage (st : PoisonPageState) (k : Nat) (fn : PoisonPage → PoisonPage) (l : List PoisonPage) (e : PoisonPage) (h : findPoisonPage k l = some e) : countPoisonState st (updPoisonPage k fn l) + ((if e.state == st then 1 else 0)) = countPoisonState st l + ((if (fn e).state == st then 1 else 0)) := by
  induction l <;> first | grind [findPoisonPage, updPoisonPage, countPoisonState] | grind (splits := 20) [findPoisonPage, updPoisonPage, countPoisonState, Option.isSome]
theorem countPoisonState_findPoisonPage_ge (st : PoisonPageState) (k : Nat) (l : List PoisonPage) (e : PoisonPage) (h : findPoisonPage k l = some e) : ((if e.state == st then 1 else 0)) ≤ countPoisonState st l := by
  induction l <;> first | grind [findPoisonPage, countPoisonState] | grind (splits := 20) [findPoisonPage, countPoisonState, Option.isSome]
theorem NoDupPfns_n_hh (l : List PoisonPage) : (NoDupPfns l) ↔ (l.map (·.pfn)).Nodup := by
  induction l with
  | nil => simp [NoDupPfns]
  | cons a0 t ih => simp only [NoDupPfns, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupPfns_ap_id (a : PoisonPage) (l : List PoisonPage) (h : NoDupPfns l) (h2 : ∀ x ∈ l, x.pfn ≠ a.pfn) : NoDupPfns (l ++ [a]) := by
  rw [NoDupPfns_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updPoisonPage_pfn_s_hh (pfn : Nat) (fn : PoisonPage → PoisonPage) (l : List PoisonPage) (hf_fn : ∀ x, (fn x).pfn = x.pfn) : ((updPoisonPage pfn fn l).map (·.pfn)).Sublist (l.map (·.pfn)) := by
  induction l with
  | nil => simp [updPoisonPage]
  | cons a0 t ih =>
    simp only [updPoisonPage, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupPfns_updPoisonPage_id (pfn : Nat) (fn : PoisonPage → PoisonPage) (l : List PoisonPage) (hf_fn : ∀ x, (fn x).pfn = x.pfn) (h : NoDupPfns l) : NoDupPfns (updPoisonPage pfn fn l) := by
  rw [NoDupPfns_n_hh] at h ⊢; exact h.sublist (updPoisonPage_pfn_s_hh pfn fn l hf_fn)
theorem countPoisonState_findPoisonPage_fle (st : PoisonPageState) (k0 : Nat) (l0 : List PoisonPage) (e0 : PoisonPage) (h : findPoisonPage k0 l0 = some e0) : (if e0.state == st then 1 else 0) ≤ countPoisonState st l0 := by
  induction l0 with
  | nil => simp [findPoisonPage] at h
  | cons a0 t0 ih =>
    simp only [findPoisonPage] at h; split at h
    · cases h; simp only [countPoisonState]; omega
    · have := ih h; simp only [countPoisonState]; omega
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
theorem NoDupPfns_PoisonPage_pfn_uq_hh (l : List PoisonPage) (hn : NoDupPfns l) (x y : PoisonPage) (hx : x ∈ l) (hy : y ∈ l) (e : x.pfn = y.pfn) : x = y := by
  rw [NoDupPfns_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updPoisonPage_yw (pfn0 : Nat) (fn0 : PoisonPage → PoisonPage) (l : List PoisonPage) (x : PoisonPage) (h : x ∈ updPoisonPage pfn0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.pfn = pfn0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updPoisonPage] at h
  | cons a0 t ih => simp only [updPoisonPage] at h; grind
theorem updPoisonPage_yz_hh (pfn0 : Nat) (fn0 : PoisonPage → PoisonPage) (l : List PoisonPage) (h : ∀ y ∈ l, y.pfn ≠ pfn0) : updPoisonPage pfn0 fn0 l = l := by
  induction l with
  | nil => simp [updPoisonPage]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updPoisonPage, *]
theorem updPoisonPage_pfn_yk_hh (pfn0 : Nat) (fn0 : PoisonPage → PoisonPage) (l : List PoisonPage) (hf : ∀ y, (fn0 y).pfn = y.pfn) (hn : (l.map (·.pfn)).Nodup) (x : PoisonPage) (h : x ∈ updPoisonPage pfn0 fn0 l) : (x ∈ l ∧ x.pfn ≠ pfn0) ∨ ∃ y ∈ l, y.pfn = pfn0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updPoisonPage] at h
  | cons a0 t ih => have hz := updPoisonPage_yz_hh pfn0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updPoisonPage] at h; grind
theorem countPoisonState_updPoisonPage_ym_hh (st0 : PoisonPageState) (pfn0 : Nat) (fn0 : PoisonPage → PoisonPage) (l : List PoisonPage) (e : PoisonPage) (hn : (l.map (·.pfn)).Nodup) (hm : e ∈ l) (hk : e.pfn = pfn0) : countPoisonState st0 (updPoisonPage pfn0 fn0 l) + countPoisonState st0 [e] = countPoisonState st0 l + countPoisonState st0 [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updPoisonPage_yz_hh pfn0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updPoisonPage, countPoisonState, w, hk]; try omega
    · have := i g; have c : ¬ (a0.pfn = pfn0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updPoisonPage, countPoisonState, c] at *; omega
theorem countPoisonState_updPoisonPage_NoDupPfns_yp_hh (st0 : PoisonPageState) (pfn0 : Nat) (fn0 : PoisonPage → PoisonPage) (l : List PoisonPage) (e : PoisonPage) (hn : NoDupPfns l) (hm : e ∈ l) (hk : e.pfn = pfn0) : countPoisonState st0 (updPoisonPage pfn0 fn0 l) + countPoisonState st0 [e] = countPoisonState st0 l + countPoisonState st0 [fn0 e] := by
  rw [NoDupPfns_n_hh] at hn; exact countPoisonState_updPoisonPage_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countPoisonState_updPoisonPage_NoDupPfns_yp_hh => countPoisonState st0 (updPoisonPage pfn0 fn0 l), e ∈ l
theorem updPoisonPage_findPoisonPage_fs (pfn0 : Nat) (fn0 : PoisonPage → PoisonPage) (l : List PoisonPage) (hf : ∀ y, (fn0 y).pfn = y.pfn) : findPoisonPage pfn0 (updPoisonPage pfn0 fn0 l) = (findPoisonPage pfn0 l).map fn0 := by
  induction l with
  | nil => simp [updPoisonPage, findPoisonPage]
  | cons a0 t ih => by_cases c : a0.pfn = pfn0 <;> simp [updPoisonPage, findPoisonPage, c, hf, ih]
theorem updPoisonPage_findPoisonPage_fo (pfn0 : Nat) (fn0 : PoisonPage → PoisonPage) (l : List PoisonPage) (j : Nat) (hf : ∀ y, (fn0 y).pfn = y.pfn) (hj : j ≠ pfn0) : findPoisonPage j (updPoisonPage pfn0 fn0 l) = findPoisonPage j l := by
  induction l with
  | nil => simp [updPoisonPage, findPoisonPage]
  | cons a0 t ih => by_cases c : a0.pfn = pfn0 <;> by_cases c2 : a0.pfn = j <;> first | (simp [updPoisonPage, findPoisonPage, c, c2, hf, ih]; done) | (simp [updPoisonPage, findPoisonPage, c, c2, hf, ih] <;> simp_all; done) | grind [updPoisonPage, findPoisonPage]
theorem updPoisonPage_NoDupPfns_yi_hh (pfn0 : Nat) (fn0 : PoisonPage → PoisonPage) (l : List PoisonPage) (y : PoisonPage) (hn : NoDupPfns l) (h : y ∈ l) : (y ∈ updPoisonPage pfn0 fn0 l ∧ y.pfn ≠ pfn0) ∨ (fn0 y ∈ updPoisonPage pfn0 fn0 l ∧ y.pfn = pfn0) := by
  rw [NoDupPfns_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updPoisonPage_yz_hh pfn0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.pfn = pfn0
      · exact Or.inr ⟨by simp [updPoisonPage, c], c⟩
      · exact Or.inl ⟨by simp [updPoisonPage, c], c⟩
    · by_cases c : a0.pfn = pfn0
      · have e : y.pfn ≠ pfn0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updPoisonPage, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updPoisonPage, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updPoisonPage, c, q.1], q.2⟩
grind_pattern updPoisonPage_NoDupPfns_yi_hh => updPoisonPage pfn0 fn0 l, y ∈ l
theorem updPoisonPage_NoDupPfns_ye_hh (pfn0 : Nat) (fn0 : PoisonPage → PoisonPage) (l : List PoisonPage) (e x : PoisonPage) (hf : ∀ y, (fn0 y).pfn = y.pfn) (hn : NoDupPfns l) (hm : e ∈ l) (hk : e.pfn = pfn0) (h : x ∈ updPoisonPage pfn0 fn0 l) : (x ∈ l ∧ x.pfn ≠ pfn0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupPfns_n_hh] at q
  rcases updPoisonPage_pfn_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupPfns_PoisonPage_pfn_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updPoisonPage_NoDupPfns_ye_hh => x ∈ updPoisonPage pfn0 fn0 l, e ∈ l
theorem updPoisonPage_NoDupPfns_yk (pfn0 : Nat) (fn0 : PoisonPage → PoisonPage) (l : List PoisonPage) (hf : ∀ y, (fn0 y).pfn = y.pfn) (hn : NoDupPfns l) (x : PoisonPage) (h : x ∈ updPoisonPage pfn0 fn0 l) : (x ∈ l ∧ x.pfn ≠ pfn0) ∨ ∃ y ∈ l, y.pfn = pfn0 ∧ x = fn0 y := by
  rw [NoDupPfns_n_hh] at hn; exact updPoisonPage_pfn_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findPoisonPage_pk_hh (pfn0 : Nat) (l : List PoisonPage) (e : PoisonPage) (h : findPoisonPage pfn0 l = some e) : e ∈ l ∧ (e.pfn == pfn0) := by
  induction l generalizing e with
  | nil => simp [findPoisonPage] at h
  | cons a0 t ih => first | grind [findPoisonPage] | (simp only [findPoisonPage] at h; (repeat' split at h) <;> grind)
grind_pattern findPoisonPage_pk_hh => findPoisonPage pfn0 l, some e
theorem findPoisonPage_pk (pfn0 : Nat) (l : List PoisonPage) (e : PoisonPage) (h : findPoisonPage pfn0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findPoisonPage] at h
  | cons a0 t ih => first | grind [findPoisonPage] | (simp only [findPoisonPage] at h; (repeat' split at h) <;> grind)
theorem countPoisonState_ml_hh (st0 : PoisonPageState) (l : List PoisonPage) (e : PoisonPage) (h : e ∈ l) : countPoisonState st0 [e] ≤ countPoisonState st0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countPoisonState]; omega
                    · have := ih g; simp only [countPoisonState] at *; omega
grind_pattern countPoisonState_ml_hh => countPoisonState st0 l, e ∈ l
theorem NoDupPfns_pw_hh (l : List PoisonPage) : NoDupPfns l ↔ l.Pairwise (fun uu vv => uu.pfn ≠ vv.pfn) := by
  induction l with
  | nil => simp [NoDupPfns]
  | cons a t ih => first | (simp only [NoDupPfns, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupPfns]
    | cons c u =>
      simp only [NoDupPfns] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupPfns_sl_hh (l m : List PoisonPage) (h : m.Sublist l) (h2 : NoDupPfns l) : NoDupPfns m := by
  rw [NoDupPfns_pw_hh] at *; exact h2.sublist h
theorem NoDupPfns_tail_sq (l : List PoisonPage) (h : NoDupPfns l) : NoDupPfns l.tail := NoDupPfns_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupPfns_dropLast_sq (l : List PoisonPage) (h : NoDupPfns l) : NoDupPfns l.dropLast := NoDupPfns_sl_hh _ _ (List.dropLast_sublist _) h
--auto
theorem foz (j k : Nat) (f : PoisonPage → PoisonPage) (hf : ∀ x, (f x).pfn = x.pfn) (l : List PoisonPage) (h : j ≠ k) : findPoisonPage j (updPoisonPage k f l) = findPoisonPage j l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updPoisonPage]; split
                   · rename_i c; simp only [beq_iff_eq] at c; have z : ¬ (a.pfn == j) = true := by simp only [beq_iff_eq]; exact fun z => h (z.symm.trans c)
                     simp only [findPoisonPage, hf, if_neg z]
                   · simp only [findPoisonPage, ih]
theorem fqz (k : Nat) (f : PoisonPage → PoisonPage) (hf : ∀ x, (f x).pfn = x.pfn) (l : List PoisonPage) (e : PoisonPage) (h : findPoisonPage k l = some e) : findPoisonPage k (updPoisonPage k f l) = some (f e) := by
  induction l with
  | nil => simp [findPoisonPage] at h
  | cons a t ih => simp only [findPoisonPage] at h; simp only [updPoisonPage]; split at h
                   · rename_i c; rw [if_pos c]; have h := Option.some.inj h; subst h; simp only [findPoisonPage, hf, if_pos c]
                   · rename_i c; rw [if_neg c]; simp only [findPoisonPage, if_neg c]; exact ih h
--nohint foz
--nohint fqz

theorem fzz (s : PagePoisonState) (op : PagePoisonOp) (k : Nat) (v : PoisonPage) (hp : v.state = .quarantined) (h : findPoisonPage k s.pages = some v) : findPoisonPage k (stepPagePoison s op).pages = some v := by
  cases op <;> simp only [stepPagePoison] <;> (repeat' split) <;> first | exact h | (refine (foz _ _ _ (by intro _; rfl) _ ?_).trans h; intro e; subst e; simp_all; done) | (simp only [findPoisonPage]; split <;> simp_all; done) | grind
theorem fzr (k : Nat) (v : PoisonPage) (hp : v.state = .quarantined) (ops : List PagePoisonOp) : ∀ s : PagePoisonState, findPoisonPage k s.pages = some v → findPoisonPage k (runPagePoison s ops).pages = some v := by
  induction ops with
  | nil => intro s h; exact h
  | cons o r ih => intro s h; exact ih _ (fzz s o k v hp h)
--nohint fzz
--nohint fzr


set_option maxHeartbeats 0 in
theorem step_ok (s : PagePoisonState) (op : PagePoisonOp) (h : ValidPagePoison s) : ValidPagePoison (stepPagePoison s op) := by
  simp only [ValidPagePoison] at h
  cases op <;> (try simp only [stepPagePoison]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidPagePoison]); (repeat' apply And.intro)))
  · grind [findPoisonPage, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, findPoisonPage_gs, findPoisonPage_gn, findPoisonPage_pk]
  · grind [findPoisonPage, NoDupPfns, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, findPoisonPage_uniq, NoDupPfns_append, NoDupPfns_cat_pfn, findPoisonPage_gs, findPoisonPage_gn, NoDupPfns_ap_id, findPoisonPage_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]
  · grind [findPoisonPage, countPoisonState, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, findPoisonPage_pk]
  · grind [findPoisonPage, countPoisonState, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, findPoisonPage_pk]
  · grind [findPoisonPage, countPoisonState, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, findPoisonPage_pk]
  · grind [findPoisonPage, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, findPoisonPage_gs, findPoisonPage_gn, findPoisonPage_pk]
  · omega
  · grind [findPoisonPage, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, findPoisonPage_gs, findPoisonPage_gn, findPoisonPage_pk]
  · grind [findPoisonPage, updPoisonPage, NoDupPfns, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, findPoisonPage_uniq, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_memk, updPoisonPage_length, NoDupPfns_updPoisonPage, NoDupPfns_append, NoDupPfns_cat_pfn, findPoisonPage_gs, findPoisonPage_gn, NoDupPfns_ap_id, NoDupPfns_updPoisonPage_id, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, updPoisonPage_NoDupPfns_yk, findPoisonPage_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]
  · grind [findPoisonPage, updPoisonPage, countPoisonState, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_length, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, findPoisonPage_pk]
  · grind [findPoisonPage, updPoisonPage, countPoisonState, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_length, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, findPoisonPage_pk]
  · grind [findPoisonPage, updPoisonPage, countPoisonState, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_length, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, findPoisonPage_pk]
  · grind [findPoisonPage, updPoisonPage, countPoisonState, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_length, findPoisonPage_gs, findPoisonPage_gn, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, findPoisonPage_pk]
  · omega
  · grind [findPoisonPage, updPoisonPage, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_length, findPoisonPage_gs, findPoisonPage_gn, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, findPoisonPage_pk]
  · grind [findPoisonPage, updPoisonPage, NoDupPfns, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, findPoisonPage_uniq, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_memk, updPoisonPage_length, NoDupPfns_updPoisonPage, NoDupPfns_append, NoDupPfns_cat_pfn, findPoisonPage_gs, findPoisonPage_gn, NoDupPfns_ap_id, NoDupPfns_updPoisonPage_id, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, updPoisonPage_NoDupPfns_yk, findPoisonPage_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]
  · grind [findPoisonPage, updPoisonPage, countPoisonState, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_length, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, findPoisonPage_pk]
  · grind [findPoisonPage, updPoisonPage, countPoisonState, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_length, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, findPoisonPage_pk]
  · grind [findPoisonPage, updPoisonPage, countPoisonState, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_length, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, findPoisonPage_pk]
  · grind [findPoisonPage, updPoisonPage, countPoisonState, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_length, findPoisonPage_gs, findPoisonPage_gn, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, findPoisonPage_pk]
  · omega
  · grind [findPoisonPage, updPoisonPage, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_length, findPoisonPage_gs, findPoisonPage_gn, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, findPoisonPage_pk]
  · grind [findPoisonPage, updPoisonPage, NoDupPfns, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, findPoisonPage_uniq, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_memk, updPoisonPage_length, NoDupPfns_updPoisonPage, NoDupPfns_append, NoDupPfns_cat_pfn, findPoisonPage_gs, findPoisonPage_gn, NoDupPfns_ap_id, NoDupPfns_updPoisonPage_id, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, updPoisonPage_NoDupPfns_yk, findPoisonPage_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]
  · grind [findPoisonPage, updPoisonPage, countPoisonState, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_length, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, findPoisonPage_pk]
  · grind [findPoisonPage, updPoisonPage, countPoisonState, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_length, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, findPoisonPage_pk]
  · grind [findPoisonPage, updPoisonPage, countPoisonState, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_length, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, findPoisonPage_pk]
  · grind [findPoisonPage, updPoisonPage, countPoisonState, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_length, findPoisonPage_gs, findPoisonPage_gn, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, findPoisonPage_pk]
  · omega
  · grind [findPoisonPage, updPoisonPage, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_length, findPoisonPage_gs, findPoisonPage_gn, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, findPoisonPage_pk]
  · grind [findPoisonPage, updPoisonPage, NoDupPfns, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, findPoisonPage_uniq, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_memk, updPoisonPage_length, NoDupPfns_updPoisonPage, NoDupPfns_append, NoDupPfns_cat_pfn, findPoisonPage_gs, findPoisonPage_gn, NoDupPfns_ap_id, NoDupPfns_updPoisonPage_id, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, updPoisonPage_NoDupPfns_yk, findPoisonPage_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]
  · grind [findPoisonPage, updPoisonPage, countPoisonState, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_length, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, findPoisonPage_pk]
  · grind [findPoisonPage, updPoisonPage, countPoisonState, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_length, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, findPoisonPage_pk]
  · grind [findPoisonPage, updPoisonPage, countPoisonState, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_length, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, findPoisonPage_pk]
  · grind [findPoisonPage, updPoisonPage, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_length, findPoisonPage_gs, findPoisonPage_gn, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, findPoisonPage_pk]
  · omega
  · grind [findPoisonPage, updPoisonPage, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_length, findPoisonPage_gs, findPoisonPage_gn, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, findPoisonPage_pk]
theorem run_ok (ops : List PagePoisonOp) : ∀ s, ValidPagePoison s → ValidPagePoison (runPagePoison s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidPagePoison (initPagePoison ) := by
  first | (simp [ValidPagePoison, initPagePoison, findPoisonPage, updPoisonPage, countPoisonState, NoDupPfns, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, findPoisonPage_uniq, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_memk, updPoisonPage_length, NoDupPfns_updPoisonPage, NoDupPfns_append, NoDupPfns_cat_pfn, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, countPoisonState_updPoisonPage, countPoisonState_findPoisonPage_ge, NoDupPfns_ap_id, NoDupPfns_updPoisonPage_id, countPoisonState_findPoisonPage_fle, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, updPoisonPage_NoDupPfns_yk, findPoisonPage_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]; done) | grind [ValidPagePoison, initPagePoison, findPoisonPage, updPoisonPage, countPoisonState, NoDupPfns, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, findPoisonPage_uniq, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_memk, updPoisonPage_length, NoDupPfns_updPoisonPage, NoDupPfns_append, NoDupPfns_cat_pfn, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, countPoisonState_updPoisonPage, countPoisonState_findPoisonPage_ge, NoDupPfns_ap_id, NoDupPfns_updPoisonPage_id, countPoisonState_findPoisonPage_fle, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, updPoisonPage_NoDupPfns_yk, findPoisonPage_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq] | (simp [ValidPagePoison, initPagePoison, findPoisonPage, updPoisonPage, countPoisonState, NoDupPfns, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, findPoisonPage_uniq, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_memk, updPoisonPage_length, NoDupPfns_updPoisonPage, NoDupPfns_append, NoDupPfns_cat_pfn, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, countPoisonState_updPoisonPage, countPoisonState_findPoisonPage_ge, NoDupPfns_ap_id, NoDupPfns_updPoisonPage_id, countPoisonState_findPoisonPage_fle, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, updPoisonPage_NoDupPfns_yk, findPoisonPage_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]; omega)
theorem reach_ok  (ops : List PagePoisonOp) : ValidPagePoison (runPagePoison (initPagePoison ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runPagePoison (initPagePoison ) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPagePoison, initPagePoison, findPoisonPage, updPoisonPage, countPoisonState, NoDupPfns, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, findPoisonPage_uniq, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_memk, updPoisonPage_length, NoDupPfns_updPoisonPage, NoDupPfns_append, NoDupPfns_cat_pfn, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, countPoisonState_updPoisonPage, countPoisonState_findPoisonPage_ge, NoDupPfns_ap_id, NoDupPfns_updPoisonPage_id, countPoisonState_findPoisonPage_fle, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, updPoisonPage_NoDupPfns_yk, findPoisonPage_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]; done) | grind [ValidPagePoison, initPagePoison, findPoisonPage, updPoisonPage, countPoisonState, NoDupPfns, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, findPoisonPage_uniq, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_memk, updPoisonPage_length, NoDupPfns_updPoisonPage, NoDupPfns_append, NoDupPfns_cat_pfn, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, countPoisonState_updPoisonPage, countPoisonState_findPoisonPage_ge, NoDupPfns_ap_id, NoDupPfns_updPoisonPage_id, countPoisonState_findPoisonPage_fle, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, updPoisonPage_NoDupPfns_yk, findPoisonPage_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq] | (simp [ValidPagePoison, initPagePoison, findPoisonPage, updPoisonPage, countPoisonState, NoDupPfns, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, findPoisonPage_uniq, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_memk, updPoisonPage_length, NoDupPfns_updPoisonPage, NoDupPfns_append, NoDupPfns_cat_pfn, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, countPoisonState_updPoisonPage, countPoisonState_findPoisonPage_ge, NoDupPfns_ap_id, NoDupPfns_updPoisonPage_id, countPoisonState_findPoisonPage_fle, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, updPoisonPage_NoDupPfns_yk, findPoisonPage_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]; omega))
  · (simp_all [findPoisonPage, updPoisonPage, countPoisonState, initPagePoison, stepPagePoison, runPagePoison, NoDupPfns, ValidPagePoison, pagePoisonWitnessTrace, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, findPoisonPage_uniq, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_memk, updPoisonPage_length, NoDupPfns_updPoisonPage, NoDupPfns_append, NoDupPfns_cat_pfn, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, countPoisonState_updPoisonPage, countPoisonState_findPoisonPage_ge, NoDupPfns_ap_id, NoDupPfns_updPoisonPage_id, countPoisonState_findPoisonPage_fle, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, updPoisonPage_NoDupPfns_yk, findPoisonPage_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]; done)
  · (simp_all [findPoisonPage, updPoisonPage, countPoisonState, initPagePoison, stepPagePoison, runPagePoison, NoDupPfns, ValidPagePoison, pagePoisonWitnessTrace, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, findPoisonPage_uniq, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_memk, updPoisonPage_length, NoDupPfns_updPoisonPage, NoDupPfns_append, NoDupPfns_cat_pfn, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, countPoisonState_updPoisonPage, countPoisonState_findPoisonPage_ge, NoDupPfns_ap_id, NoDupPfns_updPoisonPage_id, countPoisonState_findPoisonPage_fle, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, updPoisonPage_NoDupPfns_yk, findPoisonPage_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]; done)
  · (simp_all [findPoisonPage, updPoisonPage, countPoisonState, initPagePoison, stepPagePoison, runPagePoison, NoDupPfns, ValidPagePoison, pagePoisonWitnessTrace, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, findPoisonPage_uniq, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_memk, updPoisonPage_length, NoDupPfns_updPoisonPage, NoDupPfns_append, NoDupPfns_cat_pfn, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, countPoisonState_updPoisonPage, countPoisonState_findPoisonPage_ge, NoDupPfns_ap_id, NoDupPfns_updPoisonPage_id, countPoisonState_findPoisonPage_fle, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, updPoisonPage_NoDupPfns_yk, findPoisonPage_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]; done)
  · (simp_all [findPoisonPage, updPoisonPage, countPoisonState, initPagePoison, stepPagePoison, runPagePoison, NoDupPfns, ValidPagePoison, pagePoisonWitnessTrace, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, findPoisonPage_uniq, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_memk, updPoisonPage_length, NoDupPfns_updPoisonPage, NoDupPfns_append, NoDupPfns_cat_pfn, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, countPoisonState_updPoisonPage, countPoisonState_findPoisonPage_ge, NoDupPfns_ap_id, NoDupPfns_updPoisonPage_id, countPoisonState_findPoisonPage_fle, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, updPoisonPage_NoDupPfns_yk, findPoisonPage_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]; done)
  · (simp_all [findPoisonPage, updPoisonPage, countPoisonState, initPagePoison, stepPagePoison, runPagePoison, NoDupPfns, ValidPagePoison, pagePoisonWitnessTrace, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, findPoisonPage_uniq, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_memk, updPoisonPage_length, NoDupPfns_updPoisonPage, NoDupPfns_append, NoDupPfns_cat_pfn, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, countPoisonState_updPoisonPage, countPoisonState_findPoisonPage_ge, NoDupPfns_ap_id, NoDupPfns_updPoisonPage_id, countPoisonState_findPoisonPage_fle, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, updPoisonPage_NoDupPfns_yk, findPoisonPage_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]; done)
  · (simp_all [findPoisonPage, updPoisonPage, countPoisonState, initPagePoison, stepPagePoison, runPagePoison, NoDupPfns, ValidPagePoison, pagePoisonWitnessTrace, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, findPoisonPage_uniq, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_memk, updPoisonPage_length, NoDupPfns_updPoisonPage, NoDupPfns_append, NoDupPfns_cat_pfn, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, countPoisonState_updPoisonPage, countPoisonState_findPoisonPage_ge, NoDupPfns_ap_id, NoDupPfns_updPoisonPage_id, countPoisonState_findPoisonPage_fle, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, updPoisonPage_NoDupPfns_yk, findPoisonPage_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]; done)
  · (simp_all [findPoisonPage, updPoisonPage, countPoisonState, initPagePoison, stepPagePoison, runPagePoison, NoDupPfns, ValidPagePoison, pagePoisonWitnessTrace, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, findPoisonPage_uniq, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_memk, updPoisonPage_length, NoDupPfns_updPoisonPage, NoDupPfns_append, NoDupPfns_cat_pfn, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, countPoisonState_updPoisonPage, countPoisonState_findPoisonPage_ge, NoDupPfns_ap_id, NoDupPfns_updPoisonPage_id, countPoisonState_findPoisonPage_fle, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, updPoisonPage_NoDupPfns_yk, findPoisonPage_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]; done)
  · rename_i s ops k v h h1 h2
    exact fzr k v h2 ops s h1
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPagePoison]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPoisonPage, updPoisonPage, countPoisonState, NoDupPfns, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, findPoisonPage_uniq, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_memk, updPoisonPage_length, NoDupPfns_updPoisonPage, NoDupPfns_append, NoDupPfns_cat_pfn, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, countPoisonState_updPoisonPage, countPoisonState_findPoisonPage_ge, NoDupPfns_ap_id, NoDupPfns_updPoisonPage_id, countPoisonState_findPoisonPage_fle, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, updPoisonPage_NoDupPfns_yk, findPoisonPage_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPagePoison]) <;> (repeat' split) <;> first | rfl | grind [findPoisonPage, updPoisonPage, countPoisonState, NoDupPfns, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, findPoisonPage_uniq, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_memk, updPoisonPage_length, NoDupPfns_updPoisonPage, NoDupPfns_append, NoDupPfns_cat_pfn, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, countPoisonState_updPoisonPage, countPoisonState_findPoisonPage_ge, NoDupPfns_ap_id, NoDupPfns_updPoisonPage_id, countPoisonState_findPoisonPage_fle, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, updPoisonPage_NoDupPfns_yk, findPoisonPage_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPagePoison]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPoisonPage, updPoisonPage, countPoisonState, NoDupPfns, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, findPoisonPage_uniq, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_memk, updPoisonPage_length, NoDupPfns_updPoisonPage, NoDupPfns_append, NoDupPfns_cat_pfn, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, countPoisonState_updPoisonPage, countPoisonState_findPoisonPage_ge, NoDupPfns_ap_id, NoDupPfns_updPoisonPage_id, countPoisonState_findPoisonPage_fle, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, updPoisonPage_NoDupPfns_yk, findPoisonPage_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPagePoison]) <;> (repeat' split) <;> first | rfl | grind [findPoisonPage, updPoisonPage, countPoisonState, NoDupPfns, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, findPoisonPage_uniq, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_memk, updPoisonPage_length, NoDupPfns_updPoisonPage, NoDupPfns_append, NoDupPfns_cat_pfn, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, countPoisonState_updPoisonPage, countPoisonState_findPoisonPage_ge, NoDupPfns_ap_id, NoDupPfns_updPoisonPage_id, countPoisonState_findPoisonPage_fle, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, updPoisonPage_NoDupPfns_yk, findPoisonPage_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPagePoison]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPoisonPage, updPoisonPage, countPoisonState, NoDupPfns, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, findPoisonPage_uniq, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_memk, updPoisonPage_length, NoDupPfns_updPoisonPage, NoDupPfns_append, NoDupPfns_cat_pfn, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, countPoisonState_updPoisonPage, countPoisonState_findPoisonPage_ge, NoDupPfns_ap_id, NoDupPfns_updPoisonPage_id, countPoisonState_findPoisonPage_fle, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, updPoisonPage_NoDupPfns_yk, findPoisonPage_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPagePoison]) <;> (repeat' split) <;> first | rfl | grind [findPoisonPage, updPoisonPage, countPoisonState, NoDupPfns, findPoisonPage_mem, findPoisonPage_none, findPoisonPage_isNone, findPoisonPage_uniq, updPoisonPage_mem, updPoisonPage_same, updPoisonPage_other, updPoisonPage_memk, updPoisonPage_length, NoDupPfns_updPoisonPage, NoDupPfns_append, NoDupPfns_cat_pfn, findPoisonPage_gs, findPoisonPage_gn, countPoisonState_app_add, countPoisonState_updPoisonPage, countPoisonState_findPoisonPage_ge, NoDupPfns_ap_id, NoDupPfns_updPoisonPage_id, countPoisonState_findPoisonPage_fle, updPoisonPage_yw, updPoisonPage_findPoisonPage_fs, updPoisonPage_findPoisonPage_fo, updPoisonPage_NoDupPfns_yk, findPoisonPage_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
