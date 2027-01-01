/-
  AutoPrize (autoprize.org), problem linux-mm-mlock-rlimit-memlock-vma-pin-budget-safety
  Accepted 2026-12-31, proof id 60046, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findVma_mem (k : Nat) (l : List VmaEntry) (e : VmaEntry) (h : findVma k l = some e) : e ∈ l ∧ e.vmaId = k := by
  induction l <;> first | grind [findVma] | grind (splits := 20) [findVma, Option.isSome]
theorem findVma_none (k : Nat) (l : List VmaEntry) (h : findVma k l = none) : ∀ e ∈ l, e.vmaId ≠ k := by
  induction l <;> first | grind [findVma] | grind (splits := 20) [findVma, Option.isSome]
theorem findVma_isNone (k : Nat) (l : List VmaEntry) (h : (findVma k l).isSome = false) : findVma k l = none := by
  induction l <;> first | grind [findVma, Option.isSome] | grind (splits := 20) [findVma, Option.isSome, Option.isSome]
theorem findVma_uniq (l : List VmaEntry) (e : VmaEntry) (hn : NoDupVmas l) (h : e ∈ l) : findVma e.vmaId l = some e := by
  induction l <;> first | grind [findVma, NoDupVmas] | grind (splits := 20) [findVma, NoDupVmas, Option.isSome]
theorem updVma_mem (k : Nat) (fn : VmaEntry → VmaEntry) (l : List VmaEntry) (x : VmaEntry) (h : x ∈ updVma k fn l) : x ∈ l ∨ ∃ e, findVma k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findVma, updVma] | grind (splits := 20) [findVma, updVma, Option.isSome]
theorem updVma_same (k : Nat) (fn : VmaEntry → VmaEntry) (l : List VmaEntry) (hf : ∀ e, (fn e).vmaId = e.vmaId) : findVma k (updVma k fn l) = (findVma k l).map fn := by
  induction l <;> first | grind [findVma, updVma] | grind (splits := 20) [findVma, updVma, Option.isSome]
theorem updVma_other (k j : Nat) (fn : VmaEntry → VmaEntry) (l : List VmaEntry) (hf : ∀ e, (fn e).vmaId = e.vmaId) (h : j ≠ k) : findVma j (updVma k fn l) = findVma j l := by
  induction l <;> first | grind [findVma, updVma] | grind (splits := 20) [findVma, updVma, Option.isSome]
theorem updVma_memk (k : Nat) (fn : VmaEntry → VmaEntry) (l : List VmaEntry) (x : VmaEntry) (hf : ∀ e, (fn e).vmaId = e.vmaId) (hn : NoDupVmas l) (h : x ∈ updVma k fn l) : (x ∈ l ∧ x.vmaId ≠ k) ∨ ∃ e, findVma k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findVma, updVma, NoDupVmas, updVma_mem, findVma_mem] | grind (splits := 20) [findVma, updVma, NoDupVmas, updVma_mem, findVma_mem, Option.isSome]
theorem sumLockedVmaPages_updVma (k : Nat) (fn : VmaEntry → VmaEntry) (l : List VmaEntry) (e : VmaEntry) (h : findVma k l = some e) : sumLockedVmaPages (updVma k fn l) + ((if e.locked then e.pages else 0)) = sumLockedVmaPages l + ((if (fn e).locked then (fn e).pages else 0)) := by
  induction l <;> first | grind [findVma, updVma, sumLockedVmaPages] | grind (splits := 20) [findVma, updVma, sumLockedVmaPages, Option.isSome]
theorem sumLockedVmaPages_findVma_le (k : Nat) (l : List VmaEntry) (e : VmaEntry) (h : findVma k l = some e) : ((if e.locked then e.pages else 0)) ≤ sumLockedVmaPages l := by
  induction l <;> first | grind [findVma, sumLockedVmaPages] | grind (splits := 20) [findVma, sumLockedVmaPages, Option.isSome]
theorem updVma_length (k : Nat) (fn : VmaEntry → VmaEntry) (l : List VmaEntry) : (updVma k fn l).length = l.length := by
  induction l <;> first | grind [updVma] | grind (splits := 20) [updVma, Option.isSome]
theorem NoDupVmas_updVma (k : Nat) (fn : VmaEntry → VmaEntry) (l : List VmaEntry) (hf : ∀ e, (fn e).vmaId = e.vmaId) (h : NoDupVmas l) : NoDupVmas (updVma k fn l) := by
  induction l <;> first | grind [updVma, NoDupVmas, findVma_mem, updVma_mem] | grind (splits := 20) [updVma, NoDupVmas, findVma_mem, updVma_mem, Option.isSome]
theorem sumLockedVmaPages_append (l m : List VmaEntry) : sumLockedVmaPages (l ++ m) = sumLockedVmaPages l + sumLockedVmaPages m := by
  induction l <;> first | grind [sumLockedVmaPages] | grind (splits := 20) [sumLockedVmaPages, Option.isSome]
theorem NoDupVmas_append (l : List VmaEntry) (a : VmaEntry) (h : NoDupVmas l) (h2 : ∀ x ∈ l, x.vmaId ≠ a.vmaId) : NoDupVmas (l ++ [a]) := by
  induction l <;> first | grind [NoDupVmas] | grind (splits := 20) [NoDupVmas, Option.isSome]
theorem NoDupVmas_cat_vmaId (l m : List VmaEntry) : NoDupVmas (l ++ m) ↔ NoDupVmas l ∧ NoDupVmas m ∧ ∀ x ∈ l, ∀ y ∈ m, x.vmaId ≠ y.vmaId := by
  induction l <;> first | grind [NoDupVmas] | grind (splits := 20) [NoDupVmas, Option.isSome]
theorem findVma_gs (vid : Nat) (l : List VmaEntry) (x : VmaEntry) (h : findVma vid l = some x) : x ∈ l ∧ (x.vmaId == vid) := by
  induction l <;> first | grind [findVma] | grind (splits := 20) [findVma, Option.isSome]
theorem findVma_gn (vid : Nat) (l : List VmaEntry) (h : findVma vid l = none) : ∀ x ∈ l, ¬(x.vmaId == vid) := by
  induction l <;> first | grind [findVma] | grind (splits := 20) [findVma, Option.isSome]
theorem sumLockedVmaPages_app_add  (l m : List VmaEntry) : sumLockedVmaPages  (l ++ m) = sumLockedVmaPages  l + sumLockedVmaPages  m := by
  induction l <;> first | grind [sumLockedVmaPages] | grind (splits := 20) [sumLockedVmaPages, Option.isSome]
theorem NoDupVmas_n_hh (l : List VmaEntry) : (NoDupVmas l) ↔ (l.map (·.vmaId)).Nodup := by
  induction l with
  | nil => simp [NoDupVmas]
  | cons a0 t ih => simp only [NoDupVmas, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupVmas_ap_id (a : VmaEntry) (l : List VmaEntry) (h : NoDupVmas l) (h2 : ∀ x ∈ l, x.vmaId ≠ a.vmaId) : NoDupVmas (l ++ [a]) := by
  rw [NoDupVmas_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updVma_vmaId_s_hh (vid : Nat) (fn : VmaEntry → VmaEntry) (l : List VmaEntry) (hf_fn : ∀ x, (fn x).vmaId = x.vmaId) : ((updVma vid fn l).map (·.vmaId)).Sublist (l.map (·.vmaId)) := by
  induction l with
  | nil => simp [updVma]
  | cons a0 t ih =>
    simp only [updVma, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupVmas_updVma_id (vid : Nat) (fn : VmaEntry → VmaEntry) (l : List VmaEntry) (hf_fn : ∀ x, (fn x).vmaId = x.vmaId) (h : NoDupVmas l) : NoDupVmas (updVma vid fn l) := by
  rw [NoDupVmas_n_hh] at h ⊢; exact h.sublist (updVma_vmaId_s_hh vid fn l hf_fn)
theorem sumLockedVmaPages_findVma_fle  (k0 : Nat) (l0 : List VmaEntry) (e0 : VmaEntry) (h : findVma k0 l0 = some e0) : (if e0.locked then e0.pages else 0) ≤ sumLockedVmaPages l0 := by
  induction l0 with
  | nil => simp [findVma] at h
  | cons a0 t0 ih =>
    simp only [findVma] at h; split at h
    · cases h; simp only [sumLockedVmaPages]; omega
    · have := ih h; simp only [sumLockedVmaPages]; omega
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
theorem NoDupVmas_VmaEntry_vmaId_uq_hh (l : List VmaEntry) (hn : NoDupVmas l) (x y : VmaEntry) (hx : x ∈ l) (hy : y ∈ l) (e : x.vmaId = y.vmaId) : x = y := by
  rw [NoDupVmas_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updVma_yw (vid0 : Nat) (fn0 : VmaEntry → VmaEntry) (l : List VmaEntry) (x : VmaEntry) (h : x ∈ updVma vid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.vmaId = vid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updVma] at h
  | cons a0 t ih => simp only [updVma] at h; grind
theorem updVma_yz_hh (vid0 : Nat) (fn0 : VmaEntry → VmaEntry) (l : List VmaEntry) (h : ∀ y ∈ l, y.vmaId ≠ vid0) : updVma vid0 fn0 l = l := by
  induction l with
  | nil => simp [updVma]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updVma, *]
theorem updVma_vmaId_yk_hh (vid0 : Nat) (fn0 : VmaEntry → VmaEntry) (l : List VmaEntry) (hf : ∀ y, (fn0 y).vmaId = y.vmaId) (hn : (l.map (·.vmaId)).Nodup) (x : VmaEntry) (h : x ∈ updVma vid0 fn0 l) : (x ∈ l ∧ x.vmaId ≠ vid0) ∨ ∃ y ∈ l, y.vmaId = vid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updVma] at h
  | cons a0 t ih => have hz := updVma_yz_hh vid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updVma] at h; grind
theorem sumLockedVmaPages_updVma_ym_hh  (vid0 : Nat) (fn0 : VmaEntry → VmaEntry) (l : List VmaEntry) (e : VmaEntry) (hn : (l.map (·.vmaId)).Nodup) (hm : e ∈ l) (hk : e.vmaId = vid0) : sumLockedVmaPages  (updVma vid0 fn0 l) + sumLockedVmaPages  [e] = sumLockedVmaPages  l + sumLockedVmaPages  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updVma_yz_hh vid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updVma, sumLockedVmaPages, w, hk]; try omega
    · have := i g; have c : ¬ (a0.vmaId = vid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updVma, sumLockedVmaPages, c] at *; omega
theorem sumLockedVmaPages_updVma_NoDupVmas_yp_hh  (vid0 : Nat) (fn0 : VmaEntry → VmaEntry) (l : List VmaEntry) (e : VmaEntry) (hn : NoDupVmas l) (hm : e ∈ l) (hk : e.vmaId = vid0) : sumLockedVmaPages  (updVma vid0 fn0 l) + sumLockedVmaPages  [e] = sumLockedVmaPages  l + sumLockedVmaPages  [fn0 e] := by
  rw [NoDupVmas_n_hh] at hn; exact sumLockedVmaPages_updVma_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumLockedVmaPages_updVma_NoDupVmas_yp_hh => sumLockedVmaPages  (updVma vid0 fn0 l), e ∈ l
theorem updVma_NoDupVmas_ye_hh (vid0 : Nat) (fn0 : VmaEntry → VmaEntry) (l : List VmaEntry) (e x : VmaEntry) (hf : ∀ y, (fn0 y).vmaId = y.vmaId) (hn : NoDupVmas l) (hm : e ∈ l) (hk : e.vmaId = vid0) (h : x ∈ updVma vid0 fn0 l) : (x ∈ l ∧ x.vmaId ≠ vid0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupVmas_n_hh] at q
  rcases updVma_vmaId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupVmas_VmaEntry_vmaId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updVma_NoDupVmas_ye_hh => x ∈ updVma vid0 fn0 l, e ∈ l
theorem updVma_NoDupVmas_yk (vid0 : Nat) (fn0 : VmaEntry → VmaEntry) (l : List VmaEntry) (hf : ∀ y, (fn0 y).vmaId = y.vmaId) (hn : NoDupVmas l) (x : VmaEntry) (h : x ∈ updVma vid0 fn0 l) : (x ∈ l ∧ x.vmaId ≠ vid0) ∨ ∃ y ∈ l, y.vmaId = vid0 ∧ x = fn0 y := by
  rw [NoDupVmas_n_hh] at hn; exact updVma_vmaId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findVma_pk_hh (vid0 : Nat) (l : List VmaEntry) (e : VmaEntry) (h : findVma vid0 l = some e) : e ∈ l ∧ (e.vmaId == vid0) := by
  induction l generalizing e with
  | nil => simp [findVma] at h
  | cons a0 t ih => first | grind [findVma] | (simp only [findVma] at h; (repeat' split at h) <;> grind)
grind_pattern findVma_pk_hh => findVma vid0 l, some e
theorem findVma_pk (vid0 : Nat) (l : List VmaEntry) (e : VmaEntry) (h : findVma vid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findVma] at h
  | cons a0 t ih => first | grind [findVma] | (simp only [findVma] at h; (repeat' split at h) <;> grind)
theorem sumLockedVmaPages_ml_hh  (l : List VmaEntry) (e : VmaEntry) (h : e ∈ l) : sumLockedVmaPages  [e] ≤ sumLockedVmaPages  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumLockedVmaPages]; omega
                    · have := ih g; simp only [sumLockedVmaPages] at *; omega
grind_pattern sumLockedVmaPages_ml_hh => sumLockedVmaPages  l, e ∈ l
--auto

theorem foz (j k : Nat) (f : VmaEntry → VmaEntry) (hf : ∀ x, (f x).vmaId = x.vmaId) (l : List VmaEntry) (h : j ≠ k) : findVma j (updVma k f l) = findVma j l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updVma]; split
                   · rename_i c; simp only [beq_iff_eq] at c; have z : ¬ (a.vmaId == j) = true := by simp only [beq_iff_eq]; exact fun z => h (z.symm.trans c)
                     simp only [findVma, hf, if_neg z]
                   · simp only [findVma, ih]
theorem fqz (k : Nat) (f : VmaEntry → VmaEntry) (hf : ∀ x, (f x).vmaId = x.vmaId) (l : List VmaEntry) (e : VmaEntry) (h : findVma k l = some e) : findVma k (updVma k f l) = some (f e) := by
  induction l with
  | nil => simp [findVma] at h
  | cons a t ih => simp only [findVma] at h; simp only [updVma]; split at h
                   · rename_i c; rw [if_pos c]; have h := Option.some.inj h; subst h; simp only [findVma, hf, if_pos c]
                   · rename_i c; rw [if_neg c]; simp only [findVma, if_neg c]; exact ih h
--nohint foz
--nohint fqz

theorem fmz (k : Nat) (l : List VmaEntry) (v : VmaEntry) (h : findVma k l = some v) : v ∈ l ∧ v.vmaId = k := by
  induction l with
  | nil => simp [findVma] at h
  | cons a t ih => simp only [findVma] at h; split at h
                   · rename_i c; cases h; exact ⟨by simp, by simpa using c⟩
                   · have := ih h; exact ⟨by simp [this.1], this.2⟩
theorem apz (k : Nat) (a v : VmaEntry) (l : List VmaEntry) (h : findVma k l = some v) : findVma k (l ++ [a]) = some v := by
  induction l with
  | nil => simp [findVma] at h
  | cons b t ih => simp only [List.cons_append, findVma] at h ⊢; split at h
                   · rename_i c; rw [if_pos c]; exact h
                   · rename_i c; rw [if_neg c]; exact ih h
theorem fzz (s : MlockState) (op : MlockOp) (k : Nat) (v : VmaEntry) (hv : ValidMlock s) (hp : v.mapped = false) (h : findVma k s.vmas = some v) : findVma k (stepMlock s op).vmas = some v := by
  have hm := fmz _ _ _ h
  cases op <;> simp only [stepMlock] <;> (repeat' split) <;> first | exact h | exact apz _ _ _ _ h | (refine (foz _ _ _ (by intro _; rfl) _ ?_).trans h; intro e; subst e; simp_all; done) | (simp only [findVma]; split <;> simp_all; done) | (simp only [ValidMlock] at hv; grind [findVma])
--nohint fmz
--nohint apz
--nohint fzz

set_option maxHeartbeats 0 in
theorem step_ok (s : MlockState) (op : MlockOp) (h : ValidMlock s) : ValidMlock (stepMlock s op) := by
  have hv0 := h
  simp only [ValidMlock] at h
  cases op <;> (try simp only [stepMlock]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMlock]); (repeat' apply And.intro)))
  · omega
  · grind []
  · grind [NoDupVmas, NoDupVmas_append, NoDupVmas_cat_vmaId, NoDupVmas_ap_id]
  · grind []
  · grind [sumLockedVmaPages, sumLockedVmaPages_append, sumLockedVmaPages_app_add]
  · omega
  · omega
  · omega
  · omega
  · grind []
  · grind [NoDupVmas, NoDupVmas_append, NoDupVmas_cat_vmaId, NoDupVmas_ap_id]
  · grind []
  · grind [sumLockedVmaPages, sumLockedVmaPages_append, sumLockedVmaPages_app_add]
  · omega
  · omega
  · omega
  · omega
  · grind [findVma, updVma, NoDupVmas, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, updVma_length, NoDupVmas_updVma, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, NoDupVmas_ap_id, NoDupVmas_updVma_id, updVma_yw, updVma_NoDupVmas_yk, findVma_pk]
  · grind [findVma, updVma, findVma_mem, findVma_none, findVma_isNone, updVma_mem, updVma_same, updVma_other, updVma_length, findVma_gs, findVma_gn, updVma_yw, findVma_pk]
  · grind [findVma, updVma, sumLockedVmaPages, findVma_mem, findVma_none, findVma_isNone, updVma_mem, updVma_same, updVma_other, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, sumLockedVmaPages_append, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, sumLockedVmaPages_findVma_fle, updVma_yw, findVma_pk]
  · omega
  · omega
  · omega
  · omega
  · grind [findVma, updVma, NoDupVmas, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, updVma_length, NoDupVmas_updVma, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, NoDupVmas_ap_id, NoDupVmas_updVma_id, updVma_yw, updVma_NoDupVmas_yk, findVma_pk]
  · grind [findVma, updVma, findVma_mem, findVma_none, findVma_isNone, updVma_mem, updVma_same, updVma_other, updVma_length, findVma_gs, findVma_gn, updVma_yw, findVma_pk]
  · grind [findVma, updVma, sumLockedVmaPages, findVma_mem, findVma_none, findVma_isNone, updVma_mem, updVma_same, updVma_other, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, sumLockedVmaPages_append, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, sumLockedVmaPages_findVma_fle, updVma_yw, findVma_pk]
  · omega
  · omega
  · grind [findVma, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, findVma_gs, findVma_gn, sumLockedVmaPages_findVma_fle, findVma_pk]
  · omega
  · grind [findVma, updVma, NoDupVmas, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, updVma_length, NoDupVmas_updVma, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, NoDupVmas_ap_id, NoDupVmas_updVma_id, updVma_yw, updVma_NoDupVmas_yk, findVma_pk]
  · grind [findVma, updVma, findVma_mem, findVma_none, findVma_isNone, updVma_mem, updVma_same, updVma_other, updVma_length, findVma_gs, findVma_gn, updVma_yw, findVma_pk]
  · grind [findVma, updVma, sumLockedVmaPages, findVma_mem, findVma_none, findVma_isNone, updVma_mem, updVma_same, updVma_other, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, sumLockedVmaPages_append, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, sumLockedVmaPages_findVma_fle, updVma_yw, findVma_pk]
  · omega
  · omega
  · grind [findVma, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, findVma_gs, findVma_gn, sumLockedVmaPages_findVma_fle, findVma_pk]
  · omega
  · grind [findVma, updVma, NoDupVmas, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, updVma_length, NoDupVmas_updVma, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, NoDupVmas_ap_id, NoDupVmas_updVma_id, updVma_yw, updVma_NoDupVmas_yk, findVma_pk]
  · grind [findVma, updVma, findVma_mem, findVma_none, findVma_isNone, updVma_mem, updVma_same, updVma_other, updVma_length, findVma_gs, findVma_gn, updVma_yw, findVma_pk]
  · grind [findVma, updVma, sumLockedVmaPages, findVma_mem, findVma_none, findVma_isNone, updVma_mem, updVma_same, updVma_other, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, sumLockedVmaPages_append, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, sumLockedVmaPages_findVma_fle, updVma_yw, findVma_pk]
  · omega
  · omega
  · omega
theorem run_ok (ops : List MlockOp) : ∀ s, ValidMlock s → ValidMlock (runMlock s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidMlock (initMlock ) := by
  first | (simp [ValidMlock, initMlock, findVma, updVma, sumLockedVmaPages, NoDupVmas, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, NoDupVmas_updVma, sumLockedVmaPages_append, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, NoDupVmas_ap_id, NoDupVmas_updVma_id, sumLockedVmaPages_findVma_fle, updVma_yw, updVma_NoDupVmas_yk, findVma_pk]; done) | grind [ValidMlock, initMlock, findVma, updVma, sumLockedVmaPages, NoDupVmas, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, NoDupVmas_updVma, sumLockedVmaPages_append, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, NoDupVmas_ap_id, NoDupVmas_updVma_id, sumLockedVmaPages_findVma_fle, updVma_yw, updVma_NoDupVmas_yk, findVma_pk] | (simp [ValidMlock, initMlock, findVma, updVma, sumLockedVmaPages, NoDupVmas, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, NoDupVmas_updVma, sumLockedVmaPages_append, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, NoDupVmas_ap_id, NoDupVmas_updVma_id, sumLockedVmaPages_findVma_fle, updVma_yw, updVma_NoDupVmas_yk, findVma_pk]; omega)
theorem reach_ok  (ops : List MlockOp) : ValidMlock (runMlock (initMlock ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runMlock (initMlock ) ops

theorem fzr (k : Nat) (v : VmaEntry) (hp : v.mapped = false) (ops : List MlockOp) : ∀ s : MlockState, ValidMlock s → findVma k s.vmas = some v → findVma k (runMlock s ops).vmas = some v := by
  induction ops with
  | nil => intro s _ h; exact h
  | cons o r ih => intro s hv h; exact ih _ (step_ok s o hv) (fzz s o k v hv hp h)


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMlock, initMlock, findVma, updVma, sumLockedVmaPages, NoDupVmas, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, NoDupVmas_updVma, sumLockedVmaPages_append, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, NoDupVmas_ap_id, NoDupVmas_updVma_id, sumLockedVmaPages_findVma_fle, updVma_yw, updVma_NoDupVmas_yk, findVma_pk]; done) | grind [ValidMlock, initMlock, findVma, updVma, sumLockedVmaPages, NoDupVmas, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, NoDupVmas_updVma, sumLockedVmaPages_append, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, NoDupVmas_ap_id, NoDupVmas_updVma_id, sumLockedVmaPages_findVma_fle, updVma_yw, updVma_NoDupVmas_yk, findVma_pk] | (simp [ValidMlock, initMlock, findVma, updVma, sumLockedVmaPages, NoDupVmas, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, NoDupVmas_updVma, sumLockedVmaPages_append, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, NoDupVmas_ap_id, NoDupVmas_updVma_id, sumLockedVmaPages_findVma_fle, updVma_yw, updVma_NoDupVmas_yk, findVma_pk]; omega))
  · grind [ValidMlock, stepMlock, findVma, updVma, sumLockedVmaPages, NoDupVmas, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, NoDupVmas_updVma, sumLockedVmaPages_append, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, NoDupVmas_ap_id, NoDupVmas_updVma_id, sumLockedVmaPages_findVma_fle, updVma_yw, updVma_NoDupVmas_yk, findVma_pk]
  · grind [ValidMlock, stepMlock, findVma, updVma, sumLockedVmaPages, NoDupVmas, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, NoDupVmas_updVma, sumLockedVmaPages_append, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, NoDupVmas_ap_id, NoDupVmas_updVma_id, sumLockedVmaPages_findVma_fle, updVma_yw, updVma_NoDupVmas_yk, findVma_pk]
  · grind [ValidMlock, stepMlock, findVma, updVma, sumLockedVmaPages, NoDupVmas, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, NoDupVmas_updVma, sumLockedVmaPages_append, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, NoDupVmas_ap_id, NoDupVmas_updVma_id, sumLockedVmaPages_findVma_fle, updVma_yw, updVma_NoDupVmas_yk, findVma_pk]
  · (simp_all [findVma, updVma, sumLockedVmaPages, initMlock, stepMlock, runMlock, NoDupVmas, ValidMlock, mlockWitnessTrace, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, NoDupVmas_updVma, sumLockedVmaPages_append, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, NoDupVmas_ap_id, NoDupVmas_updVma_id, sumLockedVmaPages_findVma_fle, updVma_yw, updVma_NoDupVmas_yk, findVma_pk]; done)
  · (simp_all [findVma, updVma, sumLockedVmaPages, initMlock, stepMlock, runMlock, NoDupVmas, ValidMlock, mlockWitnessTrace, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, NoDupVmas_updVma, sumLockedVmaPages_append, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, NoDupVmas_ap_id, NoDupVmas_updVma_id, sumLockedVmaPages_findVma_fle, updVma_yw, updVma_NoDupVmas_yk, findVma_pk]; done)
  · (simp_all [findVma, updVma, sumLockedVmaPages, initMlock, stepMlock, runMlock, NoDupVmas, ValidMlock, mlockWitnessTrace, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, NoDupVmas_updVma, sumLockedVmaPages_append, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, NoDupVmas_ap_id, NoDupVmas_updVma_id, sumLockedVmaPages_findVma_fle, updVma_yw, updVma_NoDupVmas_yk, findVma_pk]; done)
  · (simp_all [findVma, updVma, sumLockedVmaPages, initMlock, stepMlock, runMlock, NoDupVmas, ValidMlock, mlockWitnessTrace, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, NoDupVmas_updVma, sumLockedVmaPages_append, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, NoDupVmas_ap_id, NoDupVmas_updVma_id, sumLockedVmaPages_findVma_fle, updVma_yw, updVma_NoDupVmas_yk, findVma_pk]; done)
  · (simp_all [findVma, updVma, sumLockedVmaPages, initMlock, stepMlock, runMlock, NoDupVmas, ValidMlock, mlockWitnessTrace, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, NoDupVmas_updVma, sumLockedVmaPages_append, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, NoDupVmas_ap_id, NoDupVmas_updVma_id, sumLockedVmaPages_findVma_fle, updVma_yw, updVma_NoDupVmas_yk, findVma_pk]; done)
  · rename_i A0 A1 A2 A3 A4 A5 A6
    exact fzr _ _ A6 A1 A0 A4 A5
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findVma, updVma, sumLockedVmaPages, NoDupVmas, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, NoDupVmas_updVma, sumLockedVmaPages_append, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, NoDupVmas_ap_id, NoDupVmas_updVma_id, sumLockedVmaPages_findVma_fle, updVma_yw, updVma_NoDupVmas_yk, findVma_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMlock]) <;> (repeat' split) <;> first | rfl | grind [findVma, updVma, sumLockedVmaPages, NoDupVmas, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, NoDupVmas_updVma, sumLockedVmaPages_append, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, NoDupVmas_ap_id, NoDupVmas_updVma_id, sumLockedVmaPages_findVma_fle, updVma_yw, updVma_NoDupVmas_yk, findVma_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findVma, updVma, sumLockedVmaPages, NoDupVmas, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, NoDupVmas_updVma, sumLockedVmaPages_append, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, NoDupVmas_ap_id, NoDupVmas_updVma_id, sumLockedVmaPages_findVma_fle, updVma_yw, updVma_NoDupVmas_yk, findVma_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMlock]) <;> (repeat' split) <;> first | rfl | grind [findVma, updVma, sumLockedVmaPages, NoDupVmas, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, NoDupVmas_updVma, sumLockedVmaPages_append, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, NoDupVmas_ap_id, NoDupVmas_updVma_id, sumLockedVmaPages_findVma_fle, updVma_yw, updVma_NoDupVmas_yk, findVma_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findVma, updVma, sumLockedVmaPages, NoDupVmas, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, NoDupVmas_updVma, sumLockedVmaPages_append, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, NoDupVmas_ap_id, NoDupVmas_updVma_id, sumLockedVmaPages_findVma_fle, updVma_yw, updVma_NoDupVmas_yk, findVma_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMlock]) <;> (repeat' split) <;> first | rfl | grind [findVma, updVma, sumLockedVmaPages, NoDupVmas, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, NoDupVmas_updVma, sumLockedVmaPages_append, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, NoDupVmas_ap_id, NoDupVmas_updVma_id, sumLockedVmaPages_findVma_fle, updVma_yw, updVma_NoDupVmas_yk, findVma_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findVma, updVma, sumLockedVmaPages, NoDupVmas, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, NoDupVmas_updVma, sumLockedVmaPages_append, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, NoDupVmas_ap_id, NoDupVmas_updVma_id, sumLockedVmaPages_findVma_fle, updVma_yw, updVma_NoDupVmas_yk, findVma_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMlock]) <;> (repeat' split) <;> first | rfl | grind [findVma, updVma, sumLockedVmaPages, NoDupVmas, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, NoDupVmas_updVma, sumLockedVmaPages_append, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, NoDupVmas_ap_id, NoDupVmas_updVma_id, sumLockedVmaPages_findVma_fle, updVma_yw, updVma_NoDupVmas_yk, findVma_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findVma, updVma, sumLockedVmaPages, NoDupVmas, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, NoDupVmas_updVma, sumLockedVmaPages_append, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, NoDupVmas_ap_id, NoDupVmas_updVma_id, sumLockedVmaPages_findVma_fle, updVma_yw, updVma_NoDupVmas_yk, findVma_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMlock]) <;> (repeat' split) <;> first | rfl | grind [findVma, updVma, sumLockedVmaPages, NoDupVmas, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, NoDupVmas_updVma, sumLockedVmaPages_append, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, NoDupVmas_ap_id, NoDupVmas_updVma_id, sumLockedVmaPages_findVma_fle, updVma_yw, updVma_NoDupVmas_yk, findVma_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findVma, updVma, sumLockedVmaPages, NoDupVmas, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, NoDupVmas_updVma, sumLockedVmaPages_append, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, NoDupVmas_ap_id, NoDupVmas_updVma_id, sumLockedVmaPages_findVma_fle, updVma_yw, updVma_NoDupVmas_yk, findVma_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMlock]) <;> (repeat' split) <;> first | rfl | grind [findVma, updVma, sumLockedVmaPages, NoDupVmas, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, NoDupVmas_updVma, sumLockedVmaPages_append, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, NoDupVmas_ap_id, NoDupVmas_updVma_id, sumLockedVmaPages_findVma_fle, updVma_yw, updVma_NoDupVmas_yk, findVma_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findVma, updVma, sumLockedVmaPages, NoDupVmas, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, NoDupVmas_updVma, sumLockedVmaPages_append, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, NoDupVmas_ap_id, NoDupVmas_updVma_id, sumLockedVmaPages_findVma_fle, updVma_yw, updVma_NoDupVmas_yk, findVma_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMlock]) <;> (repeat' split) <;> first | rfl | grind [findVma, updVma, sumLockedVmaPages, NoDupVmas, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, NoDupVmas_updVma, sumLockedVmaPages_append, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, NoDupVmas_ap_id, NoDupVmas_updVma_id, sumLockedVmaPages_findVma_fle, updVma_yw, updVma_NoDupVmas_yk, findVma_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findVma, updVma, sumLockedVmaPages, NoDupVmas, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, NoDupVmas_updVma, sumLockedVmaPages_append, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, NoDupVmas_ap_id, NoDupVmas_updVma_id, sumLockedVmaPages_findVma_fle, updVma_yw, updVma_NoDupVmas_yk, findVma_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMlock]) <;> (repeat' split) <;> first | rfl | grind [findVma, updVma, sumLockedVmaPages, NoDupVmas, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumLockedVmaPages_updVma, sumLockedVmaPages_findVma_le, updVma_length, NoDupVmas_updVma, sumLockedVmaPages_append, NoDupVmas_append, NoDupVmas_cat_vmaId, findVma_gs, findVma_gn, sumLockedVmaPages_app_add, NoDupVmas_ap_id, NoDupVmas_updVma_id, sumLockedVmaPages_findVma_fle, updVma_yw, updVma_NoDupVmas_yk, findVma_pk]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
