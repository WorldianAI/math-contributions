/-
  AutoPrize (autoprize.org), problem linux-mm-mlock-rlimit-memlock-mcl-future-budget-safety
  Accepted 2026-12-31, proof id 60052, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findMlockVma_mem (k : Nat) (l : List MlockVma) (e : MlockVma) (h : findMlockVma k l = some e) : e ∈ l ∧ e.id = k := by
  induction l <;> first | grind [findMlockVma] | grind (splits := 20) [findMlockVma, Option.isSome]
theorem findMlockVma_none (k : Nat) (l : List MlockVma) (h : findMlockVma k l = none) : ∀ e ∈ l, e.id ≠ k := by
  induction l <;> first | grind [findMlockVma] | grind (splits := 20) [findMlockVma, Option.isSome]
theorem findMlockVma_isNone (k : Nat) (l : List MlockVma) (h : (findMlockVma k l).isSome = false) : findMlockVma k l = none := by
  induction l <;> first | grind [findMlockVma, Option.isSome] | grind (splits := 20) [findMlockVma, Option.isSome, Option.isSome]
theorem findMlockVma_uniq (l : List MlockVma) (e : MlockVma) (hn : NoDupMlockVmas l) (h : e ∈ l) : findMlockVma e.id l = some e := by
  induction l <;> first | grind [findMlockVma, NoDupMlockVmas] | grind (splits := 20) [findMlockVma, NoDupMlockVmas, Option.isSome]
theorem updMlockVma_mem (k : Nat) (fn : MlockVma → MlockVma) (l : List MlockVma) (x : MlockVma) (h : x ∈ updMlockVma k fn l) : x ∈ l ∨ ∃ e, findMlockVma k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findMlockVma, updMlockVma] | grind (splits := 20) [findMlockVma, updMlockVma, Option.isSome]
theorem updMlockVma_same (k : Nat) (fn : MlockVma → MlockVma) (l : List MlockVma) (hf : ∀ e, (fn e).id = e.id) : findMlockVma k (updMlockVma k fn l) = (findMlockVma k l).map fn := by
  induction l <;> first | grind [findMlockVma, updMlockVma] | grind (splits := 20) [findMlockVma, updMlockVma, Option.isSome]
theorem updMlockVma_other (k j : Nat) (fn : MlockVma → MlockVma) (l : List MlockVma) (hf : ∀ e, (fn e).id = e.id) (h : j ≠ k) : findMlockVma j (updMlockVma k fn l) = findMlockVma j l := by
  induction l <;> first | grind [findMlockVma, updMlockVma] | grind (splits := 20) [findMlockVma, updMlockVma, Option.isSome]
theorem updMlockVma_memk (k : Nat) (fn : MlockVma → MlockVma) (l : List MlockVma) (x : MlockVma) (hf : ∀ e, (fn e).id = e.id) (hn : NoDupMlockVmas l) (h : x ∈ updMlockVma k fn l) : (x ∈ l ∧ x.id ≠ k) ∨ ∃ e, findMlockVma k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findMlockVma, updMlockVma, NoDupMlockVmas, updMlockVma_mem, findMlockVma_mem] | grind (splits := 20) [findMlockVma, updMlockVma, NoDupMlockVmas, updMlockVma_mem, findMlockVma_mem, Option.isSome]
theorem sumLockedPages_updMlockVma (k : Nat) (fn : MlockVma → MlockVma) (l : List MlockVma) (e : MlockVma) (h : findMlockVma k l = some e) : sumLockedPages (updMlockVma k fn l) + ((if e.locked then e.nrPages else 0)) = sumLockedPages l + ((if (fn e).locked then (fn e).nrPages else 0)) := by
  induction l <;> first | grind [findMlockVma, updMlockVma, sumLockedPages] | grind (splits := 20) [findMlockVma, updMlockVma, sumLockedPages, Option.isSome]
theorem countLockedVmas_updMlockVma (k : Nat) (fn : MlockVma → MlockVma) (l : List MlockVma) (e : MlockVma) (h : findMlockVma k l = some e) : countLockedVmas (updMlockVma k fn l) + ((if e.locked then 1 else 0)) = countLockedVmas l + ((if (fn e).locked then 1 else 0)) := by
  induction l <;> first | grind [findMlockVma, updMlockVma, countLockedVmas] | grind (splits := 20) [findMlockVma, updMlockVma, countLockedVmas, Option.isSome]
theorem sumLockedPages_findMlockVma_le (k : Nat) (l : List MlockVma) (e : MlockVma) (h : findMlockVma k l = some e) : ((if e.locked then e.nrPages else 0)) ≤ sumLockedPages l := by
  induction l <;> first | grind [findMlockVma, sumLockedPages] | grind (splits := 20) [findMlockVma, sumLockedPages, Option.isSome]
theorem countLockedVmas_findMlockVma_le (k : Nat) (l : List MlockVma) (e : MlockVma) (h : findMlockVma k l = some e) : ((if e.locked then 1 else 0)) ≤ countLockedVmas l := by
  induction l <;> first | grind [findMlockVma, countLockedVmas] | grind (splits := 20) [findMlockVma, countLockedVmas, Option.isSome]
theorem updMlockVma_length (k : Nat) (fn : MlockVma → MlockVma) (l : List MlockVma) : (updMlockVma k fn l).length = l.length := by
  induction l <;> first | grind [updMlockVma] | grind (splits := 20) [updMlockVma, Option.isSome]
theorem NoDupMlockVmas_updMlockVma (k : Nat) (fn : MlockVma → MlockVma) (l : List MlockVma) (hf : ∀ e, (fn e).id = e.id) (h : NoDupMlockVmas l) : NoDupMlockVmas (updMlockVma k fn l) := by
  induction l <;> first | grind [updMlockVma, NoDupMlockVmas, findMlockVma_mem, updMlockVma_mem] | grind (splits := 20) [updMlockVma, NoDupMlockVmas, findMlockVma_mem, updMlockVma_mem, Option.isSome]
theorem sumLockedPages_append (l m : List MlockVma) : sumLockedPages (l ++ m) = sumLockedPages l + sumLockedPages m := by
  induction l <;> first | grind [sumLockedPages] | grind (splits := 20) [sumLockedPages, Option.isSome]
theorem countLockedVmas_append (l m : List MlockVma) : countLockedVmas (l ++ m) = countLockedVmas l + countLockedVmas m := by
  induction l <;> first | grind [countLockedVmas] | grind (splits := 20) [countLockedVmas, Option.isSome]
theorem NoDupMlockVmas_append (l : List MlockVma) (a : MlockVma) (h : NoDupMlockVmas l) (h2 : ∀ x ∈ l, x.id ≠ a.id) : NoDupMlockVmas (l ++ [a]) := by
  induction l <;> first | grind [NoDupMlockVmas] | grind (splits := 20) [NoDupMlockVmas, Option.isSome]
theorem unlockAllVmas_len_le  (l : List MlockVma) : (unlockAllVmas  l).length ≤ l.length := by
  induction l <;> first | grind [unlockAllVmas] | grind (splits := 20) [unlockAllVmas, Option.isSome]
theorem unlockAllVmas_len_eq  (l : List MlockVma) : (unlockAllVmas  l).length = l.length := by
  induction l <;> first | grind [unlockAllVmas] | grind (splits := 20) [unlockAllVmas, Option.isSome]
theorem sumLockedPages_unlockAllVmas_le  (l : List MlockVma) : sumLockedPages (unlockAllVmas  l) ≤ sumLockedPages l := by
  induction l <;> first | grind [unlockAllVmas, sumLockedPages] | grind (splits := 20) [unlockAllVmas, sumLockedPages, Option.isSome]
theorem countLockedVmas_unlockAllVmas_le  (l : List MlockVma) : countLockedVmas (unlockAllVmas  l) ≤ countLockedVmas l := by
  induction l <;> first | grind [unlockAllVmas, countLockedVmas] | grind (splits := 20) [unlockAllVmas, countLockedVmas, Option.isSome]
theorem unlockAllVmas_key  (l : List MlockVma) (x : MlockVma) (h : x ∈ unlockAllVmas  l) : ∃ y ∈ l, y.id = x.id := by
  induction l <;> first | grind [unlockAllVmas] | grind (splits := 20) [unlockAllVmas, Option.isSome]
theorem NoDupMlockVmas_unlockAllVmas_p  (l : List MlockVma) (h : NoDupMlockVmas l) : NoDupMlockVmas (unlockAllVmas  l) := by
  induction l <;> first | grind [unlockAllVmas, NoDupMlockVmas, unlockAllVmas_key] | grind (splits := 20) [unlockAllVmas, NoDupMlockVmas, unlockAllVmas_key, Option.isSome]
theorem NoDupMlockVmas_cat_id (l m : List MlockVma) : NoDupMlockVmas (l ++ m) ↔ NoDupMlockVmas l ∧ NoDupMlockVmas m ∧ ∀ x ∈ l, ∀ y ∈ m, x.id ≠ y.id := by
  induction l <;> first | grind [NoDupMlockVmas] | grind (splits := 20) [NoDupMlockVmas, Option.isSome]
theorem findMlockVma_gs (id : Nat) (l : List MlockVma) (x : MlockVma) (h : findMlockVma id l = some x) : x ∈ l ∧ (x.id == id) := by
  induction l <;> first | grind [findMlockVma] | grind (splits := 20) [findMlockVma, Option.isSome]
theorem findMlockVma_gn (id : Nat) (l : List MlockVma) (h : findMlockVma id l = none) : ∀ x ∈ l, ¬(x.id == id) := by
  induction l <;> first | grind [findMlockVma] | grind (splits := 20) [findMlockVma, Option.isSome]
theorem sumLockedPages_app_add  (l m : List MlockVma) : sumLockedPages  (l ++ m) = sumLockedPages  l + sumLockedPages  m := by
  induction l <;> first | grind [sumLockedPages] | grind (splits := 20) [sumLockedPages, Option.isSome]
theorem countLockedVmas_app_add  (l m : List MlockVma) : countLockedVmas  (l ++ m) = countLockedVmas  l + countLockedVmas  m := by
  induction l <;> first | grind [countLockedVmas] | grind (splits := 20) [countLockedVmas, Option.isSome]
theorem NoDupMlockVmas_n_hh (l : List MlockVma) : (NoDupMlockVmas l) ↔ (l.map (·.id)).Nodup := by
  induction l with
  | nil => simp [NoDupMlockVmas]
  | cons a0 t ih => simp only [NoDupMlockVmas, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupMlockVmas_ap_id (a : MlockVma) (l : List MlockVma) (h : NoDupMlockVmas l) (h2 : ∀ x ∈ l, x.id ≠ a.id) : NoDupMlockVmas (l ++ [a]) := by
  rw [NoDupMlockVmas_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updMlockVma_id_s_hh (id : Nat) (fn : MlockVma → MlockVma) (l : List MlockVma) (hf_fn : ∀ x, (fn x).id = x.id) : ((updMlockVma id fn l).map (·.id)).Sublist (l.map (·.id)) := by
  induction l with
  | nil => simp [updMlockVma]
  | cons a0 t ih =>
    simp only [updMlockVma, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupMlockVmas_updMlockVma_id (id : Nat) (fn : MlockVma → MlockVma) (l : List MlockVma) (hf_fn : ∀ x, (fn x).id = x.id) (h : NoDupMlockVmas l) : NoDupMlockVmas (updMlockVma id fn l) := by
  rw [NoDupMlockVmas_n_hh] at h ⊢; exact h.sublist (updMlockVma_id_s_hh id fn l hf_fn)
theorem unlockAllVmas_id_s_hh  (l : List MlockVma) : ((unlockAllVmas l).map (·.id)).Sublist (l.map (·.id)) := by
  induction l with
  | nil => simp [unlockAllVmas]
  | cons a0 t ih =>
    simp only [unlockAllVmas, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupMlockVmas_unlockAllVmas_id  (l : List MlockVma) (h : NoDupMlockVmas l) : NoDupMlockVmas (unlockAllVmas l) := by
  rw [NoDupMlockVmas_n_hh] at h ⊢; exact h.sublist (unlockAllVmas_id_s_hh  l)
theorem sumLockedPages_findMlockVma_fle  (k0 : Nat) (l0 : List MlockVma) (e0 : MlockVma) (h : findMlockVma k0 l0 = some e0) : (if e0.locked then e0.nrPages else 0) ≤ sumLockedPages l0 := by
  induction l0 with
  | nil => simp [findMlockVma] at h
  | cons a0 t0 ih =>
    simp only [findMlockVma] at h; split at h
    · cases h; simp only [sumLockedPages]; omega
    · have := ih h; simp only [sumLockedPages]; omega
theorem countLockedVmas_findMlockVma_fle  (k0 : Nat) (l0 : List MlockVma) (e0 : MlockVma) (h : findMlockVma k0 l0 = some e0) : (if e0.locked then 1 else 0) ≤ countLockedVmas l0 := by
  induction l0 with
  | nil => simp [findMlockVma] at h
  | cons a0 t0 ih =>
    simp only [findMlockVma] at h; split at h
    · cases h; simp only [countLockedVmas]; omega
    · have := ih h; simp only [countLockedVmas]; omega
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
theorem NoDupMlockVmas_MlockVma_id_uq_hh (l : List MlockVma) (hn : NoDupMlockVmas l) (x y : MlockVma) (hx : x ∈ l) (hy : y ∈ l) (e : x.id = y.id) : x = y := by
  rw [NoDupMlockVmas_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updMlockVma_yw (id0 : Nat) (fn0 : MlockVma → MlockVma) (l : List MlockVma) (x : MlockVma) (h : x ∈ updMlockVma id0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.id = id0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updMlockVma] at h
  | cons a0 t ih => simp only [updMlockVma] at h; grind
theorem updMlockVma_yz_hh (id0 : Nat) (fn0 : MlockVma → MlockVma) (l : List MlockVma) (h : ∀ y ∈ l, y.id ≠ id0) : updMlockVma id0 fn0 l = l := by
  induction l with
  | nil => simp [updMlockVma]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updMlockVma, *]
theorem updMlockVma_id_yk_hh (id0 : Nat) (fn0 : MlockVma → MlockVma) (l : List MlockVma) (hf : ∀ y, (fn0 y).id = y.id) (hn : (l.map (·.id)).Nodup) (x : MlockVma) (h : x ∈ updMlockVma id0 fn0 l) : (x ∈ l ∧ x.id ≠ id0) ∨ ∃ y ∈ l, y.id = id0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updMlockVma] at h
  | cons a0 t ih => have hz := updMlockVma_yz_hh id0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updMlockVma] at h; grind
theorem sumLockedPages_updMlockVma_ym_hh  (id0 : Nat) (fn0 : MlockVma → MlockVma) (l : List MlockVma) (e : MlockVma) (hn : (l.map (·.id)).Nodup) (hm : e ∈ l) (hk : e.id = id0) : sumLockedPages  (updMlockVma id0 fn0 l) + sumLockedPages  [e] = sumLockedPages  l + sumLockedPages  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updMlockVma_yz_hh id0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updMlockVma, sumLockedPages, w, hk]; try omega
    · have := i g; have c : ¬ (a0.id = id0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updMlockVma, sumLockedPages, c] at *; omega
theorem sumLockedPages_updMlockVma_NoDupMlockVmas_yp_hh  (id0 : Nat) (fn0 : MlockVma → MlockVma) (l : List MlockVma) (e : MlockVma) (hn : NoDupMlockVmas l) (hm : e ∈ l) (hk : e.id = id0) : sumLockedPages  (updMlockVma id0 fn0 l) + sumLockedPages  [e] = sumLockedPages  l + sumLockedPages  [fn0 e] := by
  rw [NoDupMlockVmas_n_hh] at hn; exact sumLockedPages_updMlockVma_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumLockedPages_updMlockVma_NoDupMlockVmas_yp_hh => sumLockedPages  (updMlockVma id0 fn0 l), e ∈ l
theorem countLockedVmas_updMlockVma_ym_hh  (id0 : Nat) (fn0 : MlockVma → MlockVma) (l : List MlockVma) (e : MlockVma) (hn : (l.map (·.id)).Nodup) (hm : e ∈ l) (hk : e.id = id0) : countLockedVmas  (updMlockVma id0 fn0 l) + countLockedVmas  [e] = countLockedVmas  l + countLockedVmas  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updMlockVma_yz_hh id0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updMlockVma, countLockedVmas, w, hk]; try omega
    · have := i g; have c : ¬ (a0.id = id0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updMlockVma, countLockedVmas, c] at *; omega
theorem countLockedVmas_updMlockVma_NoDupMlockVmas_yp_hh  (id0 : Nat) (fn0 : MlockVma → MlockVma) (l : List MlockVma) (e : MlockVma) (hn : NoDupMlockVmas l) (hm : e ∈ l) (hk : e.id = id0) : countLockedVmas  (updMlockVma id0 fn0 l) + countLockedVmas  [e] = countLockedVmas  l + countLockedVmas  [fn0 e] := by
  rw [NoDupMlockVmas_n_hh] at hn; exact countLockedVmas_updMlockVma_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countLockedVmas_updMlockVma_NoDupMlockVmas_yp_hh => countLockedVmas  (updMlockVma id0 fn0 l), e ∈ l
theorem updMlockVma_findMlockVma_fs (id0 : Nat) (fn0 : MlockVma → MlockVma) (l : List MlockVma) (hf : ∀ y, (fn0 y).id = y.id) : findMlockVma id0 (updMlockVma id0 fn0 l) = (findMlockVma id0 l).map fn0 := by
  induction l with
  | nil => simp [updMlockVma, findMlockVma]
  | cons a0 t ih => by_cases c : a0.id = id0 <;> simp [updMlockVma, findMlockVma, c, hf, ih]
theorem updMlockVma_findMlockVma_fo (id0 : Nat) (fn0 : MlockVma → MlockVma) (l : List MlockVma) (j : Nat) (hf : ∀ y, (fn0 y).id = y.id) (hj : j ≠ id0) : findMlockVma j (updMlockVma id0 fn0 l) = findMlockVma j l := by
  induction l with
  | nil => simp [updMlockVma, findMlockVma]
  | cons a0 t ih => by_cases c : a0.id = id0 <;> by_cases c2 : a0.id = j <;> first | (simp [updMlockVma, findMlockVma, c, c2, hf, ih]; done) | (simp [updMlockVma, findMlockVma, c, c2, hf, ih] <;> simp_all; done) | grind [updMlockVma, findMlockVma]
theorem updMlockVma_NoDupMlockVmas_yi_hh (id0 : Nat) (fn0 : MlockVma → MlockVma) (l : List MlockVma) (y : MlockVma) (hn : NoDupMlockVmas l) (h : y ∈ l) : (y ∈ updMlockVma id0 fn0 l ∧ y.id ≠ id0) ∨ (fn0 y ∈ updMlockVma id0 fn0 l ∧ y.id = id0) := by
  rw [NoDupMlockVmas_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updMlockVma_yz_hh id0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.id = id0
      · exact Or.inr ⟨by simp [updMlockVma, c], c⟩
      · exact Or.inl ⟨by simp [updMlockVma, c], c⟩
    · by_cases c : a0.id = id0
      · have e : y.id ≠ id0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updMlockVma, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updMlockVma, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updMlockVma, c, q.1], q.2⟩
grind_pattern updMlockVma_NoDupMlockVmas_yi_hh => updMlockVma id0 fn0 l, y ∈ l
theorem updMlockVma_NoDupMlockVmas_ye_hh (id0 : Nat) (fn0 : MlockVma → MlockVma) (l : List MlockVma) (e x : MlockVma) (hf : ∀ y, (fn0 y).id = y.id) (hn : NoDupMlockVmas l) (hm : e ∈ l) (hk : e.id = id0) (h : x ∈ updMlockVma id0 fn0 l) : (x ∈ l ∧ x.id ≠ id0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupMlockVmas_n_hh] at q
  rcases updMlockVma_id_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupMlockVmas_MlockVma_id_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updMlockVma_NoDupMlockVmas_ye_hh => x ∈ updMlockVma id0 fn0 l, e ∈ l
theorem updMlockVma_NoDupMlockVmas_yk (id0 : Nat) (fn0 : MlockVma → MlockVma) (l : List MlockVma) (hf : ∀ y, (fn0 y).id = y.id) (hn : NoDupMlockVmas l) (x : MlockVma) (h : x ∈ updMlockVma id0 fn0 l) : (x ∈ l ∧ x.id ≠ id0) ∨ ∃ y ∈ l, y.id = id0 ∧ x = fn0 y := by
  rw [NoDupMlockVmas_n_hh] at hn; exact updMlockVma_id_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findMlockVma_pk_hh (id0 : Nat) (l : List MlockVma) (e : MlockVma) (h : findMlockVma id0 l = some e) : e ∈ l ∧ (e.id == id0) := by
  induction l generalizing e with
  | nil => simp [findMlockVma] at h
  | cons a0 t ih => first | grind [findMlockVma] | (simp only [findMlockVma] at h; (repeat' split at h) <;> grind)
grind_pattern findMlockVma_pk_hh => findMlockVma id0 l, some e
theorem findMlockVma_pk (id0 : Nat) (l : List MlockVma) (e : MlockVma) (h : findMlockVma id0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findMlockVma] at h
  | cons a0 t ih => first | grind [findMlockVma] | (simp only [findMlockVma] at h; (repeat' split at h) <;> grind)
theorem sumLockedPages_ml_hh  (l : List MlockVma) (e : MlockVma) (h : e ∈ l) : sumLockedPages  [e] ≤ sumLockedPages  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumLockedPages]; omega
                    · have := ih g; simp only [sumLockedPages] at *; omega
grind_pattern sumLockedPages_ml_hh => sumLockedPages  l, e ∈ l
theorem countLockedVmas_ml_hh  (l : List MlockVma) (e : MlockVma) (h : e ∈ l) : countLockedVmas  [e] ≤ countLockedVmas  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countLockedVmas]; omega
                    · have := ih g; simp only [countLockedVmas] at *; omega
grind_pattern countLockedVmas_ml_hh => countLockedVmas  l, e ∈ l
theorem unlockAllVmas_mp_hh  (l : List MlockVma) : unlockAllVmas l = l.map (fun y => { y with locked := false }) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [unlockAllVmas, List.map_cons, ih]
theorem unlockAllVmas_mp_e_hh  (l : List MlockVma) (x : MlockVma) (h : x ∈ unlockAllVmas l) : ∃ y ∈ l, x = { y with locked := false } := by
  rw [unlockAllVmas_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern unlockAllVmas_mp_e_hh => x ∈ unlockAllVmas l
theorem sumLockedPages_unlockAllVmas_lx_hh   (l : List MlockVma) : sumLockedPages  (unlockAllVmas l) ≤ sumLockedPages  l := by
  induction l with
  | nil => simp [unlockAllVmas, sumLockedPages]
  | cons a0 t ih => simp only [unlockAllVmas, sumLockedPages]; (repeat' split) <;> simp_all [sumLockedPages] <;> omega
grind_pattern sumLockedPages_unlockAllVmas_lx_hh => sumLockedPages  (unlockAllVmas l)
theorem countLockedVmas_unlockAllVmas_lx_hh   (l : List MlockVma) : countLockedVmas  (unlockAllVmas l) ≤ countLockedVmas  l := by
  induction l with
  | nil => simp [unlockAllVmas, countLockedVmas]
  | cons a0 t ih => simp only [unlockAllVmas, countLockedVmas]; (repeat' split) <;> simp_all [countLockedVmas] <;> omega
grind_pattern countLockedVmas_unlockAllVmas_lx_hh => countLockedVmas  (unlockAllVmas l)
theorem NoDupMlockVmas_pw_hh (l : List MlockVma) : NoDupMlockVmas l ↔ l.Pairwise (fun uu vv => uu.id ≠ vv.id) := by
  induction l with
  | nil => simp [NoDupMlockVmas]
  | cons a t ih => first | (simp only [NoDupMlockVmas, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupMlockVmas]
    | cons c u =>
      simp only [NoDupMlockVmas] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupMlockVmas_sl_hh (l m : List MlockVma) (h : m.Sublist l) (h2 : NoDupMlockVmas l) : NoDupMlockVmas m := by
  rw [NoDupMlockVmas_pw_hh] at *; exact h2.sublist h
theorem NoDupMlockVmas_tail_sq (l : List MlockVma) (h : NoDupMlockVmas l) : NoDupMlockVmas l.tail := NoDupMlockVmas_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupMlockVmas_dropLast_sq (l : List MlockVma) (h : NoDupMlockVmas l) : NoDupMlockVmas l.dropLast := NoDupMlockVmas_sl_hh _ _ (List.dropLast_sublist _) h
--auto
theorem u1 (l : List MlockVma) : sumLockedPages (unlockAllVmas l) = 0 ∧ countLockedVmas (unlockAllVmas l) = 0 := by
  induction l with
  | nil => simp [unlockAllVmas, sumLockedPages, countLockedVmas]
  | cons a t ih => simp [unlockAllVmas, sumLockedPages, countLockedVmas, ih]
theorem cl (l : List MlockVma) : countLockedVmas l ≤ l.length := by
  induction l with
  | nil => simp [countLockedVmas]
  | cons a t ih => simp only [countLockedVmas, List.length_cons]; split <;> omega
theorem cu (k : Nat) (l : List MlockVma) (v : MlockVma) (e : findMlockVma k l = some v) (h : ¬ v.locked = true) : countLockedVmas (updMlockVma k (fun x => { x with locked := true }) l) = countLockedVmas l + 1 := by
  induction l with
  | nil => simp [findMlockVma] at e
  | cons a t ih => simp only [findMlockVma] at e; simp only [updMlockVma]; split at e
                   · cases e; rename_i c; simp [c, countLockedVmas, h]; omega
                   · rename_i c; have := ih e; simp [c, countLockedVmas] at *; omega
--nohint u1
--nohint cl
--nohint cu

set_option maxHeartbeats 0 in
theorem step_ok (s : MlockState) (op : MlockOp) (h : ValidMlock s) : ValidMlock (stepMlock s op) := by
  simp only [ValidMlock] at h
  cases op <;> (try simp only [stepMlock]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMlock]); (repeat' apply And.intro)))
  · grind [findMlockVma, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_gs, findMlockVma_gn, findMlockVma_pk]
  · grind [findMlockVma, NoDupMlockVmas, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_uniq, NoDupMlockVmas_append, NoDupMlockVmas_cat_id, findMlockVma_gs, findMlockVma_gn, NoDupMlockVmas_ap_id, findMlockVma_pk, NoDupMlockVmas_tail_sq, NoDupMlockVmas_dropLast_sq]
  · grind [findMlockVma, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_gs, findMlockVma_gn, findMlockVma_pk]
  · grind [findMlockVma, sumLockedPages, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, sumLockedPages_findMlockVma_le, sumLockedPages_append, findMlockVma_gs, findMlockVma_gn, sumLockedPages_app_add, sumLockedPages_findMlockVma_fle, findMlockVma_pk]
  · omega
  · grind [findMlockVma, countLockedVmas, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, countLockedVmas_findMlockVma_le, countLockedVmas_append, findMlockVma_gs, findMlockVma_gn, countLockedVmas_app_add, countLockedVmas_findMlockVma_fle, findMlockVma_pk]
  · grind [findMlockVma, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_gs, findMlockVma_gn, findMlockVma_pk]
  · grind [findMlockVma, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_gs, findMlockVma_gn, findMlockVma_pk]
  · grind [findMlockVma, NoDupMlockVmas, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_uniq, NoDupMlockVmas_append, NoDupMlockVmas_cat_id, findMlockVma_gs, findMlockVma_gn, NoDupMlockVmas_ap_id, findMlockVma_pk, NoDupMlockVmas_tail_sq, NoDupMlockVmas_dropLast_sq]
  · grind [findMlockVma, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_gs, findMlockVma_gn, findMlockVma_pk]
  · grind [findMlockVma, sumLockedPages, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, sumLockedPages_findMlockVma_le, sumLockedPages_append, findMlockVma_gs, findMlockVma_gn, sumLockedPages_app_add, sumLockedPages_findMlockVma_fle, findMlockVma_pk]
  · omega
  · grind [findMlockVma, countLockedVmas, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, countLockedVmas_findMlockVma_le, countLockedVmas_append, findMlockVma_gs, findMlockVma_gn, countLockedVmas_app_add, countLockedVmas_findMlockVma_fle, findMlockVma_pk]
  · grind [findMlockVma, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_gs, findMlockVma_gn, findMlockVma_pk]
  · grind [findMlockVma, updMlockVma, NoDupMlockVmas, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_uniq, updMlockVma_mem, updMlockVma_same, updMlockVma_other, updMlockVma_memk, updMlockVma_length, NoDupMlockVmas_updMlockVma, NoDupMlockVmas_append, NoDupMlockVmas_cat_id, findMlockVma_gs, findMlockVma_gn, NoDupMlockVmas_ap_id, NoDupMlockVmas_updMlockVma_id, updMlockVma_yw, updMlockVma_findMlockVma_fs, updMlockVma_findMlockVma_fo, updMlockVma_NoDupMlockVmas_yk, findMlockVma_pk, NoDupMlockVmas_tail_sq, NoDupMlockVmas_dropLast_sq]
  · grind [findMlockVma, updMlockVma, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, updMlockVma_mem, updMlockVma_same, updMlockVma_other, updMlockVma_length, findMlockVma_gs, findMlockVma_gn, updMlockVma_yw, updMlockVma_findMlockVma_fs, updMlockVma_findMlockVma_fo, findMlockVma_pk]
  · grind [findMlockVma, updMlockVma, sumLockedPages, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, updMlockVma_mem, updMlockVma_same, updMlockVma_other, sumLockedPages_updMlockVma, sumLockedPages_findMlockVma_le, updMlockVma_length, sumLockedPages_append, findMlockVma_gs, findMlockVma_gn, sumLockedPages_app_add, sumLockedPages_findMlockVma_fle, updMlockVma_yw, updMlockVma_findMlockVma_fs, updMlockVma_findMlockVma_fo, findMlockVma_pk]
  · omega
  · grind [findMlockVma, updMlockVma, countLockedVmas, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, updMlockVma_mem, updMlockVma_same, updMlockVma_other, countLockedVmas_updMlockVma, countLockedVmas_findMlockVma_le, updMlockVma_length, countLockedVmas_append, findMlockVma_gs, findMlockVma_gn, countLockedVmas_app_add, countLockedVmas_findMlockVma_fle, updMlockVma_yw, updMlockVma_findMlockVma_fs, updMlockVma_findMlockVma_fo, findMlockVma_pk]
  · refine Nat.le_trans ?_ (cl _); rw [cu _ _ _ (by assumption) (by assumption)]; have := h.2.2.2.2.1; omega
  · grind [findMlockVma, updMlockVma, NoDupMlockVmas, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_uniq, updMlockVma_mem, updMlockVma_same, updMlockVma_other, updMlockVma_memk, updMlockVma_length, NoDupMlockVmas_updMlockVma, NoDupMlockVmas_append, NoDupMlockVmas_cat_id, findMlockVma_gs, findMlockVma_gn, NoDupMlockVmas_ap_id, NoDupMlockVmas_updMlockVma_id, updMlockVma_yw, updMlockVma_findMlockVma_fs, updMlockVma_findMlockVma_fo, updMlockVma_NoDupMlockVmas_yk, findMlockVma_pk, NoDupMlockVmas_tail_sq, NoDupMlockVmas_dropLast_sq]
  · grind [findMlockVma, updMlockVma, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, updMlockVma_mem, updMlockVma_same, updMlockVma_other, updMlockVma_length, findMlockVma_gs, findMlockVma_gn, updMlockVma_yw, updMlockVma_findMlockVma_fs, updMlockVma_findMlockVma_fo, findMlockVma_pk]
  · grind [findMlockVma, updMlockVma, sumLockedPages, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, updMlockVma_mem, updMlockVma_same, updMlockVma_other, sumLockedPages_updMlockVma, sumLockedPages_findMlockVma_le, updMlockVma_length, sumLockedPages_append, findMlockVma_gs, findMlockVma_gn, sumLockedPages_app_add, sumLockedPages_findMlockVma_fle, updMlockVma_yw, updMlockVma_findMlockVma_fs, updMlockVma_findMlockVma_fo, findMlockVma_pk]
  · omega
  · grind [findMlockVma, updMlockVma, countLockedVmas, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, updMlockVma_mem, updMlockVma_same, updMlockVma_other, countLockedVmas_updMlockVma, countLockedVmas_findMlockVma_le, updMlockVma_length, countLockedVmas_append, findMlockVma_gs, findMlockVma_gn, countLockedVmas_app_add, countLockedVmas_findMlockVma_fle, updMlockVma_yw, updMlockVma_findMlockVma_fs, updMlockVma_findMlockVma_fo, findMlockVma_pk]
  · grind [findMlockVma, updMlockVma, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, updMlockVma_mem, updMlockVma_same, updMlockVma_other, updMlockVma_length, findMlockVma_gs, findMlockVma_gn, updMlockVma_yw, updMlockVma_findMlockVma_fs, updMlockVma_findMlockVma_fo, findMlockVma_pk]
  · grind [unlockAllVmas, NoDupMlockVmas, NoDupMlockVmas_append, unlockAllVmas_len_le, unlockAllVmas_len_eq, unlockAllVmas_key, NoDupMlockVmas_unlockAllVmas_p, NoDupMlockVmas_cat_id, NoDupMlockVmas_ap_id, NoDupMlockVmas_unlockAllVmas_id, NoDupMlockVmas_tail_sq, NoDupMlockVmas_dropLast_sq]
  · grind [unlockAllVmas, unlockAllVmas_len_le, unlockAllVmas_len_eq, unlockAllVmas_key]
  · exact (u1 _).1.symm
  · omega
  · exact (u1 _).2.symm
  · omega
theorem run_ok (ops : List MlockOp) : ∀ s, ValidMlock s → ValidMlock (runMlock s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidMlock (initMlock ) := by
  first | (simp [ValidMlock, initMlock, findMlockVma, updMlockVma, unlockAllVmas, sumLockedPages, countLockedVmas, NoDupMlockVmas, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_uniq, updMlockVma_mem, updMlockVma_same, updMlockVma_other, updMlockVma_memk, sumLockedPages_updMlockVma, countLockedVmas_updMlockVma, sumLockedPages_findMlockVma_le, countLockedVmas_findMlockVma_le, updMlockVma_length, NoDupMlockVmas_updMlockVma, sumLockedPages_append, countLockedVmas_append, NoDupMlockVmas_append, unlockAllVmas_len_le, unlockAllVmas_len_eq, sumLockedPages_unlockAllVmas_le, countLockedVmas_unlockAllVmas_le, unlockAllVmas_key, NoDupMlockVmas_unlockAllVmas_p, NoDupMlockVmas_cat_id, findMlockVma_gs, findMlockVma_gn, sumLockedPages_app_add, countLockedVmas_app_add, NoDupMlockVmas_ap_id, NoDupMlockVmas_updMlockVma_id, NoDupMlockVmas_unlockAllVmas_id, sumLockedPages_findMlockVma_fle, countLockedVmas_findMlockVma_fle, updMlockVma_yw, updMlockVma_findMlockVma_fs, updMlockVma_findMlockVma_fo, updMlockVma_NoDupMlockVmas_yk, findMlockVma_pk, NoDupMlockVmas_tail_sq, NoDupMlockVmas_dropLast_sq]; done) | grind [ValidMlock, initMlock, findMlockVma, updMlockVma, unlockAllVmas, sumLockedPages, countLockedVmas, NoDupMlockVmas, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_uniq, updMlockVma_mem, updMlockVma_same, updMlockVma_other, updMlockVma_memk, sumLockedPages_updMlockVma, countLockedVmas_updMlockVma, sumLockedPages_findMlockVma_le, countLockedVmas_findMlockVma_le, updMlockVma_length, NoDupMlockVmas_updMlockVma, sumLockedPages_append, countLockedVmas_append, NoDupMlockVmas_append, unlockAllVmas_len_le, unlockAllVmas_len_eq, sumLockedPages_unlockAllVmas_le, countLockedVmas_unlockAllVmas_le, unlockAllVmas_key, NoDupMlockVmas_unlockAllVmas_p, NoDupMlockVmas_cat_id, findMlockVma_gs, findMlockVma_gn, sumLockedPages_app_add, countLockedVmas_app_add, NoDupMlockVmas_ap_id, NoDupMlockVmas_updMlockVma_id, NoDupMlockVmas_unlockAllVmas_id, sumLockedPages_findMlockVma_fle, countLockedVmas_findMlockVma_fle, updMlockVma_yw, updMlockVma_findMlockVma_fs, updMlockVma_findMlockVma_fo, updMlockVma_NoDupMlockVmas_yk, findMlockVma_pk, NoDupMlockVmas_tail_sq, NoDupMlockVmas_dropLast_sq] | (simp [ValidMlock, initMlock, findMlockVma, updMlockVma, unlockAllVmas, sumLockedPages, countLockedVmas, NoDupMlockVmas, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_uniq, updMlockVma_mem, updMlockVma_same, updMlockVma_other, updMlockVma_memk, sumLockedPages_updMlockVma, countLockedVmas_updMlockVma, sumLockedPages_findMlockVma_le, countLockedVmas_findMlockVma_le, updMlockVma_length, NoDupMlockVmas_updMlockVma, sumLockedPages_append, countLockedVmas_append, NoDupMlockVmas_append, unlockAllVmas_len_le, unlockAllVmas_len_eq, sumLockedPages_unlockAllVmas_le, countLockedVmas_unlockAllVmas_le, unlockAllVmas_key, NoDupMlockVmas_unlockAllVmas_p, NoDupMlockVmas_cat_id, findMlockVma_gs, findMlockVma_gn, sumLockedPages_app_add, countLockedVmas_app_add, NoDupMlockVmas_ap_id, NoDupMlockVmas_updMlockVma_id, NoDupMlockVmas_unlockAllVmas_id, sumLockedPages_findMlockVma_fle, countLockedVmas_findMlockVma_fle, updMlockVma_yw, updMlockVma_findMlockVma_fs, updMlockVma_findMlockVma_fo, updMlockVma_NoDupMlockVmas_yk, findMlockVma_pk, NoDupMlockVmas_tail_sq, NoDupMlockVmas_dropLast_sq]; omega)
theorem reach_ok  (ops : List MlockOp) : ValidMlock (runMlock (initMlock ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runMlock (initMlock ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMlock, initMlock, findMlockVma, updMlockVma, unlockAllVmas, sumLockedPages, countLockedVmas, NoDupMlockVmas, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_uniq, updMlockVma_mem, updMlockVma_same, updMlockVma_other, updMlockVma_memk, sumLockedPages_updMlockVma, countLockedVmas_updMlockVma, sumLockedPages_findMlockVma_le, countLockedVmas_findMlockVma_le, updMlockVma_length, NoDupMlockVmas_updMlockVma, sumLockedPages_append, countLockedVmas_append, NoDupMlockVmas_append, unlockAllVmas_len_le, unlockAllVmas_len_eq, sumLockedPages_unlockAllVmas_le, countLockedVmas_unlockAllVmas_le, unlockAllVmas_key, NoDupMlockVmas_unlockAllVmas_p, NoDupMlockVmas_cat_id, findMlockVma_gs, findMlockVma_gn, sumLockedPages_app_add, countLockedVmas_app_add, NoDupMlockVmas_ap_id, NoDupMlockVmas_updMlockVma_id, NoDupMlockVmas_unlockAllVmas_id, sumLockedPages_findMlockVma_fle, countLockedVmas_findMlockVma_fle, updMlockVma_yw, updMlockVma_findMlockVma_fs, updMlockVma_findMlockVma_fo, updMlockVma_NoDupMlockVmas_yk, findMlockVma_pk, NoDupMlockVmas_tail_sq, NoDupMlockVmas_dropLast_sq]; done) | grind [ValidMlock, initMlock, findMlockVma, updMlockVma, unlockAllVmas, sumLockedPages, countLockedVmas, NoDupMlockVmas, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_uniq, updMlockVma_mem, updMlockVma_same, updMlockVma_other, updMlockVma_memk, sumLockedPages_updMlockVma, countLockedVmas_updMlockVma, sumLockedPages_findMlockVma_le, countLockedVmas_findMlockVma_le, updMlockVma_length, NoDupMlockVmas_updMlockVma, sumLockedPages_append, countLockedVmas_append, NoDupMlockVmas_append, unlockAllVmas_len_le, unlockAllVmas_len_eq, sumLockedPages_unlockAllVmas_le, countLockedVmas_unlockAllVmas_le, unlockAllVmas_key, NoDupMlockVmas_unlockAllVmas_p, NoDupMlockVmas_cat_id, findMlockVma_gs, findMlockVma_gn, sumLockedPages_app_add, countLockedVmas_app_add, NoDupMlockVmas_ap_id, NoDupMlockVmas_updMlockVma_id, NoDupMlockVmas_unlockAllVmas_id, sumLockedPages_findMlockVma_fle, countLockedVmas_findMlockVma_fle, updMlockVma_yw, updMlockVma_findMlockVma_fs, updMlockVma_findMlockVma_fo, updMlockVma_NoDupMlockVmas_yk, findMlockVma_pk, NoDupMlockVmas_tail_sq, NoDupMlockVmas_dropLast_sq] | (simp [ValidMlock, initMlock, findMlockVma, updMlockVma, unlockAllVmas, sumLockedPages, countLockedVmas, NoDupMlockVmas, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_uniq, updMlockVma_mem, updMlockVma_same, updMlockVma_other, updMlockVma_memk, sumLockedPages_updMlockVma, countLockedVmas_updMlockVma, sumLockedPages_findMlockVma_le, countLockedVmas_findMlockVma_le, updMlockVma_length, NoDupMlockVmas_updMlockVma, sumLockedPages_append, countLockedVmas_append, NoDupMlockVmas_append, unlockAllVmas_len_le, unlockAllVmas_len_eq, sumLockedPages_unlockAllVmas_le, countLockedVmas_unlockAllVmas_le, unlockAllVmas_key, NoDupMlockVmas_unlockAllVmas_p, NoDupMlockVmas_cat_id, findMlockVma_gs, findMlockVma_gn, sumLockedPages_app_add, countLockedVmas_app_add, NoDupMlockVmas_ap_id, NoDupMlockVmas_updMlockVma_id, NoDupMlockVmas_unlockAllVmas_id, sumLockedPages_findMlockVma_fle, countLockedVmas_findMlockVma_fle, updMlockVma_yw, updMlockVma_findMlockVma_fs, updMlockVma_findMlockVma_fo, updMlockVma_NoDupMlockVmas_yk, findMlockVma_pk, NoDupMlockVmas_tail_sq, NoDupMlockVmas_dropLast_sq]; omega))
  · (simp_all [findMlockVma, updMlockVma, unlockAllVmas, sumLockedPages, countLockedVmas, initMlock, stepMlock, runMlock, NoDupMlockVmas, ValidMlock, mlockWitnessTrace, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_uniq, updMlockVma_mem, updMlockVma_same, updMlockVma_other, updMlockVma_memk, sumLockedPages_updMlockVma, countLockedVmas_updMlockVma, sumLockedPages_findMlockVma_le, countLockedVmas_findMlockVma_le, updMlockVma_length, NoDupMlockVmas_updMlockVma, sumLockedPages_append, countLockedVmas_append, NoDupMlockVmas_append, unlockAllVmas_len_le, unlockAllVmas_len_eq, sumLockedPages_unlockAllVmas_le, countLockedVmas_unlockAllVmas_le, unlockAllVmas_key, NoDupMlockVmas_unlockAllVmas_p, NoDupMlockVmas_cat_id, findMlockVma_gs, findMlockVma_gn, sumLockedPages_app_add, countLockedVmas_app_add, NoDupMlockVmas_ap_id, NoDupMlockVmas_updMlockVma_id, NoDupMlockVmas_unlockAllVmas_id, sumLockedPages_findMlockVma_fle, countLockedVmas_findMlockVma_fle, updMlockVma_yw, updMlockVma_findMlockVma_fs, updMlockVma_findMlockVma_fo, updMlockVma_NoDupMlockVmas_yk, findMlockVma_pk, NoDupMlockVmas_tail_sq, NoDupMlockVmas_dropLast_sq]; done)
  · (simp_all [findMlockVma, updMlockVma, unlockAllVmas, sumLockedPages, countLockedVmas, initMlock, stepMlock, runMlock, NoDupMlockVmas, ValidMlock, mlockWitnessTrace, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_uniq, updMlockVma_mem, updMlockVma_same, updMlockVma_other, updMlockVma_memk, sumLockedPages_updMlockVma, countLockedVmas_updMlockVma, sumLockedPages_findMlockVma_le, countLockedVmas_findMlockVma_le, updMlockVma_length, NoDupMlockVmas_updMlockVma, sumLockedPages_append, countLockedVmas_append, NoDupMlockVmas_append, unlockAllVmas_len_le, unlockAllVmas_len_eq, sumLockedPages_unlockAllVmas_le, countLockedVmas_unlockAllVmas_le, unlockAllVmas_key, NoDupMlockVmas_unlockAllVmas_p, NoDupMlockVmas_cat_id, findMlockVma_gs, findMlockVma_gn, sumLockedPages_app_add, countLockedVmas_app_add, NoDupMlockVmas_ap_id, NoDupMlockVmas_updMlockVma_id, NoDupMlockVmas_unlockAllVmas_id, sumLockedPages_findMlockVma_fle, countLockedVmas_findMlockVma_fle, updMlockVma_yw, updMlockVma_findMlockVma_fs, updMlockVma_findMlockVma_fo, updMlockVma_NoDupMlockVmas_yk, findMlockVma_pk, NoDupMlockVmas_tail_sq, NoDupMlockVmas_dropLast_sq]; done)
  · (simp_all [findMlockVma, updMlockVma, unlockAllVmas, sumLockedPages, countLockedVmas, initMlock, stepMlock, runMlock, NoDupMlockVmas, ValidMlock, mlockWitnessTrace, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_uniq, updMlockVma_mem, updMlockVma_same, updMlockVma_other, updMlockVma_memk, sumLockedPages_updMlockVma, countLockedVmas_updMlockVma, sumLockedPages_findMlockVma_le, countLockedVmas_findMlockVma_le, updMlockVma_length, NoDupMlockVmas_updMlockVma, sumLockedPages_append, countLockedVmas_append, NoDupMlockVmas_append, unlockAllVmas_len_le, unlockAllVmas_len_eq, sumLockedPages_unlockAllVmas_le, countLockedVmas_unlockAllVmas_le, unlockAllVmas_key, NoDupMlockVmas_unlockAllVmas_p, NoDupMlockVmas_cat_id, findMlockVma_gs, findMlockVma_gn, sumLockedPages_app_add, countLockedVmas_app_add, NoDupMlockVmas_ap_id, NoDupMlockVmas_updMlockVma_id, NoDupMlockVmas_unlockAllVmas_id, sumLockedPages_findMlockVma_fle, countLockedVmas_findMlockVma_fle, updMlockVma_yw, updMlockVma_findMlockVma_fs, updMlockVma_findMlockVma_fo, updMlockVma_NoDupMlockVmas_yk, findMlockVma_pk, NoDupMlockVmas_tail_sq, NoDupMlockVmas_dropLast_sq]; done)
  · grind [ValidMlock, stepMlock, findMlockVma, updMlockVma, unlockAllVmas, sumLockedPages, countLockedVmas, NoDupMlockVmas, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_uniq, updMlockVma_mem, updMlockVma_same, updMlockVma_other, updMlockVma_memk, sumLockedPages_updMlockVma, countLockedVmas_updMlockVma, sumLockedPages_findMlockVma_le, countLockedVmas_findMlockVma_le, updMlockVma_length, NoDupMlockVmas_updMlockVma, sumLockedPages_append, countLockedVmas_append, NoDupMlockVmas_append, unlockAllVmas_len_le, unlockAllVmas_len_eq, sumLockedPages_unlockAllVmas_le, countLockedVmas_unlockAllVmas_le, unlockAllVmas_key, NoDupMlockVmas_unlockAllVmas_p, NoDupMlockVmas_cat_id, findMlockVma_gs, findMlockVma_gn, sumLockedPages_app_add, countLockedVmas_app_add, NoDupMlockVmas_ap_id, NoDupMlockVmas_updMlockVma_id, NoDupMlockVmas_unlockAllVmas_id, sumLockedPages_findMlockVma_fle, countLockedVmas_findMlockVma_fle, updMlockVma_yw, updMlockVma_findMlockVma_fs, updMlockVma_findMlockVma_fo, updMlockVma_NoDupMlockVmas_yk, findMlockVma_pk, NoDupMlockVmas_tail_sq, NoDupMlockVmas_dropLast_sq]
  · grind [ValidMlock, stepMlock, findMlockVma, updMlockVma, unlockAllVmas, sumLockedPages, countLockedVmas, NoDupMlockVmas, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_uniq, updMlockVma_mem, updMlockVma_same, updMlockVma_other, updMlockVma_memk, sumLockedPages_updMlockVma, countLockedVmas_updMlockVma, sumLockedPages_findMlockVma_le, countLockedVmas_findMlockVma_le, updMlockVma_length, NoDupMlockVmas_updMlockVma, sumLockedPages_append, countLockedVmas_append, NoDupMlockVmas_append, unlockAllVmas_len_le, unlockAllVmas_len_eq, sumLockedPages_unlockAllVmas_le, countLockedVmas_unlockAllVmas_le, unlockAllVmas_key, NoDupMlockVmas_unlockAllVmas_p, NoDupMlockVmas_cat_id, findMlockVma_gs, findMlockVma_gn, sumLockedPages_app_add, countLockedVmas_app_add, NoDupMlockVmas_ap_id, NoDupMlockVmas_updMlockVma_id, NoDupMlockVmas_unlockAllVmas_id, sumLockedPages_findMlockVma_fle, countLockedVmas_findMlockVma_fle, updMlockVma_yw, updMlockVma_findMlockVma_fs, updMlockVma_findMlockVma_fo, updMlockVma_NoDupMlockVmas_yk, findMlockVma_pk, NoDupMlockVmas_tail_sq, NoDupMlockVmas_dropLast_sq]
  · grind [ValidMlock, stepMlock, findMlockVma, updMlockVma, unlockAllVmas, sumLockedPages, countLockedVmas, NoDupMlockVmas, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_uniq, updMlockVma_mem, updMlockVma_same, updMlockVma_other, updMlockVma_memk, sumLockedPages_updMlockVma, countLockedVmas_updMlockVma, sumLockedPages_findMlockVma_le, countLockedVmas_findMlockVma_le, updMlockVma_length, NoDupMlockVmas_updMlockVma, sumLockedPages_append, countLockedVmas_append, NoDupMlockVmas_append, unlockAllVmas_len_le, unlockAllVmas_len_eq, sumLockedPages_unlockAllVmas_le, countLockedVmas_unlockAllVmas_le, unlockAllVmas_key, NoDupMlockVmas_unlockAllVmas_p, NoDupMlockVmas_cat_id, findMlockVma_gs, findMlockVma_gn, sumLockedPages_app_add, countLockedVmas_app_add, NoDupMlockVmas_ap_id, NoDupMlockVmas_updMlockVma_id, NoDupMlockVmas_unlockAllVmas_id, sumLockedPages_findMlockVma_fle, countLockedVmas_findMlockVma_fle, updMlockVma_yw, updMlockVma_findMlockVma_fs, updMlockVma_findMlockVma_fo, updMlockVma_NoDupMlockVmas_yk, findMlockVma_pk, NoDupMlockVmas_tail_sq, NoDupMlockVmas_dropLast_sq]
  · grind [ValidMlock, stepMlock, findMlockVma, updMlockVma, unlockAllVmas, sumLockedPages, countLockedVmas, NoDupMlockVmas, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_uniq, updMlockVma_mem, updMlockVma_same, updMlockVma_other, updMlockVma_memk, sumLockedPages_updMlockVma, countLockedVmas_updMlockVma, sumLockedPages_findMlockVma_le, countLockedVmas_findMlockVma_le, updMlockVma_length, NoDupMlockVmas_updMlockVma, sumLockedPages_append, countLockedVmas_append, NoDupMlockVmas_append, unlockAllVmas_len_le, unlockAllVmas_len_eq, sumLockedPages_unlockAllVmas_le, countLockedVmas_unlockAllVmas_le, unlockAllVmas_key, NoDupMlockVmas_unlockAllVmas_p, NoDupMlockVmas_cat_id, findMlockVma_gs, findMlockVma_gn, sumLockedPages_app_add, countLockedVmas_app_add, NoDupMlockVmas_ap_id, NoDupMlockVmas_updMlockVma_id, NoDupMlockVmas_unlockAllVmas_id, sumLockedPages_findMlockVma_fle, countLockedVmas_findMlockVma_fle, updMlockVma_yw, updMlockVma_findMlockVma_fs, updMlockVma_findMlockVma_fo, updMlockVma_NoDupMlockVmas_yk, findMlockVma_pk, NoDupMlockVmas_tail_sq, NoDupMlockVmas_dropLast_sq]
  · grind [ValidMlock, stepMlock, findMlockVma, updMlockVma, unlockAllVmas, sumLockedPages, countLockedVmas, NoDupMlockVmas, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_uniq, updMlockVma_mem, updMlockVma_same, updMlockVma_other, updMlockVma_memk, sumLockedPages_updMlockVma, countLockedVmas_updMlockVma, sumLockedPages_findMlockVma_le, countLockedVmas_findMlockVma_le, updMlockVma_length, NoDupMlockVmas_updMlockVma, sumLockedPages_append, countLockedVmas_append, NoDupMlockVmas_append, unlockAllVmas_len_le, unlockAllVmas_len_eq, sumLockedPages_unlockAllVmas_le, countLockedVmas_unlockAllVmas_le, unlockAllVmas_key, NoDupMlockVmas_unlockAllVmas_p, NoDupMlockVmas_cat_id, findMlockVma_gs, findMlockVma_gn, sumLockedPages_app_add, countLockedVmas_app_add, NoDupMlockVmas_ap_id, NoDupMlockVmas_updMlockVma_id, NoDupMlockVmas_unlockAllVmas_id, sumLockedPages_findMlockVma_fle, countLockedVmas_findMlockVma_fle, updMlockVma_yw, updMlockVma_findMlockVma_fs, updMlockVma_findMlockVma_fo, updMlockVma_NoDupMlockVmas_yk, findMlockVma_pk, NoDupMlockVmas_tail_sq, NoDupMlockVmas_dropLast_sq]
  · rfl
  · rfl
  · rfl
  · grind [ValidMlock, stepMlock, findMlockVma, updMlockVma, unlockAllVmas, sumLockedPages, countLockedVmas, NoDupMlockVmas, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_uniq, updMlockVma_mem, updMlockVma_same, updMlockVma_other, updMlockVma_memk, sumLockedPages_updMlockVma, countLockedVmas_updMlockVma, sumLockedPages_findMlockVma_le, countLockedVmas_findMlockVma_le, updMlockVma_length, NoDupMlockVmas_updMlockVma, sumLockedPages_append, countLockedVmas_append, NoDupMlockVmas_append, unlockAllVmas_len_le, unlockAllVmas_len_eq, sumLockedPages_unlockAllVmas_le, countLockedVmas_unlockAllVmas_le, unlockAllVmas_key, NoDupMlockVmas_unlockAllVmas_p, NoDupMlockVmas_cat_id, findMlockVma_gs, findMlockVma_gn, sumLockedPages_app_add, countLockedVmas_app_add, NoDupMlockVmas_ap_id, NoDupMlockVmas_updMlockVma_id, NoDupMlockVmas_unlockAllVmas_id, sumLockedPages_findMlockVma_fle, countLockedVmas_findMlockVma_fle, updMlockVma_yw, updMlockVma_findMlockVma_fs, updMlockVma_findMlockVma_fo, updMlockVma_NoDupMlockVmas_yk, findMlockVma_pk, NoDupMlockVmas_tail_sq, NoDupMlockVmas_dropLast_sq]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findMlockVma, updMlockVma, unlockAllVmas, sumLockedPages, countLockedVmas, NoDupMlockVmas, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_uniq, updMlockVma_mem, updMlockVma_same, updMlockVma_other, updMlockVma_memk, sumLockedPages_updMlockVma, countLockedVmas_updMlockVma, sumLockedPages_findMlockVma_le, countLockedVmas_findMlockVma_le, updMlockVma_length, NoDupMlockVmas_updMlockVma, sumLockedPages_append, countLockedVmas_append, NoDupMlockVmas_append, unlockAllVmas_len_le, unlockAllVmas_len_eq, sumLockedPages_unlockAllVmas_le, countLockedVmas_unlockAllVmas_le, unlockAllVmas_key, NoDupMlockVmas_unlockAllVmas_p, NoDupMlockVmas_cat_id, findMlockVma_gs, findMlockVma_gn, sumLockedPages_app_add, countLockedVmas_app_add, NoDupMlockVmas_ap_id, NoDupMlockVmas_updMlockVma_id, NoDupMlockVmas_unlockAllVmas_id, sumLockedPages_findMlockVma_fle, countLockedVmas_findMlockVma_fle, updMlockVma_yw, updMlockVma_findMlockVma_fs, updMlockVma_findMlockVma_fo, updMlockVma_NoDupMlockVmas_yk, findMlockVma_pk, NoDupMlockVmas_tail_sq, NoDupMlockVmas_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMlock]) <;> (repeat' split) <;> first | rfl | grind [findMlockVma, updMlockVma, unlockAllVmas, sumLockedPages, countLockedVmas, NoDupMlockVmas, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_uniq, updMlockVma_mem, updMlockVma_same, updMlockVma_other, updMlockVma_memk, sumLockedPages_updMlockVma, countLockedVmas_updMlockVma, sumLockedPages_findMlockVma_le, countLockedVmas_findMlockVma_le, updMlockVma_length, NoDupMlockVmas_updMlockVma, sumLockedPages_append, countLockedVmas_append, NoDupMlockVmas_append, unlockAllVmas_len_le, unlockAllVmas_len_eq, sumLockedPages_unlockAllVmas_le, countLockedVmas_unlockAllVmas_le, unlockAllVmas_key, NoDupMlockVmas_unlockAllVmas_p, NoDupMlockVmas_cat_id, findMlockVma_gs, findMlockVma_gn, sumLockedPages_app_add, countLockedVmas_app_add, NoDupMlockVmas_ap_id, NoDupMlockVmas_updMlockVma_id, NoDupMlockVmas_unlockAllVmas_id, sumLockedPages_findMlockVma_fle, countLockedVmas_findMlockVma_fle, updMlockVma_yw, updMlockVma_findMlockVma_fs, updMlockVma_findMlockVma_fo, updMlockVma_NoDupMlockVmas_yk, findMlockVma_pk, NoDupMlockVmas_tail_sq, NoDupMlockVmas_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findMlockVma, updMlockVma, unlockAllVmas, sumLockedPages, countLockedVmas, NoDupMlockVmas, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_uniq, updMlockVma_mem, updMlockVma_same, updMlockVma_other, updMlockVma_memk, sumLockedPages_updMlockVma, countLockedVmas_updMlockVma, sumLockedPages_findMlockVma_le, countLockedVmas_findMlockVma_le, updMlockVma_length, NoDupMlockVmas_updMlockVma, sumLockedPages_append, countLockedVmas_append, NoDupMlockVmas_append, unlockAllVmas_len_le, unlockAllVmas_len_eq, sumLockedPages_unlockAllVmas_le, countLockedVmas_unlockAllVmas_le, unlockAllVmas_key, NoDupMlockVmas_unlockAllVmas_p, NoDupMlockVmas_cat_id, findMlockVma_gs, findMlockVma_gn, sumLockedPages_app_add, countLockedVmas_app_add, NoDupMlockVmas_ap_id, NoDupMlockVmas_updMlockVma_id, NoDupMlockVmas_unlockAllVmas_id, sumLockedPages_findMlockVma_fle, countLockedVmas_findMlockVma_fle, updMlockVma_yw, updMlockVma_findMlockVma_fs, updMlockVma_findMlockVma_fo, updMlockVma_NoDupMlockVmas_yk, findMlockVma_pk, NoDupMlockVmas_tail_sq, NoDupMlockVmas_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMlock]) <;> (repeat' split) <;> first | rfl | grind [findMlockVma, updMlockVma, unlockAllVmas, sumLockedPages, countLockedVmas, NoDupMlockVmas, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_uniq, updMlockVma_mem, updMlockVma_same, updMlockVma_other, updMlockVma_memk, sumLockedPages_updMlockVma, countLockedVmas_updMlockVma, sumLockedPages_findMlockVma_le, countLockedVmas_findMlockVma_le, updMlockVma_length, NoDupMlockVmas_updMlockVma, sumLockedPages_append, countLockedVmas_append, NoDupMlockVmas_append, unlockAllVmas_len_le, unlockAllVmas_len_eq, sumLockedPages_unlockAllVmas_le, countLockedVmas_unlockAllVmas_le, unlockAllVmas_key, NoDupMlockVmas_unlockAllVmas_p, NoDupMlockVmas_cat_id, findMlockVma_gs, findMlockVma_gn, sumLockedPages_app_add, countLockedVmas_app_add, NoDupMlockVmas_ap_id, NoDupMlockVmas_updMlockVma_id, NoDupMlockVmas_unlockAllVmas_id, sumLockedPages_findMlockVma_fle, countLockedVmas_findMlockVma_fle, updMlockVma_yw, updMlockVma_findMlockVma_fs, updMlockVma_findMlockVma_fo, updMlockVma_NoDupMlockVmas_yk, findMlockVma_pk, NoDupMlockVmas_tail_sq, NoDupMlockVmas_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findMlockVma, updMlockVma, unlockAllVmas, sumLockedPages, countLockedVmas, NoDupMlockVmas, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_uniq, updMlockVma_mem, updMlockVma_same, updMlockVma_other, updMlockVma_memk, sumLockedPages_updMlockVma, countLockedVmas_updMlockVma, sumLockedPages_findMlockVma_le, countLockedVmas_findMlockVma_le, updMlockVma_length, NoDupMlockVmas_updMlockVma, sumLockedPages_append, countLockedVmas_append, NoDupMlockVmas_append, unlockAllVmas_len_le, unlockAllVmas_len_eq, sumLockedPages_unlockAllVmas_le, countLockedVmas_unlockAllVmas_le, unlockAllVmas_key, NoDupMlockVmas_unlockAllVmas_p, NoDupMlockVmas_cat_id, findMlockVma_gs, findMlockVma_gn, sumLockedPages_app_add, countLockedVmas_app_add, NoDupMlockVmas_ap_id, NoDupMlockVmas_updMlockVma_id, NoDupMlockVmas_unlockAllVmas_id, sumLockedPages_findMlockVma_fle, countLockedVmas_findMlockVma_fle, updMlockVma_yw, updMlockVma_findMlockVma_fs, updMlockVma_findMlockVma_fo, updMlockVma_NoDupMlockVmas_yk, findMlockVma_pk, NoDupMlockVmas_tail_sq, NoDupMlockVmas_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMlock]) <;> (repeat' split) <;> first | rfl | grind [findMlockVma, updMlockVma, unlockAllVmas, sumLockedPages, countLockedVmas, NoDupMlockVmas, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_uniq, updMlockVma_mem, updMlockVma_same, updMlockVma_other, updMlockVma_memk, sumLockedPages_updMlockVma, countLockedVmas_updMlockVma, sumLockedPages_findMlockVma_le, countLockedVmas_findMlockVma_le, updMlockVma_length, NoDupMlockVmas_updMlockVma, sumLockedPages_append, countLockedVmas_append, NoDupMlockVmas_append, unlockAllVmas_len_le, unlockAllVmas_len_eq, sumLockedPages_unlockAllVmas_le, countLockedVmas_unlockAllVmas_le, unlockAllVmas_key, NoDupMlockVmas_unlockAllVmas_p, NoDupMlockVmas_cat_id, findMlockVma_gs, findMlockVma_gn, sumLockedPages_app_add, countLockedVmas_app_add, NoDupMlockVmas_ap_id, NoDupMlockVmas_updMlockVma_id, NoDupMlockVmas_unlockAllVmas_id, sumLockedPages_findMlockVma_fle, countLockedVmas_findMlockVma_fle, updMlockVma_yw, updMlockVma_findMlockVma_fs, updMlockVma_findMlockVma_fo, updMlockVma_NoDupMlockVmas_yk, findMlockVma_pk, NoDupMlockVmas_tail_sq, NoDupMlockVmas_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findMlockVma, updMlockVma, unlockAllVmas, sumLockedPages, countLockedVmas, NoDupMlockVmas, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_uniq, updMlockVma_mem, updMlockVma_same, updMlockVma_other, updMlockVma_memk, sumLockedPages_updMlockVma, countLockedVmas_updMlockVma, sumLockedPages_findMlockVma_le, countLockedVmas_findMlockVma_le, updMlockVma_length, NoDupMlockVmas_updMlockVma, sumLockedPages_append, countLockedVmas_append, NoDupMlockVmas_append, unlockAllVmas_len_le, unlockAllVmas_len_eq, sumLockedPages_unlockAllVmas_le, countLockedVmas_unlockAllVmas_le, unlockAllVmas_key, NoDupMlockVmas_unlockAllVmas_p, NoDupMlockVmas_cat_id, findMlockVma_gs, findMlockVma_gn, sumLockedPages_app_add, countLockedVmas_app_add, NoDupMlockVmas_ap_id, NoDupMlockVmas_updMlockVma_id, NoDupMlockVmas_unlockAllVmas_id, sumLockedPages_findMlockVma_fle, countLockedVmas_findMlockVma_fle, updMlockVma_yw, updMlockVma_findMlockVma_fs, updMlockVma_findMlockVma_fo, updMlockVma_NoDupMlockVmas_yk, findMlockVma_pk, NoDupMlockVmas_tail_sq, NoDupMlockVmas_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMlock]) <;> (repeat' split) <;> first | rfl | grind [findMlockVma, updMlockVma, unlockAllVmas, sumLockedPages, countLockedVmas, NoDupMlockVmas, findMlockVma_mem, findMlockVma_none, findMlockVma_isNone, findMlockVma_uniq, updMlockVma_mem, updMlockVma_same, updMlockVma_other, updMlockVma_memk, sumLockedPages_updMlockVma, countLockedVmas_updMlockVma, sumLockedPages_findMlockVma_le, countLockedVmas_findMlockVma_le, updMlockVma_length, NoDupMlockVmas_updMlockVma, sumLockedPages_append, countLockedVmas_append, NoDupMlockVmas_append, unlockAllVmas_len_le, unlockAllVmas_len_eq, sumLockedPages_unlockAllVmas_le, countLockedVmas_unlockAllVmas_le, unlockAllVmas_key, NoDupMlockVmas_unlockAllVmas_p, NoDupMlockVmas_cat_id, findMlockVma_gs, findMlockVma_gn, sumLockedPages_app_add, countLockedVmas_app_add, NoDupMlockVmas_ap_id, NoDupMlockVmas_updMlockVma_id, NoDupMlockVmas_unlockAllVmas_id, sumLockedPages_findMlockVma_fle, countLockedVmas_findMlockVma_fle, updMlockVma_yw, updMlockVma_findMlockVma_fs, updMlockVma_findMlockVma_fo, updMlockVma_NoDupMlockVmas_yk, findMlockVma_pk, NoDupMlockVmas_tail_sq, NoDupMlockVmas_dropLast_sq]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
