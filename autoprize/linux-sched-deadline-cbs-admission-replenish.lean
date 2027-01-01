/-
  AutoPrize (autoprize.org), problem linux-sched-deadline-cbs-admission-replenish
  Accepted 2026-12-31, proof id 59999, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findTask_mem (k : Nat) (l : List DlTask) (e : DlTask) (h : findTask k l = some e) : e ∈ l ∧ e.tid = k := by
  induction l <;> first | grind [findTask] | grind (splits := 20) [findTask, Option.isSome]
theorem findTask_none (k : Nat) (l : List DlTask) (h : findTask k l = none) : ∀ e ∈ l, e.tid ≠ k := by
  induction l <;> first | grind [findTask] | grind (splits := 20) [findTask, Option.isSome]
theorem findTask_isNone (k : Nat) (l : List DlTask) (h : (findTask k l).isSome = false) : findTask k l = none := by
  induction l <;> first | grind [findTask, Option.isSome] | grind (splits := 20) [findTask, Option.isSome, Option.isSome]
theorem sumBw_findTask_le (k : Nat) (l : List DlTask) (e : DlTask) (h : findTask k l = some e) : (e.bw) ≤ sumBw l := by
  induction l <;> first | grind [findTask, sumBw] | grind (splits := 20) [findTask, sumBw, Option.isSome]
theorem sumRemaining_findTask_le (k : Nat) (l : List DlTask) (e : DlTask) (h : findTask k l = some e) : (e.remaining) ≤ sumRemaining l := by
  induction l <;> first | grind [findTask, sumRemaining] | grind (splits := 20) [findTask, sumRemaining, Option.isSome]
theorem sumBw_append (l m : List DlTask) : sumBw (l ++ m) = sumBw l + sumBw m := by
  induction l <;> first | grind [sumBw] | grind (splits := 20) [sumBw, Option.isSome]
theorem sumRemaining_append (l m : List DlTask) : sumRemaining (l ++ m) = sumRemaining l + sumRemaining m := by
  induction l <;> first | grind [sumRemaining] | grind (splits := 20) [sumRemaining, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem updateTask_len_le (tid : Nat) (fn : DlTask → DlTask) (l : List DlTask) : (updateTask tid fn l).length ≤ l.length := by
  induction l <;> first | grind [updateTask] | grind (splits := 20) [updateTask, Option.isSome]
theorem updateTask_len_eq (tid : Nat) (fn : DlTask → DlTask) (l : List DlTask) : (updateTask tid fn l).length = l.length := by
  induction l <;> first | grind [updateTask] | grind (splits := 20) [updateTask, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findTask_gs (tid : Nat) (l : List DlTask) (x : DlTask) (h : findTask tid l = some x) : x ∈ l ∧ (x.tid == tid) := by
  induction l <;> first | grind [findTask] | grind (splits := 20) [findTask, Option.isSome]
theorem findTask_gn (tid : Nat) (l : List DlTask) (h : findTask tid l = none) : ∀ x ∈ l, ¬(x.tid == tid) := by
  induction l <;> first | grind [findTask] | grind (splits := 20) [findTask, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem sumBw_app_add  (l m : List DlTask) : sumBw  (l ++ m) = sumBw  l + sumBw  m := by
  induction l <;> first | grind [sumBw] | grind (splits := 20) [sumBw, Option.isSome]
theorem sumRemaining_app_add  (l m : List DlTask) : sumRemaining  (l ++ m) = sumRemaining  l + sumRemaining  m := by
  induction l <;> first | grind [sumRemaining] | grind (splits := 20) [sumRemaining, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_tid_ap_id (a : DlTask) (l : List DlTask) (h : NoDupNat (l.map (·.tid))) (h2 : ∀ x ∈ l, x.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateTask_tid_s_hh (tid : Nat) (fn : DlTask → DlTask) (l : List DlTask) (hf_fn : ∀ x, (fn x).tid = x.tid) : ((updateTask tid fn l).map (·.tid)).Sublist (l.map (·.tid)) := by
  induction l with
  | nil => simp [updateTask]
  | cons a0 t ih =>
    simp only [updateTask, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_tid_updateTask_id (tid : Nat) (fn : DlTask → DlTask) (l : List DlTask) (hf_fn : ∀ x, (fn x).tid = x.tid) (h : NoDupNat (l.map (·.tid))) : NoDupNat ((updateTask tid fn l).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateTask_tid_s_hh tid fn l hf_fn)
theorem sumBw_findTask_fle  (k0 : Nat) (l0 : List DlTask) (e0 : DlTask) (h : findTask k0 l0 = some e0) : e0.bw ≤ sumBw l0 := by
  induction l0 with
  | nil => simp [findTask] at h
  | cons a0 t0 ih =>
    simp only [findTask] at h; split at h
    · cases h; simp only [sumBw]; omega
    · have := ih h; simp only [sumBw]; omega
theorem sumRemaining_findTask_fle  (k0 : Nat) (l0 : List DlTask) (e0 : DlTask) (h : findTask k0 l0 = some e0) : e0.remaining ≤ sumRemaining l0 := by
  induction l0 with
  | nil => simp [findTask] at h
  | cons a0 t0 ih =>
    simp only [findTask] at h; split at h
    · cases h; simp only [sumRemaining]; omega
    · have := ih h; simp only [sumRemaining]; omega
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
theorem NoDupNat_DlTask_tid_uq_hh (l : List DlTask) (hn : NoDupNat (l.map (·.tid))) (x y : DlTask) (hx : x ∈ l) (hy : y ∈ l) (e : x.tid = y.tid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_DlTask_tid_ax_hh (l : List DlTask) (a : DlTask) (hn : NoDupNat (l.map (·.tid))) (h : ∀ y ∈ l, y.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updateTask_yw (tid0 : Nat) (fn0 : DlTask → DlTask) (l : List DlTask) (x : DlTask) (h : x ∈ updateTask tid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.tid = tid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateTask] at h
  | cons a0 t ih => simp only [updateTask] at h; grind
theorem updateTask_yz_hh (tid0 : Nat) (fn0 : DlTask → DlTask) (l : List DlTask) (h : ∀ y ∈ l, y.tid ≠ tid0) : updateTask tid0 fn0 l = l := by
  induction l with
  | nil => simp [updateTask]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateTask, *]
theorem updateTask_tid_yk_hh (tid0 : Nat) (fn0 : DlTask → DlTask) (l : List DlTask) (hf : ∀ y, (fn0 y).tid = y.tid) (hn : (l.map (·.tid)).Nodup) (x : DlTask) (h : x ∈ updateTask tid0 fn0 l) : (x ∈ l ∧ x.tid ≠ tid0) ∨ ∃ y ∈ l, y.tid = tid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateTask] at h
  | cons a0 t ih => have hz := updateTask_yz_hh tid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateTask] at h; grind
theorem sumBw_updateTask_ym_hh  (tid0 : Nat) (fn0 : DlTask → DlTask) (l : List DlTask) (e : DlTask) (hn : (l.map (·.tid)).Nodup) (hm : e ∈ l) (hk : e.tid = tid0) : sumBw  (updateTask tid0 fn0 l) + sumBw  [e] = sumBw  l + sumBw  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateTask_yz_hh tid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateTask, sumBw, w, hk]; try omega
    · have := i g; have c : ¬ (a0.tid = tid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateTask, sumBw, c] at *; omega
theorem sumBw_updateTask_NoDupNat_yp_hh  (tid0 : Nat) (fn0 : DlTask → DlTask) (l : List DlTask) (e : DlTask) (hn : NoDupNat (l.map (·.tid))) (hm : e ∈ l) (hk : e.tid = tid0) : sumBw  (updateTask tid0 fn0 l) + sumBw  [e] = sumBw  l + sumBw  [fn0 e] := by
  rw [NoDupNat_n_hh] at hn; exact sumBw_updateTask_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumBw_updateTask_NoDupNat_yp_hh => sumBw  (updateTask tid0 fn0 l), e ∈ l
theorem sumRemaining_updateTask_ym_hh  (tid0 : Nat) (fn0 : DlTask → DlTask) (l : List DlTask) (e : DlTask) (hn : (l.map (·.tid)).Nodup) (hm : e ∈ l) (hk : e.tid = tid0) : sumRemaining  (updateTask tid0 fn0 l) + sumRemaining  [e] = sumRemaining  l + sumRemaining  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateTask_yz_hh tid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateTask, sumRemaining, w, hk]; try omega
    · have := i g; have c : ¬ (a0.tid = tid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateTask, sumRemaining, c] at *; omega
theorem sumRemaining_updateTask_NoDupNat_yp_hh  (tid0 : Nat) (fn0 : DlTask → DlTask) (l : List DlTask) (e : DlTask) (hn : NoDupNat (l.map (·.tid))) (hm : e ∈ l) (hk : e.tid = tid0) : sumRemaining  (updateTask tid0 fn0 l) + sumRemaining  [e] = sumRemaining  l + sumRemaining  [fn0 e] := by
  rw [NoDupNat_n_hh] at hn; exact sumRemaining_updateTask_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumRemaining_updateTask_NoDupNat_yp_hh => sumRemaining  (updateTask tid0 fn0 l), e ∈ l
theorem updateTask_findTask_fs (tid0 : Nat) (fn0 : DlTask → DlTask) (l : List DlTask) (hf : ∀ y, (fn0 y).tid = y.tid) : findTask tid0 (updateTask tid0 fn0 l) = (findTask tid0 l).map fn0 := by
  induction l with
  | nil => simp [updateTask, findTask]
  | cons a0 t ih => by_cases c : a0.tid = tid0 <;> simp [updateTask, findTask, c, hf, ih]
theorem updateTask_findTask_fo (tid0 : Nat) (fn0 : DlTask → DlTask) (l : List DlTask) (j : Nat) (hf : ∀ y, (fn0 y).tid = y.tid) (hj : j ≠ tid0) : findTask j (updateTask tid0 fn0 l) = findTask j l := by
  induction l with
  | nil => simp [updateTask, findTask]
  | cons a0 t ih => by_cases c : a0.tid = tid0 <;> by_cases c2 : a0.tid = j <;> simp [updateTask, findTask, c, c2, hf, ih] <;> simp_all
theorem updateTask_NoDupNat_ye_hh (tid0 : Nat) (fn0 : DlTask → DlTask) (l : List DlTask) (e x : DlTask) (hf : ∀ y, (fn0 y).tid = y.tid) (hn : NoDupNat (l.map (·.tid))) (hm : e ∈ l) (hk : e.tid = tid0) (h : x ∈ updateTask tid0 fn0 l) : (x ∈ l ∧ x.tid ≠ tid0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateTask_tid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_DlTask_tid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateTask_NoDupNat_ye_hh => x ∈ updateTask tid0 fn0 l, e ∈ l
theorem updateTask_NoDupNat_yk (tid0 : Nat) (fn0 : DlTask → DlTask) (l : List DlTask) (hf : ∀ y, (fn0 y).tid = y.tid) (hn : NoDupNat (l.map (·.tid))) (x : DlTask) (h : x ∈ updateTask tid0 fn0 l) : (x ∈ l ∧ x.tid ≠ tid0) ∨ ∃ y ∈ l, y.tid = tid0 ∧ x = fn0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateTask_tid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem removeTask_xs_hh (tid0 : Nat) (l : List DlTask) (x : DlTask) (r : List DlTask) (h : (removeTask tid0 l) = some (x, r)) : ∃ a b, l = a ++ x :: b ∧ r = a ++ b ∧ (x.tid == tid0) := by
  induction l generalizing r with
  | nil => simp [removeTask] at h
  | cons a0 t ih =>
    simp only [removeTask] at h ⊢
    first
    | (split at h
       · rename_i c; first | (cases h; exact ⟨[], t, rfl, by simp_all, by simp_all⟩) | exact ⟨a0, [], t, rfl, by simp_all, by simp_all⟩ | (simp_all; done)
       · rename_i c
         first
         | (obtain ⟨a, b, h1, h2, h3⟩ := ih h; exact ⟨a0 :: a, b, by rw [h1]; rfl, by simp_all, h3⟩)
         | (obtain ⟨y, a, b, h1, h2, h3⟩ := ih h; exact ⟨y, a0 :: a, b, by rw [h1]; rfl, by simp_all, h3⟩)
         | (split at h
            · cases h
            · rename_i e; cases h; obtain ⟨a, b, h1, h2, h3⟩ := ih _ e; exact ⟨a0 :: a, b, by rw [h1]; rfl, by rw [h2]; rfl, h3⟩)
         | (simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h; obtain ⟨⟨u, v⟩, e, e1, e2⟩ := h; subst e1; subst e2; obtain ⟨a, b, h1, h2, h3⟩ := ih _ e; exact ⟨a0 :: a, b, by rw [h1]; rfl, by rw [h2]; rfl, h3⟩))
    | grind
theorem removeTask_xl (tid0 : Nat) (l : List DlTask) (x : DlTask) (r : List DlTask) (h : (removeTask tid0 l) = some (x, r)) : r.length + 1 = l.length := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeTask_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem removeTask_xm (tid0 : Nat) (l : List DlTask) (x : DlTask) (r : List DlTask) (h : (removeTask tid0 l) = some (x, r)) : x ∈ l ∧ (x.tid == tid0) := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeTask_xs_hh (h := h)
  exact ⟨by rw [h1]; simp, h3⟩
theorem removeTask_xu (tid0 : Nat) (l : List DlTask) (x : DlTask) (r : List DlTask) (h : (removeTask tid0 l) = some (x, r)) (y : DlTask) (hy : y ∈ r) : y ∈ l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeTask_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem sumBw_xa_hh  (l m : List DlTask) : sumBw  (l ++ m) = sumBw  l + sumBw  m := by
  induction l with
  | nil => simp [sumBw]
  | cons a0 t ih => simp only [List.cons_append, sumBw, ih]; omega
theorem sumBw_removeTask_xt_hh  (tid0 : Nat) (l : List DlTask) (x : DlTask) (r : List DlTask) (h : (removeTask tid0 l) = some (x, r)) : sumBw  r + sumBw  [x] = sumBw  l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeTask_xs_hh (h := h)
  rw [h2, h1, sumBw_xa_hh, sumBw_xa_hh, show x :: b = [x] ++ b from rfl, sumBw_xa_hh]; omega
grind_pattern sumBw_removeTask_xt_hh => sumBw  r, removeTask tid0 l, some (x, r)
theorem sumRemaining_xa_hh  (l m : List DlTask) : sumRemaining  (l ++ m) = sumRemaining  l + sumRemaining  m := by
  induction l with
  | nil => simp [sumRemaining]
  | cons a0 t ih => simp only [List.cons_append, sumRemaining, ih]; omega
theorem sumRemaining_removeTask_xt_hh  (tid0 : Nat) (l : List DlTask) (x : DlTask) (r : List DlTask) (h : (removeTask tid0 l) = some (x, r)) : sumRemaining  r + sumRemaining  [x] = sumRemaining  l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeTask_xs_hh (h := h)
  rw [h2, h1, sumRemaining_xa_hh, sumRemaining_xa_hh, show x :: b = [x] ++ b from rfl, sumRemaining_xa_hh]; omega
grind_pattern sumRemaining_removeTask_xt_hh => sumRemaining  r, removeTask tid0 l, some (x, r)
theorem removeTask_tid_xn_hh (tid0 : Nat) (l : List DlTask) (x : DlTask) (r : List DlTask) (h : (removeTask tid0 l) = some (x, r)) (hn : (l.map (·.tid)).Nodup) : (r.map (·.tid)).Nodup := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeTask_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem NoDupNat_removeTask_tid_xp (tid0 : Nat) (l : List DlTask) (x : DlTask) (r : List DlTask) (h : (removeTask tid0 l) = some (x, r)) (hn : NoDupNat (l.map (·.tid))) : NoDupNat (r.map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; exact removeTask_tid_xn_hh (h := h) (hn := hn)
theorem findTask_pk_hh (tid0 : Nat) (l : List DlTask) (e : DlTask) (h : findTask tid0 l = some e) : e ∈ l ∧ (e.tid == tid0) := by
  induction l generalizing e with
  | nil => simp [findTask] at h
  | cons a0 t ih => first | grind [findTask] | (simp only [findTask] at h; (repeat' split at h) <;> grind)
grind_pattern findTask_pk_hh => findTask tid0 l, some e
theorem findTask_pk (tid0 : Nat) (l : List DlTask) (e : DlTask) (h : findTask tid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findTask] at h
  | cons a0 t ih => first | grind [findTask] | (simp only [findTask] at h; (repeat' split at h) <;> grind)
theorem sumBw_ml_hh  (l : List DlTask) (e : DlTask) (h : e ∈ l) : sumBw  [e] ≤ sumBw  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumBw]; omega
                    · have := ih g; simp only [sumBw] at *; omega
grind_pattern sumBw_ml_hh => sumBw  l, e ∈ l
theorem sumRemaining_ml_hh  (l : List DlTask) (e : DlTask) (h : e ∈ l) : sumRemaining  [e] ≤ sumRemaining  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumRemaining]; omega
                    · have := ih g; simp only [sumRemaining] at *; omega
grind_pattern sumRemaining_ml_hh => sumRemaining  l, e ∈ l
theorem updateTask_mp_hh (tid0 : Nat) (fn0 : DlTask → DlTask) (l : List DlTask) : updateTask tid0 fn0 l = l.map (fun y => (if y.tid == tid0 then fn0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updateTask, List.map_cons, ih]
theorem updateTask_mp_e_hh (tid0 : Nat) (fn0 : DlTask → DlTask) (l : List DlTask) (x : DlTask) (h : x ∈ updateTask tid0 fn0 l) : ∃ y ∈ l, x = (if y.tid == tid0 then fn0 y else y) := by
  rw [updateTask_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern updateTask_mp_e_hh => x ∈ updateTask tid0 fn0 l
--auto


set_option maxHeartbeats 0 in
theorem step_ok (s : DlState) (op : DlOp) (h : ValidDl s) : ValidDl (stepDl s op) := by
  simp only [ValidDl] at h
  cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidDl]); (repeat' apply And.intro)))
  · grind [NoDupNat, findTask, findTask_mem, findTask_none, findTask_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, findTask_pk]
  · grind [findTask, sumBw, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumBw_append, findTask_gs, findTask_gn, sumBw_app_add, sumBw_findTask_fle, findTask_pk]
  · grind [findTask, findTask_mem, findTask_none, findTask_isNone, findTask_gs, findTask_gn, findTask_pk]
  · grind [findTask, findTask_mem, findTask_none, findTask_isNone, findTask_gs, findTask_gn, findTask_pk]
  · grind [findTask, findTask_mem, findTask_none, findTask_isNone, findTask_gs, findTask_gn, findTask_pk]
  · grind [findTask, sumRemaining, findTask_mem, findTask_none, findTask_isNone, sumRemaining_findTask_le, sumRemaining_append, findTask_gs, findTask_gn, sumRemaining_app_add, sumRemaining_findTask_fle, findTask_pk]
  · grind [NoDupNat, findTask, updateTask, findTask_mem, findTask_none, findTask_isNone, NoDupNat_append, updateTask_len_le, updateTask_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_updateTask_id, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, findTask_pk]
  · grind [findTask, updateTask, sumBw, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumBw_append, updateTask_len_le, updateTask_len_eq, findTask_gs, findTask_gn, sumBw_app_add, sumBw_findTask_fle, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, findTask_pk]
  · omega
  · grind [findTask, updateTask, findTask_mem, findTask_none, findTask_isNone, updateTask_len_le, updateTask_len_eq, findTask_gs, findTask_gn, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, findTask_pk]
  · grind [findTask, updateTask, findTask_mem, findTask_none, findTask_isNone, updateTask_len_le, updateTask_len_eq, findTask_gs, findTask_gn, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, findTask_pk]
  · grind [findTask, updateTask, sumRemaining, findTask_mem, findTask_none, findTask_isNone, sumRemaining_findTask_le, sumRemaining_append, updateTask_len_le, updateTask_len_eq, findTask_gs, findTask_gn, sumRemaining_app_add, sumRemaining_findTask_fle, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, findTask_pk]
  · grind [NoDupNat, findTask, updateTask, findTask_mem, findTask_none, findTask_isNone, NoDupNat_append, updateTask_len_le, updateTask_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_updateTask_id, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, findTask_pk]
  · grind [findTask, updateTask, sumBw, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumBw_append, updateTask_len_le, updateTask_len_eq, findTask_gs, findTask_gn, sumBw_app_add, sumBw_findTask_fle, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, findTask_pk]
  · omega
  · grind [findTask, updateTask, findTask_mem, findTask_none, findTask_isNone, updateTask_len_le, updateTask_len_eq, findTask_gs, findTask_gn, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, findTask_pk]
  · grind [findTask, updateTask, findTask_mem, findTask_none, findTask_isNone, updateTask_len_le, updateTask_len_eq, findTask_gs, findTask_gn, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, findTask_pk]
  · grind [findTask, updateTask, sumRemaining, findTask_mem, findTask_none, findTask_isNone, sumRemaining_findTask_le, sumRemaining_append, updateTask_len_le, updateTask_len_eq, findTask_gs, findTask_gn, sumRemaining_app_add, sumRemaining_findTask_fle, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, findTask_pk]
  · grind [NoDupNat, findTask, updateTask, findTask_mem, findTask_none, findTask_isNone, NoDupNat_append, updateTask_len_le, updateTask_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_updateTask_id, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, findTask_pk]
  · grind [findTask, updateTask, sumBw, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumBw_append, updateTask_len_le, updateTask_len_eq, findTask_gs, findTask_gn, sumBw_app_add, sumBw_findTask_fle, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, findTask_pk]
  · omega
  · grind [findTask, updateTask, findTask_mem, findTask_none, findTask_isNone, updateTask_len_le, updateTask_len_eq, findTask_gs, findTask_gn, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, findTask_pk]
  · grind [findTask, updateTask, findTask_mem, findTask_none, findTask_isNone, updateTask_len_le, updateTask_len_eq, findTask_gs, findTask_gn, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, findTask_pk]
  · grind [findTask, updateTask, sumRemaining, findTask_mem, findTask_none, findTask_isNone, sumRemaining_findTask_le, sumRemaining_append, updateTask_len_le, updateTask_len_eq, findTask_gs, findTask_gn, sumRemaining_app_add, sumRemaining_findTask_fle, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, findTask_pk]
  · grind [NoDupNat, removeTask, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeTask_xl, removeTask_xm, removeTask_xu, NoDupNat_removeTask_tid_xp]
  · grind [removeTask, sumBw, sumBw_append, sumBw_app_add, removeTask_xl, removeTask_xm, removeTask_xu]
  · omega
  · grind [removeTask, removeTask_xl, removeTask_xm, removeTask_xu]
  · grind [removeTask, removeTask_xl, removeTask_xm, removeTask_xu]
  · grind [removeTask, sumRemaining, sumRemaining_append, sumRemaining_app_add, removeTask_xl, removeTask_xm, removeTask_xu]
theorem run_ok (ops : List DlOp) : ∀ s, ValidDl s → ValidDl (runDl s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidDl (initDl ) := by
  first | (simp [ValidDl, initDl, NoDupNat, findTask, updateTask, removeTask, sumBw, sumRemaining, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumRemaining_findTask_le, sumBw_append, sumRemaining_append, NoDupNat_append, updateTask_len_le, updateTask_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumRemaining_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateTask_id, sumBw_findTask_fle, sumRemaining_findTask_fle, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, removeTask_xl, removeTask_xm, removeTask_xu, NoDupNat_removeTask_tid_xp, findTask_pk]; done) | grind [ValidDl, initDl, NoDupNat, findTask, updateTask, removeTask, sumBw, sumRemaining, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumRemaining_findTask_le, sumBw_append, sumRemaining_append, NoDupNat_append, updateTask_len_le, updateTask_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumRemaining_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateTask_id, sumBw_findTask_fle, sumRemaining_findTask_fle, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, removeTask_xl, removeTask_xm, removeTask_xu, NoDupNat_removeTask_tid_xp, findTask_pk] | (simp [ValidDl, initDl, NoDupNat, findTask, updateTask, removeTask, sumBw, sumRemaining, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumRemaining_findTask_le, sumBw_append, sumRemaining_append, NoDupNat_append, updateTask_len_le, updateTask_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumRemaining_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateTask_id, sumBw_findTask_fle, sumRemaining_findTask_fle, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, removeTask_xl, removeTask_xm, removeTask_xu, NoDupNat_removeTask_tid_xp, findTask_pk]; omega)
theorem reach_ok  (ops : List DlOp) : ValidDl (runDl (initDl ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runDl (initDl ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDl, initDl, NoDupNat, findTask, updateTask, removeTask, sumBw, sumRemaining, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumRemaining_findTask_le, sumBw_append, sumRemaining_append, NoDupNat_append, updateTask_len_le, updateTask_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumRemaining_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateTask_id, sumBw_findTask_fle, sumRemaining_findTask_fle, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, removeTask_xl, removeTask_xm, removeTask_xu, NoDupNat_removeTask_tid_xp, findTask_pk]; done) | grind [ValidDl, initDl, NoDupNat, findTask, updateTask, removeTask, sumBw, sumRemaining, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumRemaining_findTask_le, sumBw_append, sumRemaining_append, NoDupNat_append, updateTask_len_le, updateTask_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumRemaining_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateTask_id, sumBw_findTask_fle, sumRemaining_findTask_fle, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, removeTask_xl, removeTask_xm, removeTask_xu, NoDupNat_removeTask_tid_xp, findTask_pk] | (simp [ValidDl, initDl, NoDupNat, findTask, updateTask, removeTask, sumBw, sumRemaining, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumRemaining_findTask_le, sumBw_append, sumRemaining_append, NoDupNat_append, updateTask_len_le, updateTask_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumRemaining_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateTask_id, sumBw_findTask_fle, sumRemaining_findTask_fle, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, removeTask_xl, removeTask_xm, removeTask_xu, NoDupNat_removeTask_tid_xp, findTask_pk]; omega))
  · (simp_all [NoDupNat, findTask, updateTask, removeTask, sumBw, sumRemaining, initDl, stepDl, runDl, ValidDl, dlWitnessTrace, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumRemaining_findTask_le, sumBw_append, sumRemaining_append, NoDupNat_append, updateTask_len_le, updateTask_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumRemaining_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateTask_id, sumBw_findTask_fle, sumRemaining_findTask_fle, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, removeTask_xl, removeTask_xm, removeTask_xu, NoDupNat_removeTask_tid_xp, findTask_pk]; done)
  · (simp_all [NoDupNat, findTask, updateTask, removeTask, sumBw, sumRemaining, initDl, stepDl, runDl, ValidDl, dlWitnessTrace, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumRemaining_findTask_le, sumBw_append, sumRemaining_append, NoDupNat_append, updateTask_len_le, updateTask_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumRemaining_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateTask_id, sumBw_findTask_fle, sumRemaining_findTask_fle, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, removeTask_xl, removeTask_xm, removeTask_xu, NoDupNat_removeTask_tid_xp, findTask_pk]; done)
  · (simp_all [NoDupNat, findTask, updateTask, removeTask, sumBw, sumRemaining, initDl, stepDl, runDl, ValidDl, dlWitnessTrace, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumRemaining_findTask_le, sumBw_append, sumRemaining_append, NoDupNat_append, updateTask_len_le, updateTask_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumRemaining_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateTask_id, sumBw_findTask_fle, sumRemaining_findTask_fle, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, removeTask_xl, removeTask_xm, removeTask_xu, NoDupNat_removeTask_tid_xp, findTask_pk]; done)
  · grind [ValidDl, stepDl, NoDupNat, findTask, updateTask, removeTask, sumBw, sumRemaining, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumRemaining_findTask_le, sumBw_append, sumRemaining_append, NoDupNat_append, updateTask_len_le, updateTask_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumRemaining_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateTask_id, sumBw_findTask_fle, sumRemaining_findTask_fle, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, removeTask_xl, removeTask_xm, removeTask_xu, NoDupNat_removeTask_tid_xp, findTask_pk]
  · grind [ValidDl, stepDl, NoDupNat, findTask, updateTask, removeTask, sumBw, sumRemaining, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumRemaining_findTask_le, sumBw_append, sumRemaining_append, NoDupNat_append, updateTask_len_le, updateTask_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumRemaining_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateTask_id, sumBw_findTask_fle, sumRemaining_findTask_fle, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, removeTask_xl, removeTask_xm, removeTask_xu, NoDupNat_removeTask_tid_xp, findTask_pk]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findTask, updateTask, removeTask, sumBw, sumRemaining, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumRemaining_findTask_le, sumBw_append, sumRemaining_append, NoDupNat_append, updateTask_len_le, updateTask_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumRemaining_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateTask_id, sumBw_findTask_fle, sumRemaining_findTask_fle, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, removeTask_xl, removeTask_xm, removeTask_xu, NoDupNat_removeTask_tid_xp, findTask_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findTask, updateTask, removeTask, sumBw, sumRemaining, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumRemaining_findTask_le, sumBw_append, sumRemaining_append, NoDupNat_append, updateTask_len_le, updateTask_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumRemaining_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateTask_id, sumBw_findTask_fle, sumRemaining_findTask_fle, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, removeTask_xl, removeTask_xm, removeTask_xu, NoDupNat_removeTask_tid_xp, findTask_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findTask, updateTask, removeTask, sumBw, sumRemaining, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumRemaining_findTask_le, sumBw_append, sumRemaining_append, NoDupNat_append, updateTask_len_le, updateTask_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumRemaining_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateTask_id, sumBw_findTask_fle, sumRemaining_findTask_fle, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, removeTask_xl, removeTask_xm, removeTask_xu, NoDupNat_removeTask_tid_xp, findTask_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findTask, updateTask, removeTask, sumBw, sumRemaining, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumRemaining_findTask_le, sumBw_append, sumRemaining_append, NoDupNat_append, updateTask_len_le, updateTask_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumRemaining_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateTask_id, sumBw_findTask_fle, sumRemaining_findTask_fle, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, removeTask_xl, removeTask_xm, removeTask_xu, NoDupNat_removeTask_tid_xp, findTask_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findTask, updateTask, removeTask, sumBw, sumRemaining, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumRemaining_findTask_le, sumBw_append, sumRemaining_append, NoDupNat_append, updateTask_len_le, updateTask_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumRemaining_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateTask_id, sumBw_findTask_fle, sumRemaining_findTask_fle, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, removeTask_xl, removeTask_xm, removeTask_xu, NoDupNat_removeTask_tid_xp, findTask_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findTask, updateTask, removeTask, sumBw, sumRemaining, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumRemaining_findTask_le, sumBw_append, sumRemaining_append, NoDupNat_append, updateTask_len_le, updateTask_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumRemaining_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateTask_id, sumBw_findTask_fle, sumRemaining_findTask_fle, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, removeTask_xl, removeTask_xm, removeTask_xu, NoDupNat_removeTask_tid_xp, findTask_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findTask, updateTask, removeTask, sumBw, sumRemaining, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumRemaining_findTask_le, sumBw_append, sumRemaining_append, NoDupNat_append, updateTask_len_le, updateTask_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumRemaining_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateTask_id, sumBw_findTask_fle, sumRemaining_findTask_fle, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, removeTask_xl, removeTask_xm, removeTask_xu, NoDupNat_removeTask_tid_xp, findTask_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findTask, updateTask, removeTask, sumBw, sumRemaining, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumRemaining_findTask_le, sumBw_append, sumRemaining_append, NoDupNat_append, updateTask_len_le, updateTask_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumRemaining_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateTask_id, sumBw_findTask_fle, sumRemaining_findTask_fle, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, removeTask_xl, removeTask_xm, removeTask_xu, NoDupNat_removeTask_tid_xp, findTask_pk]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
