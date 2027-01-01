/-
  AutoPrize (autoprize.org), problem linux-sched-deadline-cbs-admission-edf-throttle
  Accepted 2026-12-31, proof id 60215, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findDlTask_mem (k : Nat) (l : List DlTask) (e : DlTask) (h : findDlTask k l = some e) : e ∈ l ∧ e.tid = k := by
  induction l <;> first | grind [findDlTask] | grind (splits := 20) [findDlTask, Option.isSome]
theorem findDlTask_none (k : Nat) (l : List DlTask) (h : findDlTask k l = none) : ∀ e ∈ l, e.tid ≠ k := by
  induction l <;> first | grind [findDlTask] | grind (splits := 20) [findDlTask, Option.isSome]
theorem findDlTask_isNone (k : Nat) (l : List DlTask) (h : (findDlTask k l).isSome = false) : findDlTask k l = none := by
  induction l <;> first | grind [findDlTask, Option.isSome] | grind (splits := 20) [findDlTask, Option.isSome, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem updateDlTask_len_le (tid : Nat) (fn : DlTask → DlTask) (l : List DlTask) : (updateDlTask tid fn l).length ≤ l.length := by
  induction l <;> first | grind [updateDlTask] | grind (splits := 20) [updateDlTask, Option.isSome]
theorem updateDlTask_len_eq (tid : Nat) (fn : DlTask → DlTask) (l : List DlTask) : (updateDlTask tid fn l).length = l.length := by
  induction l <;> first | grind [updateDlTask] | grind (splits := 20) [updateDlTask, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findDlTask_gs (tid : Nat) (l : List DlTask) (x : DlTask) (h : findDlTask tid l = some x) : x ∈ l ∧ (x.tid == tid) := by
  induction l <;> first | grind [findDlTask] | grind (splits := 20) [findDlTask, Option.isSome]
theorem findDlTask_gn (tid : Nat) (l : List DlTask) (h : findDlTask tid l = none) : ∀ x ∈ l, ¬(x.tid == tid) := by
  induction l <;> first | grind [findDlTask] | grind (splits := 20) [findDlTask, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem sumBw_app_add (unit : Nat) (l m : List DlTask) : sumBw unit (l ++ m) = sumBw unit l + sumBw unit m := by
  induction l <;> first | grind [sumBw] | grind (splits := 20) [sumBw, Option.isSome]
theorem sumBw_findDlTask_ge (unit : Nat) (k : Nat) (l : List DlTask) (e : DlTask) (h : findDlTask k l = some e) : (taskBw unit e.runtime e.period) ≤ sumBw unit l := by
  induction l <;> first | grind [findDlTask, sumBw] | grind (splits := 20) [findDlTask, sumBw, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_tid_ap_id (a : DlTask) (l : List DlTask) (h : NoDupNat (l.map (·.tid))) (h2 : ∀ x ∈ l, x.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateDlTask_tid_s_hh (tid : Nat) (fn : DlTask → DlTask) (l : List DlTask) (hf_fn : ∀ x, (fn x).tid = x.tid) : ((updateDlTask tid fn l).map (·.tid)).Sublist (l.map (·.tid)) := by
  induction l with
  | nil => simp [updateDlTask]
  | cons a0 t ih =>
    simp only [updateDlTask, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_tid_updateDlTask_id (tid : Nat) (fn : DlTask → DlTask) (l : List DlTask) (hf_fn : ∀ x, (fn x).tid = x.tid) (h : NoDupNat (l.map (·.tid))) : NoDupNat ((updateDlTask tid fn l).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateDlTask_tid_s_hh tid fn l hf_fn)
theorem sumBw_findDlTask_fle (unit : Nat) (k0 : Nat) (l0 : List DlTask) (e0 : DlTask) (h : findDlTask k0 l0 = some e0) : taskBw unit e0.runtime e0.period ≤ sumBw unit l0 := by
  induction l0 with
  | nil => simp [findDlTask] at h
  | cons a0 t0 ih =>
    simp only [findDlTask] at h; split at h
    · cases h; simp only [sumBw]; omega
    · have := ih h; simp only [sumBw]; omega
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
theorem updateDlTask_yw (tid0 : Nat) (fn0 : DlTask → DlTask) (l : List DlTask) (x : DlTask) (h : x ∈ updateDlTask tid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.tid = tid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateDlTask] at h
  | cons a0 t ih => simp only [updateDlTask] at h; grind
theorem updateDlTask_yz_hh (tid0 : Nat) (fn0 : DlTask → DlTask) (l : List DlTask) (h : ∀ y ∈ l, y.tid ≠ tid0) : updateDlTask tid0 fn0 l = l := by
  induction l with
  | nil => simp [updateDlTask]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateDlTask, *]
theorem updateDlTask_tid_yk_hh (tid0 : Nat) (fn0 : DlTask → DlTask) (l : List DlTask) (hf : ∀ y, (fn0 y).tid = y.tid) (hn : (l.map (·.tid)).Nodup) (x : DlTask) (h : x ∈ updateDlTask tid0 fn0 l) : (x ∈ l ∧ x.tid ≠ tid0) ∨ ∃ y ∈ l, y.tid = tid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateDlTask] at h
  | cons a0 t ih => have hz := updateDlTask_yz_hh tid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateDlTask] at h; grind
theorem sumBw_updateDlTask_ym_hh (unit0 : Nat) (tid0 : Nat) (fn0 : DlTask → DlTask) (l : List DlTask) (e : DlTask) (hn : (l.map (·.tid)).Nodup) (hm : e ∈ l) (hk : e.tid = tid0) : sumBw unit0 (updateDlTask tid0 fn0 l) + sumBw unit0 [e] = sumBw unit0 l + sumBw unit0 [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateDlTask_yz_hh tid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateDlTask, sumBw, w, hk]; try omega
    · have := i g; have c : ¬ (a0.tid = tid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateDlTask, sumBw, c] at *; omega
theorem sumBw_updateDlTask_NoDupNat_yp_hh (unit0 : Nat) (tid0 : Nat) (fn0 : DlTask → DlTask) (l : List DlTask) (e : DlTask) (hn : NoDupNat (l.map (·.tid))) (hm : e ∈ l) (hk : e.tid = tid0) : sumBw unit0 (updateDlTask tid0 fn0 l) + sumBw unit0 [e] = sumBw unit0 l + sumBw unit0 [fn0 e] := by
  rw [NoDupNat_n_hh] at hn; exact sumBw_updateDlTask_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumBw_updateDlTask_NoDupNat_yp_hh => sumBw unit0 (updateDlTask tid0 fn0 l), e ∈ l
theorem updateDlTask_findDlTask_fs (tid0 : Nat) (fn0 : DlTask → DlTask) (l : List DlTask) (hf : ∀ y, (fn0 y).tid = y.tid) : findDlTask tid0 (updateDlTask tid0 fn0 l) = (findDlTask tid0 l).map fn0 := by
  induction l with
  | nil => simp [updateDlTask, findDlTask]
  | cons a0 t ih => by_cases c : a0.tid = tid0 <;> simp [updateDlTask, findDlTask, c, hf, ih]
theorem updateDlTask_findDlTask_fo (tid0 : Nat) (fn0 : DlTask → DlTask) (l : List DlTask) (j : Nat) (hf : ∀ y, (fn0 y).tid = y.tid) (hj : j ≠ tid0) : findDlTask j (updateDlTask tid0 fn0 l) = findDlTask j l := by
  induction l with
  | nil => simp [updateDlTask, findDlTask]
  | cons a0 t ih => by_cases c : a0.tid = tid0 <;> by_cases c2 : a0.tid = j <;> first | (simp [updateDlTask, findDlTask, c, c2, hf, ih]; done) | (simp [updateDlTask, findDlTask, c, c2, hf, ih] <;> simp_all; done) | grind [updateDlTask, findDlTask]
theorem updateDlTask_NoDupNat_yi_hh (tid0 : Nat) (fn0 : DlTask → DlTask) (l : List DlTask) (y : DlTask) (hn : NoDupNat (l.map (·.tid))) (h : y ∈ l) : (y ∈ updateDlTask tid0 fn0 l ∧ y.tid ≠ tid0) ∨ (fn0 y ∈ updateDlTask tid0 fn0 l ∧ y.tid = tid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateDlTask_yz_hh tid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.tid = tid0
      · exact Or.inr ⟨by simp [updateDlTask, c], c⟩
      · exact Or.inl ⟨by simp [updateDlTask, c], c⟩
    · by_cases c : a0.tid = tid0
      · have e : y.tid ≠ tid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateDlTask, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateDlTask, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateDlTask, c, q.1], q.2⟩
grind_pattern updateDlTask_NoDupNat_yi_hh => updateDlTask tid0 fn0 l, y ∈ l
theorem updateDlTask_NoDupNat_ye_hh (tid0 : Nat) (fn0 : DlTask → DlTask) (l : List DlTask) (e x : DlTask) (hf : ∀ y, (fn0 y).tid = y.tid) (hn : NoDupNat (l.map (·.tid))) (hm : e ∈ l) (hk : e.tid = tid0) (h : x ∈ updateDlTask tid0 fn0 l) : (x ∈ l ∧ x.tid ≠ tid0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateDlTask_tid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_DlTask_tid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateDlTask_NoDupNat_ye_hh => x ∈ updateDlTask tid0 fn0 l, e ∈ l
theorem updateDlTask_NoDupNat_yk (tid0 : Nat) (fn0 : DlTask → DlTask) (l : List DlTask) (hf : ∀ y, (fn0 y).tid = y.tid) (hn : NoDupNat (l.map (·.tid))) (x : DlTask) (h : x ∈ updateDlTask tid0 fn0 l) : (x ∈ l ∧ x.tid ≠ tid0) ∨ ∃ y ∈ l, y.tid = tid0 ∧ x = fn0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateDlTask_tid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem removeDlTask_xs_hh (tid0 : Nat) (l : List DlTask) (x : DlTask) (h : (removeDlTask tid0 l).2 = some x) : ∃ a b, l = a ++ x :: b ∧ (removeDlTask tid0 l).1 = a ++ b ∧ (x.tid == tid0) := by
  induction l with
  | nil => simp [removeDlTask] at h
  | cons a0 t ih =>
    simp only [removeDlTask] at h ⊢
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
theorem removeDlTask_xl (tid0 : Nat) (l : List DlTask) (x : DlTask) (h : (removeDlTask tid0 l).2 = some x) : (removeDlTask tid0 l).1.length + 1 = l.length := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeDlTask_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem removeDlTask_xm (tid0 : Nat) (l : List DlTask) (x : DlTask) (h : (removeDlTask tid0 l).2 = some x) : x ∈ l ∧ (x.tid == tid0) := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeDlTask_xs_hh (h := h)
  exact ⟨by rw [h1]; simp, h3⟩
theorem removeDlTask_xu (tid0 : Nat) (l : List DlTask) (x : DlTask) (h : (removeDlTask tid0 l).2 = some x) (y : DlTask) (hy : y ∈ (removeDlTask tid0 l).1) : y ∈ l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeDlTask_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem removeDlTask_xv (tid0 : Nat) (l : List DlTask) (x : DlTask) (h : (removeDlTask tid0 l).2 = some x) (y : DlTask) (hy : y ∈ l) (hc : ¬ (y.tid == tid0)) : y ∈ (removeDlTask tid0 l).1 := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeDlTask_xs_hh (h := h)
  rw [h1] at hy; rw [h2]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g | g
  · exact Or.inl g
  · subst g; exact absurd h3 hc
  · exact Or.inr g
theorem sumBw_xa_hh (unit0 : Nat) (l m : List DlTask) : sumBw unit0 (l ++ m) = sumBw unit0 l + sumBw unit0 m := by
  induction l with
  | nil => simp [sumBw]
  | cons a0 t ih => simp only [List.cons_append, sumBw, ih]; omega
theorem sumBw_removeDlTask_xt_hh (unit0 : Nat) (tid0 : Nat) (l : List DlTask) (x : DlTask) (h : (removeDlTask tid0 l).2 = some x) : sumBw unit0 (removeDlTask tid0 l).1 + sumBw unit0 [x] = sumBw unit0 l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeDlTask_xs_hh (h := h)
  rw [h2, h1, sumBw_xa_hh, sumBw_xa_hh, show x :: b = [x] ++ b from rfl, sumBw_xa_hh]; omega
grind_pattern sumBw_removeDlTask_xt_hh => sumBw unit0 (removeDlTask tid0 l).1, some x
theorem removeDlTask_tid_xn_hh (tid0 : Nat) (l : List DlTask) (x : DlTask) (h : (removeDlTask tid0 l).2 = some x) (hn : (l.map (·.tid)).Nodup) : ((removeDlTask tid0 l).1.map (·.tid)).Nodup := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeDlTask_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem NoDupNat_removeDlTask_tid_xp (tid0 : Nat) (l : List DlTask) (x : DlTask) (h : (removeDlTask tid0 l).2 = some x) (hn : NoDupNat (l.map (·.tid))) : NoDupNat ((removeDlTask tid0 l).1.map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; exact removeDlTask_tid_xn_hh (h := h) (hn := hn)
theorem findDlTask_pk_hh (tid0 : Nat) (l : List DlTask) (e : DlTask) (h : findDlTask tid0 l = some e) : e ∈ l ∧ (e.tid == tid0) := by
  induction l generalizing e with
  | nil => simp [findDlTask] at h
  | cons a0 t ih => first | grind [findDlTask] | (simp only [findDlTask] at h; (repeat' split at h) <;> grind)
grind_pattern findDlTask_pk_hh => findDlTask tid0 l, some e
theorem findDlTask_pk (tid0 : Nat) (l : List DlTask) (e : DlTask) (h : findDlTask tid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findDlTask] at h
  | cons a0 t ih => first | grind [findDlTask] | (simp only [findDlTask] at h; (repeat' split at h) <;> grind)
theorem pickEarliestAux_pk  (l : List DlTask) : ∀ (best0 : Option DlTask) (e : DlTask) (h : pickEarliestAux best0 l = some e), best0 = some e ∨ e ∈ l := by
  induction l with
  | nil => intro o e h; simp [pickEarliestAux] at h; simp [h]
  | cons a0 t ih => intro o e h; first | grind [pickEarliestAux] | (cases o <;> simp only [pickEarliestAux] at h <;> grind)
theorem pickEarliestRunnable_pk (ts0 : List DlTask) (e : DlTask) (h : pickEarliestRunnable ts0 = some e) : e ∈ ts0 := by
  grind [pickEarliestRunnable, findDlTask_pk, pickEarliestAux_pk, List.mem_filter]
theorem sumBw_ml_hh (unit0 : Nat) (l : List DlTask) (e : DlTask) (h : e ∈ l) : sumBw unit0 [e] ≤ sumBw unit0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumBw]; omega
                    · have := ih g; simp only [sumBw] at *; omega
grind_pattern sumBw_ml_hh => sumBw unit0 l, e ∈ l
theorem updateDlTask_mp_hh (tid0 : Nat) (fn0 : DlTask → DlTask) (l : List DlTask) : updateDlTask tid0 fn0 l = l.map (fun y => (if y.tid == tid0 then fn0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updateDlTask, List.map_cons, ih]
theorem updateDlTask_mp_e_hh (tid0 : Nat) (fn0 : DlTask → DlTask) (l : List DlTask) (x : DlTask) (h : x ∈ updateDlTask tid0 fn0 l) : ∃ y ∈ l, x = (if y.tid == tid0 then fn0 y else y) := by
  rw [updateDlTask_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern updateDlTask_mp_e_hh => x ∈ updateDlTask tid0 fn0 l
--auto
theorem pk (l : List DlTask) : ∀ o c, pickEarliestAux o l = some c → (∀ b, o = some b → b.throttled = false) → c.throttled = false ∧ (∀ b, o = some b → c.deadline ≤ b.deadline) ∧ ∀ u ∈ l, u.throttled = false → c.deadline ≤ u.deadline := by
  induction l with
  | nil => intro o c h hb; simp only [pickEarliestAux] at h; subst h; exact ⟨hb _ rfl, fun b e => by cases e; exact Nat.le_refl _, by simp⟩
  | cons a t ih =>
    intro o c h hb; simp only [pickEarliestAux] at h; split at h
    · rename_i u; have i := ih _ _ h hb; refine ⟨i.1, i.2.1, fun x hx hE => ?_⟩; rcases List.mem_cons.1 hx with g | g
      · subst g; simp_all
      · exact i.2.2 x g hE
    · rename_i u; cases o with
      | none => have i := ih _ _ h (by intro b e; cases e; simpa using u); have j := i.2.1 _ rfl; refine ⟨i.1, by simp, fun x hx hE => ?_⟩; rcases List.mem_cons.1 hx with g | g
                · subst g; exact j
                · exact i.2.2 x g hE
      | some b0 =>
        have hb0 := hb _ rfl; have ha : a.throttled = false := by simpa using u
        by_cases v : a.deadline < b0.deadline
        · simp only [v, decide_true, if_true] at h; have i := ih _ _ h (by intro b e; cases e; exact ha); have j := i.2.1 _ rfl
          refine ⟨i.1, fun b e => by cases e; omega, fun x hx hE => ?_⟩; rcases List.mem_cons.1 hx with g | g
          · subst g; exact j
          · exact i.2.2 x g hE
        · simp only [v, decide_false, Bool.false_eq_true, if_false] at h; have i := ih _ _ h (by intro b e; cases e; exact hb0); have j := i.2.1 _ rfl
          refine ⟨i.1, fun b e => by cases e; exact j, fun x hx hE => ?_⟩; rcases List.mem_cons.1 hx with g | g
          · subst g; omega
          · exact i.2.2 x g hE
--nohint pk


set_option maxHeartbeats 0 in
theorem step_ok (s : DlState) (op : DlOp) (h : ValidDl s) : ValidDl (stepDl s op) := by
  simp only [ValidDl] at h
  cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidDl]); (repeat' apply And.intro)))
  · grind [NoDupNat, taskBw, findDlTask, findDlTask_mem, findDlTask_none, findDlTask_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findDlTask_gs, findDlTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, findDlTask_pk]
  · grind [taskBw, sumBw, findDlTask, findDlTask_mem, findDlTask_none, findDlTask_isNone, findDlTask_gs, findDlTask_gn, sumBw_app_add, sumBw_findDlTask_ge, sumBw_findDlTask_fle, findDlTask_pk]
  · grind [taskBw, findDlTask, findDlTask_mem, findDlTask_none, findDlTask_isNone, findDlTask_gs, findDlTask_gn, findDlTask_pk]
  · grind [taskBw, findDlTask, findDlTask_mem, findDlTask_none, findDlTask_isNone, findDlTask_gs, findDlTask_gn, findDlTask_pk]
  · grind [NoDupNat, removeDlTask, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupNat_removeDlTask_tid_xp]
  · grind [taskBw, sumBw, removeDlTask, sumBw_app_add, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv]
  · omega
  · grind [removeDlTask, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv]
  · grind [NoDupNat, updateDlTask, pickEarliestAux, pickEarliestRunnable, NoDupNat_append, updateDlTask_len_le, updateDlTask_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_updateDlTask_id, updateDlTask_yw, updateDlTask_NoDupNat_yk, pickEarliestAux_pk, pickEarliestRunnable_pk]
  · grind [sumBw, updateDlTask, pickEarliestAux, pickEarliestRunnable, updateDlTask_len_le, updateDlTask_len_eq, sumBw_app_add, updateDlTask_yw, pickEarliestAux_pk, pickEarliestRunnable_pk]
  · omega
  · grind [updateDlTask, pickEarliestAux, pickEarliestRunnable, updateDlTask_len_le, updateDlTask_len_eq, updateDlTask_yw, pickEarliestAux_pk, pickEarliestRunnable_pk]
  · grind [NoDupNat, updateDlTask, pickEarliestAux, pickEarliestRunnable, NoDupNat_append, updateDlTask_len_le, updateDlTask_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_updateDlTask_id, updateDlTask_yw, updateDlTask_NoDupNat_yk, pickEarliestAux_pk, pickEarliestRunnable_pk]
  · grind [sumBw, updateDlTask, pickEarliestAux, pickEarliestRunnable, updateDlTask_len_le, updateDlTask_len_eq, sumBw_app_add, updateDlTask_yw, pickEarliestAux_pk, pickEarliestRunnable_pk]
  · omega
  · grind [updateDlTask, pickEarliestAux, pickEarliestRunnable, updateDlTask_len_le, updateDlTask_len_eq, updateDlTask_yw, pickEarliestAux_pk, pickEarliestRunnable_pk]
  · grind [NoDupNat, findDlTask, updateDlTask, findDlTask_mem, findDlTask_none, findDlTask_isNone, NoDupNat_append, updateDlTask_len_le, updateDlTask_len_eq, NoDupNat_app, NoDupNat_cat, findDlTask_gs, findDlTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_updateDlTask_id, updateDlTask_yw, updateDlTask_findDlTask_fs, updateDlTask_findDlTask_fo, updateDlTask_NoDupNat_yk, findDlTask_pk]
  · grind [sumBw, findDlTask, updateDlTask, findDlTask_mem, findDlTask_none, findDlTask_isNone, updateDlTask_len_le, updateDlTask_len_eq, findDlTask_gs, findDlTask_gn, sumBw_app_add, updateDlTask_yw, updateDlTask_findDlTask_fs, updateDlTask_findDlTask_fo, findDlTask_pk]
  · omega
  · grind [findDlTask, updateDlTask, findDlTask_mem, findDlTask_none, findDlTask_isNone, updateDlTask_len_le, updateDlTask_len_eq, findDlTask_gs, findDlTask_gn, updateDlTask_yw, updateDlTask_findDlTask_fs, updateDlTask_findDlTask_fo, findDlTask_pk]
theorem run_ok (ops : List DlOp) : ∀ s, ValidDl s → ValidDl (runDl s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (bwCap bwUnit : Nat) : ValidDl (initDl bwCap bwUnit) := by
  first | (simp [ValidDl, initDl, NoDupNat, taskBw, sumBw, findDlTask, updateDlTask, removeDlTask, pickEarliestAux, pickEarliestRunnable, findDlTask_mem, findDlTask_none, findDlTask_isNone, NoDupNat_append, updateDlTask_len_le, updateDlTask_len_eq, NoDupNat_app, NoDupNat_cat, findDlTask_gs, findDlTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumBw_findDlTask_ge, NoDupNat_tid_ap_id, NoDupNat_tid_updateDlTask_id, sumBw_findDlTask_fle, updateDlTask_yw, updateDlTask_findDlTask_fs, updateDlTask_findDlTask_fo, updateDlTask_NoDupNat_yk, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupNat_removeDlTask_tid_xp, findDlTask_pk, pickEarliestAux_pk, pickEarliestRunnable_pk]; done) | grind [ValidDl, initDl, NoDupNat, taskBw, sumBw, findDlTask, updateDlTask, removeDlTask, pickEarliestAux, pickEarliestRunnable, findDlTask_mem, findDlTask_none, findDlTask_isNone, NoDupNat_append, updateDlTask_len_le, updateDlTask_len_eq, NoDupNat_app, NoDupNat_cat, findDlTask_gs, findDlTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumBw_findDlTask_ge, NoDupNat_tid_ap_id, NoDupNat_tid_updateDlTask_id, sumBw_findDlTask_fle, updateDlTask_yw, updateDlTask_findDlTask_fs, updateDlTask_findDlTask_fo, updateDlTask_NoDupNat_yk, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupNat_removeDlTask_tid_xp, findDlTask_pk, pickEarliestAux_pk, pickEarliestRunnable_pk] | (simp [ValidDl, initDl, NoDupNat, taskBw, sumBw, findDlTask, updateDlTask, removeDlTask, pickEarliestAux, pickEarliestRunnable, findDlTask_mem, findDlTask_none, findDlTask_isNone, NoDupNat_append, updateDlTask_len_le, updateDlTask_len_eq, NoDupNat_app, NoDupNat_cat, findDlTask_gs, findDlTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumBw_findDlTask_ge, NoDupNat_tid_ap_id, NoDupNat_tid_updateDlTask_id, sumBw_findDlTask_fle, updateDlTask_yw, updateDlTask_findDlTask_fs, updateDlTask_findDlTask_fo, updateDlTask_NoDupNat_yk, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupNat_removeDlTask_tid_xp, findDlTask_pk, pickEarliestAux_pk, pickEarliestRunnable_pk]; omega)
theorem reach_ok (bwCap bwUnit : Nat) (ops : List DlOp) : ValidDl (runDl (initDl bwCap bwUnit) ops) := run_ok ops _ (init_ok bwCap bwUnit)
grind_pattern reach_ok => runDl (initDl bwCap bwUnit) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDl, initDl, NoDupNat, taskBw, sumBw, findDlTask, updateDlTask, removeDlTask, pickEarliestAux, pickEarliestRunnable, findDlTask_mem, findDlTask_none, findDlTask_isNone, NoDupNat_append, updateDlTask_len_le, updateDlTask_len_eq, NoDupNat_app, NoDupNat_cat, findDlTask_gs, findDlTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumBw_findDlTask_ge, NoDupNat_tid_ap_id, NoDupNat_tid_updateDlTask_id, sumBw_findDlTask_fle, updateDlTask_yw, updateDlTask_findDlTask_fs, updateDlTask_findDlTask_fo, updateDlTask_NoDupNat_yk, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupNat_removeDlTask_tid_xp, findDlTask_pk, pickEarliestAux_pk, pickEarliestRunnable_pk]; done) | grind [ValidDl, initDl, NoDupNat, taskBw, sumBw, findDlTask, updateDlTask, removeDlTask, pickEarliestAux, pickEarliestRunnable, findDlTask_mem, findDlTask_none, findDlTask_isNone, NoDupNat_append, updateDlTask_len_le, updateDlTask_len_eq, NoDupNat_app, NoDupNat_cat, findDlTask_gs, findDlTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumBw_findDlTask_ge, NoDupNat_tid_ap_id, NoDupNat_tid_updateDlTask_id, sumBw_findDlTask_fle, updateDlTask_yw, updateDlTask_findDlTask_fs, updateDlTask_findDlTask_fo, updateDlTask_NoDupNat_yk, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupNat_removeDlTask_tid_xp, findDlTask_pk, pickEarliestAux_pk, pickEarliestRunnable_pk] | (simp [ValidDl, initDl, NoDupNat, taskBw, sumBw, findDlTask, updateDlTask, removeDlTask, pickEarliestAux, pickEarliestRunnable, findDlTask_mem, findDlTask_none, findDlTask_isNone, NoDupNat_append, updateDlTask_len_le, updateDlTask_len_eq, NoDupNat_app, NoDupNat_cat, findDlTask_gs, findDlTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumBw_findDlTask_ge, NoDupNat_tid_ap_id, NoDupNat_tid_updateDlTask_id, sumBw_findDlTask_fle, updateDlTask_yw, updateDlTask_findDlTask_fs, updateDlTask_findDlTask_fo, updateDlTask_NoDupNat_yk, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupNat_removeDlTask_tid_xp, findDlTask_pk, pickEarliestAux_pk, pickEarliestRunnable_pk]; omega))
  · (simp_all [NoDupNat, taskBw, sumBw, findDlTask, updateDlTask, removeDlTask, pickEarliestAux, pickEarliestRunnable, initDl, stepDl, runDl, ValidDl, dlWitnessTrace, findDlTask_mem, findDlTask_none, findDlTask_isNone, NoDupNat_append, updateDlTask_len_le, updateDlTask_len_eq, NoDupNat_app, NoDupNat_cat, findDlTask_gs, findDlTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumBw_findDlTask_ge, NoDupNat_tid_ap_id, NoDupNat_tid_updateDlTask_id, sumBw_findDlTask_fle, updateDlTask_yw, updateDlTask_findDlTask_fs, updateDlTask_findDlTask_fo, updateDlTask_NoDupNat_yk, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupNat_removeDlTask_tid_xp, findDlTask_pk, pickEarliestAux_pk, pickEarliestRunnable_pk]; done)
  · exact (pk _ _ _ (by assumption) (by simp)).1
  · exact (pk _ _ _ (by assumption) (by simp)).2.2 _ (by assumption) (by assumption)
  · grind [ValidDl, stepDl, NoDupNat, taskBw, sumBw, findDlTask, updateDlTask, removeDlTask, pickEarliestAux, pickEarliestRunnable, findDlTask_mem, findDlTask_none, findDlTask_isNone, NoDupNat_append, updateDlTask_len_le, updateDlTask_len_eq, NoDupNat_app, NoDupNat_cat, findDlTask_gs, findDlTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumBw_findDlTask_ge, NoDupNat_tid_ap_id, NoDupNat_tid_updateDlTask_id, sumBw_findDlTask_fle, updateDlTask_yw, updateDlTask_findDlTask_fs, updateDlTask_findDlTask_fo, updateDlTask_NoDupNat_yk, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupNat_removeDlTask_tid_xp, findDlTask_pk, pickEarliestAux_pk, pickEarliestRunnable_pk]
  · grind [ValidDl, stepDl, NoDupNat, taskBw, sumBw, findDlTask, updateDlTask, removeDlTask, pickEarliestAux, pickEarliestRunnable, findDlTask_mem, findDlTask_none, findDlTask_isNone, NoDupNat_append, updateDlTask_len_le, updateDlTask_len_eq, NoDupNat_app, NoDupNat_cat, findDlTask_gs, findDlTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumBw_findDlTask_ge, NoDupNat_tid_ap_id, NoDupNat_tid_updateDlTask_id, sumBw_findDlTask_fle, updateDlTask_yw, updateDlTask_findDlTask_fs, updateDlTask_findDlTask_fo, updateDlTask_NoDupNat_yk, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupNat_removeDlTask_tid_xp, findDlTask_pk, pickEarliestAux_pk, pickEarliestRunnable_pk]
  · grind [ValidDl, stepDl, NoDupNat, taskBw, sumBw, findDlTask, updateDlTask, removeDlTask, pickEarliestAux, pickEarliestRunnable, findDlTask_mem, findDlTask_none, findDlTask_isNone, NoDupNat_append, updateDlTask_len_le, updateDlTask_len_eq, NoDupNat_app, NoDupNat_cat, findDlTask_gs, findDlTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumBw_findDlTask_ge, NoDupNat_tid_ap_id, NoDupNat_tid_updateDlTask_id, sumBw_findDlTask_fle, updateDlTask_yw, updateDlTask_findDlTask_fs, updateDlTask_findDlTask_fo, updateDlTask_NoDupNat_yk, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupNat_removeDlTask_tid_xp, findDlTask_pk, pickEarliestAux_pk, pickEarliestRunnable_pk]
  · grind [ValidDl, stepDl, NoDupNat, taskBw, sumBw, findDlTask, updateDlTask, removeDlTask, pickEarliestAux, pickEarliestRunnable, findDlTask_mem, findDlTask_none, findDlTask_isNone, NoDupNat_append, updateDlTask_len_le, updateDlTask_len_eq, NoDupNat_app, NoDupNat_cat, findDlTask_gs, findDlTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumBw_findDlTask_ge, NoDupNat_tid_ap_id, NoDupNat_tid_updateDlTask_id, sumBw_findDlTask_fle, updateDlTask_yw, updateDlTask_findDlTask_fs, updateDlTask_findDlTask_fo, updateDlTask_NoDupNat_yk, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupNat_removeDlTask_tid_xp, findDlTask_pk, pickEarliestAux_pk, pickEarliestRunnable_pk]
  · grind [ValidDl, stepDl, NoDupNat, taskBw, sumBw, findDlTask, updateDlTask, removeDlTask, pickEarliestAux, pickEarliestRunnable, findDlTask_mem, findDlTask_none, findDlTask_isNone, NoDupNat_append, updateDlTask_len_le, updateDlTask_len_eq, NoDupNat_app, NoDupNat_cat, findDlTask_gs, findDlTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumBw_findDlTask_ge, NoDupNat_tid_ap_id, NoDupNat_tid_updateDlTask_id, sumBw_findDlTask_fle, updateDlTask_yw, updateDlTask_findDlTask_fs, updateDlTask_findDlTask_fo, updateDlTask_NoDupNat_yk, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupNat_removeDlTask_tid_xp, findDlTask_pk, pickEarliestAux_pk, pickEarliestRunnable_pk]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, taskBw, sumBw, findDlTask, updateDlTask, removeDlTask, pickEarliestAux, pickEarliestRunnable, findDlTask_mem, findDlTask_none, findDlTask_isNone, NoDupNat_append, updateDlTask_len_le, updateDlTask_len_eq, NoDupNat_app, NoDupNat_cat, findDlTask_gs, findDlTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumBw_findDlTask_ge, NoDupNat_tid_ap_id, NoDupNat_tid_updateDlTask_id, sumBw_findDlTask_fle, updateDlTask_yw, updateDlTask_findDlTask_fs, updateDlTask_findDlTask_fo, updateDlTask_NoDupNat_yk, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupNat_removeDlTask_tid_xp, findDlTask_pk, pickEarliestAux_pk, pickEarliestRunnable_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, taskBw, sumBw, findDlTask, updateDlTask, removeDlTask, pickEarliestAux, pickEarliestRunnable, findDlTask_mem, findDlTask_none, findDlTask_isNone, NoDupNat_append, updateDlTask_len_le, updateDlTask_len_eq, NoDupNat_app, NoDupNat_cat, findDlTask_gs, findDlTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumBw_findDlTask_ge, NoDupNat_tid_ap_id, NoDupNat_tid_updateDlTask_id, sumBw_findDlTask_fle, updateDlTask_yw, updateDlTask_findDlTask_fs, updateDlTask_findDlTask_fo, updateDlTask_NoDupNat_yk, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupNat_removeDlTask_tid_xp, findDlTask_pk, pickEarliestAux_pk, pickEarliestRunnable_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, taskBw, sumBw, findDlTask, updateDlTask, removeDlTask, pickEarliestAux, pickEarliestRunnable, findDlTask_mem, findDlTask_none, findDlTask_isNone, NoDupNat_append, updateDlTask_len_le, updateDlTask_len_eq, NoDupNat_app, NoDupNat_cat, findDlTask_gs, findDlTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumBw_findDlTask_ge, NoDupNat_tid_ap_id, NoDupNat_tid_updateDlTask_id, sumBw_findDlTask_fle, updateDlTask_yw, updateDlTask_findDlTask_fs, updateDlTask_findDlTask_fo, updateDlTask_NoDupNat_yk, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupNat_removeDlTask_tid_xp, findDlTask_pk, pickEarliestAux_pk, pickEarliestRunnable_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, taskBw, sumBw, findDlTask, updateDlTask, removeDlTask, pickEarliestAux, pickEarliestRunnable, findDlTask_mem, findDlTask_none, findDlTask_isNone, NoDupNat_append, updateDlTask_len_le, updateDlTask_len_eq, NoDupNat_app, NoDupNat_cat, findDlTask_gs, findDlTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumBw_findDlTask_ge, NoDupNat_tid_ap_id, NoDupNat_tid_updateDlTask_id, sumBw_findDlTask_fle, updateDlTask_yw, updateDlTask_findDlTask_fs, updateDlTask_findDlTask_fo, updateDlTask_NoDupNat_yk, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupNat_removeDlTask_tid_xp, findDlTask_pk, pickEarliestAux_pk, pickEarliestRunnable_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, taskBw, sumBw, findDlTask, updateDlTask, removeDlTask, pickEarliestAux, pickEarliestRunnable, findDlTask_mem, findDlTask_none, findDlTask_isNone, NoDupNat_append, updateDlTask_len_le, updateDlTask_len_eq, NoDupNat_app, NoDupNat_cat, findDlTask_gs, findDlTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumBw_findDlTask_ge, NoDupNat_tid_ap_id, NoDupNat_tid_updateDlTask_id, sumBw_findDlTask_fle, updateDlTask_yw, updateDlTask_findDlTask_fs, updateDlTask_findDlTask_fo, updateDlTask_NoDupNat_yk, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupNat_removeDlTask_tid_xp, findDlTask_pk, pickEarliestAux_pk, pickEarliestRunnable_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, taskBw, sumBw, findDlTask, updateDlTask, removeDlTask, pickEarliestAux, pickEarliestRunnable, findDlTask_mem, findDlTask_none, findDlTask_isNone, NoDupNat_append, updateDlTask_len_le, updateDlTask_len_eq, NoDupNat_app, NoDupNat_cat, findDlTask_gs, findDlTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumBw_findDlTask_ge, NoDupNat_tid_ap_id, NoDupNat_tid_updateDlTask_id, sumBw_findDlTask_fle, updateDlTask_yw, updateDlTask_findDlTask_fs, updateDlTask_findDlTask_fo, updateDlTask_NoDupNat_yk, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupNat_removeDlTask_tid_xp, findDlTask_pk, pickEarliestAux_pk, pickEarliestRunnable_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, taskBw, sumBw, findDlTask, updateDlTask, removeDlTask, pickEarliestAux, pickEarliestRunnable, findDlTask_mem, findDlTask_none, findDlTask_isNone, NoDupNat_append, updateDlTask_len_le, updateDlTask_len_eq, NoDupNat_app, NoDupNat_cat, findDlTask_gs, findDlTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumBw_findDlTask_ge, NoDupNat_tid_ap_id, NoDupNat_tid_updateDlTask_id, sumBw_findDlTask_fle, updateDlTask_yw, updateDlTask_findDlTask_fs, updateDlTask_findDlTask_fo, updateDlTask_NoDupNat_yk, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupNat_removeDlTask_tid_xp, findDlTask_pk, pickEarliestAux_pk, pickEarliestRunnable_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, taskBw, sumBw, findDlTask, updateDlTask, removeDlTask, pickEarliestAux, pickEarliestRunnable, findDlTask_mem, findDlTask_none, findDlTask_isNone, NoDupNat_append, updateDlTask_len_le, updateDlTask_len_eq, NoDupNat_app, NoDupNat_cat, findDlTask_gs, findDlTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBw_app_add, sumBw_findDlTask_ge, NoDupNat_tid_ap_id, NoDupNat_tid_updateDlTask_id, sumBw_findDlTask_fle, updateDlTask_yw, updateDlTask_findDlTask_fs, updateDlTask_findDlTask_fo, updateDlTask_NoDupNat_yk, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupNat_removeDlTask_tid_xp, findDlTask_pk, pickEarliestAux_pk, pickEarliestRunnable_pk]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
