/-
  AutoPrize (autoprize.org), problem linux-workqueue-pwq-max-active-flush-barrier
  Accepted 2026-12-31, proof id 60025, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem hasColor_ex_color (k : Nat) (l : List WorkItem) : hasColor k l = true ↔ ∃ e ∈ l, e.color = k := by
  induction l <;> first | grind [hasColor] | grind (splits := 20) [hasColor, Option.isSome]
theorem hasColor_gx (c : Nat) (l : List WorkItem) : hasColor c l = true ↔ ∃ x ∈ l, ((x.color == c)) := by
  induction l <;> first | grind [hasColor] | grind (splits := 20) [hasColor, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem hasColor_app_or (c : Nat) (l m : List WorkItem) : hasColor c (l ++ m) = (hasColor c l || hasColor c m) := by
  induction l <;> first | grind [hasColor] | grind (splits := 20) [hasColor, Option.isSome]
theorem removeWork_pm (k : Nat) (l : List WorkItem) (x : WorkItem) (h : x ∈ (removeWork k l).1) : x ∈ l := by
  induction l <;> first | grind [removeWork] | grind (splits := 20) [removeWork, Option.isSome]
theorem removeWork_pl (k : Nat) (l : List WorkItem) (h : (removeWork k l).2 = true) : (removeWork k l).1.length + 1 = l.length := by
  induction l <;> first | grind [removeWork] | grind (splits := 20) [removeWork, Option.isSome]
theorem removeWork_pf (k : Nat) (l : List WorkItem) (h : (removeWork k l).2 = false) : (removeWork k l).1 = l := by
  induction l <;> first | grind [removeWork] | grind (splits := 20) [removeWork, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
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
theorem NoDupNat_WorkItem_id_uq_hh (l : List WorkItem) (hn : NoDupNat (l.map (·.id))) (x y : WorkItem) (hx : x ∈ l) (hy : y ∈ l) (e : x.id = y.id) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_WorkItem_id_ax_hh (l : List WorkItem) (a : WorkItem) (hn : NoDupNat (l.map (·.id))) (h : ∀ y ∈ l, y.id ≠ a.id) : NoDupNat ((l ++ [a]).map (·.id)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem removeWork_xs_hh (id0 : Nat) (l : List WorkItem) (h : (removeWork id0 l).2 = true) : ∃ x a b, l = a ++ x :: b ∧ (removeWork id0 l).1 = a ++ b ∧ (x.id == id0) := by
  induction l with
  | nil => simp [removeWork] at h
  | cons a0 t ih =>
    simp only [removeWork] at h ⊢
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
theorem removeWork_xl (id0 : Nat) (l : List WorkItem) (h : (removeWork id0 l).2 = true) : (removeWork id0 l).1.length + 1 = l.length := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeWork_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem removeWork_xu (id0 : Nat) (l : List WorkItem) (h : (removeWork id0 l).2 = true) (y : WorkItem) (hy : y ∈ (removeWork id0 l).1) : y ∈ l := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeWork_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem removeWork_id_xn_hh (id0 : Nat) (l : List WorkItem) (h : (removeWork id0 l).2 = true) (hn : (l.map (·.id)).Nodup) : ((removeWork id0 l).1.map (·.id)).Nodup := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeWork_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem NoDupNat_removeWork_id_xp (id0 : Nat) (l : List WorkItem) (h : (removeWork id0 l).2 = true) (hn : NoDupNat (l.map (·.id))) : NoDupNat ((removeWork id0 l).1.map (·.id)) := by
  rw [NoDupNat_n_hh] at hn ⊢; exact removeWork_id_xn_hh (h := h) (hn := hn)
theorem removeWork_xz (id0 : Nat) (l : List WorkItem) (h : (removeWork id0 l).2 = false) : (removeWork id0 l).1 = l := by
  induction l with
  | nil => simp [removeWork]
  | cons a0 t ih => simp only [removeWork] at h ⊢; split <;> simp_all
--auto
theorem rt (id : Nat) (l : List WorkItem) (h : (l.map (fun w => w.id)).contains id = true) : (removeWork id l).2 = true := by
  induction l with
  | nil => simp at h
  | cons a t ih => simp only [removeWork]; split <;> simp_all <;> grind
--nohint rt


set_option maxHeartbeats 0 in
theorem step_ok (s : WqState) (op : WqOp) (h : ValidWq s) : ValidWq (stepWq s op) := by
  simp only [ValidWq] at h
  cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidWq]); (repeat' apply And.intro)))
  · omega
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind []
  · grind []
  · omega
  · grind []
  · grind []
  · omega
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · omega
  · grind []
  · omega
  · grind []
  · grind []
  · omega
  · grind [NoDupNat, removeWork, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeWork_pm, removeWork_pl, removeWork_pf, removeWork_xl, removeWork_xu, NoDupNat_removeWork_id_xp, removeWork_xz]
  · grind [removeWork, removeWork_pm, removeWork_pl, removeWork_pf, removeWork_xl, removeWork_xu, removeWork_xz]
  · grind [removeWork, removeWork_pm, removeWork_pl, removeWork_pf, removeWork_xl, removeWork_xu, removeWork_xz]
  · omega
  · grind [removeWork, removeWork_pm, removeWork_pl, removeWork_pf, removeWork_xl, removeWork_xu, removeWork_xz]
  · grind [removeWork, removeWork_pm, removeWork_pl, removeWork_pf, removeWork_xl, removeWork_xu, removeWork_xz]
  · omega
  · (simp_all [Option.isSome] <;> grind [NoDupNat, removeWork, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeWork_pm, removeWork_pl, removeWork_pf, removeWork_xl, removeWork_xu, NoDupNat_removeWork_id_xp, removeWork_xz])
  · grind [removeWork, removeWork_pm, removeWork_pl, removeWork_pf, removeWork_xl, removeWork_xu, removeWork_xz]
  · grind [removeWork, removeWork_pm, removeWork_pl, removeWork_pf, removeWork_xl, removeWork_xu, removeWork_xz]
  · omega
  · grind [removeWork, removeWork_pm, removeWork_pl, removeWork_pf, removeWork_xl, removeWork_xu, removeWork_xz]
  · grind [removeWork, removeWork_pm, removeWork_pl, removeWork_pf, removeWork_xl, removeWork_xu, removeWork_xz]
  · omega
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · omega
  · grind []
  · omega
  · grind []
  · omega
  · omega
  · grind [NoDupNat, hasColor, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColor_ex_color, hasColor_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasColor_app_or]
  · omega
  · grind [hasColor, hasColor_ex_color, hasColor_gx, hasColor_app_or]
  · grind [hasColor, hasColor_ex_color, hasColor_gx, hasColor_app_or]
  · grind [hasColor, hasColor_ex_color, hasColor_gx, hasColor_app_or]
  · omega
theorem run_ok (ops : List WqOp) : ∀ s, ValidWq s → ValidWq (runWq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidWq, initWq, NoDupNat, removeWork, hasColor, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColor_ex_color, hasColor_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, removeWork_xl, removeWork_xu, NoDupNat_removeWork_id_xp, removeWork_xz]; done) | grind [ValidWq, initWq, NoDupNat, removeWork, hasColor, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColor_ex_color, hasColor_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, removeWork_xl, removeWork_xu, NoDupNat_removeWork_id_xp, removeWork_xz] | (simp [ValidWq, initWq, NoDupNat, removeWork, hasColor, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColor_ex_color, hasColor_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, removeWork_xl, removeWork_xu, NoDupNat_removeWork_id_xp, removeWork_xz]; omega))
  · grind [ValidWq, stepWq, NoDupNat, removeWork, hasColor, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColor_ex_color, hasColor_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, removeWork_xl, removeWork_xu, NoDupNat_removeWork_id_xp, removeWork_xz]
  · (simp_all [NoDupNat, removeWork, hasColor, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColor_ex_color, hasColor_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, removeWork_xl, removeWork_xu, NoDupNat_removeWork_id_xp, removeWork_xz]; done)
  · (simp_all [NoDupNat, removeWork, hasColor, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColor_ex_color, hasColor_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, removeWork_xl, removeWork_xu, NoDupNat_removeWork_id_xp, removeWork_xz]; done)
  · (simp_all [NoDupNat, removeWork, hasColor, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColor_ex_color, hasColor_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, removeWork_xl, removeWork_xu, NoDupNat_removeWork_id_xp, removeWork_xz]; done)
  · grind [ValidWq, stepWq, NoDupNat, removeWork, hasColor, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColor_ex_color, hasColor_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, removeWork_xl, removeWork_xu, NoDupNat_removeWork_id_xp, removeWork_xz]
  · have r := rt _ _ (by assumption); simp [stepWq, r, *]
  · have r := rt _ _ (by assumption); simp [stepWq, r, *]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeWork, hasColor, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColor_ex_color, hasColor_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, removeWork_xl, removeWork_xu, NoDupNat_removeWork_id_xp, removeWork_xz])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeWork, hasColor, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColor_ex_color, hasColor_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, removeWork_xl, removeWork_xu, NoDupNat_removeWork_id_xp, removeWork_xz]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeWork, hasColor, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColor_ex_color, hasColor_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, removeWork_xl, removeWork_xu, NoDupNat_removeWork_id_xp, removeWork_xz])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeWork, hasColor, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColor_ex_color, hasColor_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, removeWork_xl, removeWork_xu, NoDupNat_removeWork_id_xp, removeWork_xz]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeWork, hasColor, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColor_ex_color, hasColor_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, removeWork_xl, removeWork_xu, NoDupNat_removeWork_id_xp, removeWork_xz])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeWork, hasColor, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColor_ex_color, hasColor_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, removeWork_xl, removeWork_xu, NoDupNat_removeWork_id_xp, removeWork_xz]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeWork, hasColor, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColor_ex_color, hasColor_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, removeWork_xl, removeWork_xu, NoDupNat_removeWork_id_xp, removeWork_xz])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeWork, hasColor, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColor_ex_color, hasColor_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, removeWork_xl, removeWork_xu, NoDupNat_removeWork_id_xp, removeWork_xz]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeWork, hasColor, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColor_ex_color, hasColor_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, removeWork_xl, removeWork_xu, NoDupNat_removeWork_id_xp, removeWork_xz])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeWork, hasColor, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColor_ex_color, hasColor_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, removeWork_xl, removeWork_xu, NoDupNat_removeWork_id_xp, removeWork_xz]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeWork, hasColor, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColor_ex_color, hasColor_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, removeWork_xl, removeWork_xu, NoDupNat_removeWork_id_xp, removeWork_xz])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeWork, hasColor, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColor_ex_color, hasColor_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, removeWork_xl, removeWork_xu, NoDupNat_removeWork_id_xp, removeWork_xz]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
