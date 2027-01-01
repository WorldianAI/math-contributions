/-
  AutoPrize (autoprize.org), problem linux-workqueue-cmwq-pending-max-active-flush
  Accepted 2026-12-31, proof id 60042, first solver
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
theorem hasWid_ex_wid (k : Nat) (l : List WorkItem) : hasWid k l = true ↔ ∃ e ∈ l, e.wid = k := by
  induction l <;> first | grind [hasWid] | grind (splits := 20) [hasWid, Option.isSome]
theorem hasWid_gx (wid : Nat) (l : List WorkItem) : hasWid wid l = true ↔ ∃ x ∈ l, (x.wid == wid) := by
  induction l <;> first | grind [hasWid] | grind (splits := 20) [hasWid, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem hasWid_app_or (wid : Nat) (l m : List WorkItem) : hasWid wid (l ++ m) = (hasWid wid l || hasWid wid m) := by
  induction l <;> first | grind [hasWid] | grind (splits := 20) [hasWid, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_wid_ap_id (a : WorkItem) (l : List WorkItem) (h : NoDupNat (l.map (·.wid))) (h2 : ∀ x ∈ l, x.wid ≠ a.wid) : NoDupNat ((l ++ [a]).map (·.wid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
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
theorem NoDupNat_WorkItem_wid_uq_hh (l : List WorkItem) (hn : NoDupNat (l.map (·.wid))) (x y : WorkItem) (hx : x ∈ l) (hy : y ∈ l) (e : x.wid = y.wid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_WorkItem_wid_ax_hh (l : List WorkItem) (a : WorkItem) (hn : NoDupNat (l.map (·.wid))) (h : ∀ y ∈ l, y.wid ≠ a.wid) : NoDupNat ((l ++ [a]).map (·.wid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem removeWid_xs_hh (wid0 : Nat) (l : List WorkItem) (x : WorkItem) (r : List WorkItem) (h : (removeWid wid0 l) = some (x, r)) : ∃ a b, l = a ++ x :: b ∧ r = a ++ b ∧ (x.wid == wid0) := by
  induction l generalizing r with
  | nil => simp [removeWid] at h
  | cons a0 t ih =>
    simp only [removeWid] at h ⊢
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
theorem removeWid_xl (wid0 : Nat) (l : List WorkItem) (x : WorkItem) (r : List WorkItem) (h : (removeWid wid0 l) = some (x, r)) : r.length + 1 = l.length := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeWid_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem removeWid_xm (wid0 : Nat) (l : List WorkItem) (x : WorkItem) (r : List WorkItem) (h : (removeWid wid0 l) = some (x, r)) : x ∈ l ∧ (x.wid == wid0) := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeWid_xs_hh (h := h)
  exact ⟨by rw [h1]; simp, h3⟩
theorem removeWid_xu (wid0 : Nat) (l : List WorkItem) (x : WorkItem) (r : List WorkItem) (h : (removeWid wid0 l) = some (x, r)) (y : WorkItem) (hy : y ∈ r) : y ∈ l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeWid_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem removeWid_wid_xn_hh (wid0 : Nat) (l : List WorkItem) (x : WorkItem) (r : List WorkItem) (h : (removeWid wid0 l) = some (x, r)) (hn : (l.map (·.wid)).Nodup) : (r.map (·.wid)).Nodup := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeWid_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem NoDupNat_removeWid_wid_xp (wid0 : Nat) (l : List WorkItem) (x : WorkItem) (r : List WorkItem) (h : (removeWid wid0 l) = some (x, r)) (hn : NoDupNat (l.map (·.wid))) : NoDupNat (r.map (·.wid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; exact removeWid_wid_xn_hh (h := h) (hn := hn)
theorem pickNonReentrant_xs_hh (active0 : List WorkItem) (l : List WorkItem) (x : WorkItem) (r : List WorkItem) (h : (pickNonReentrant active0 l) = some (x, r)) : ∃ a b, l = a ++ x :: b ∧ r = a ++ b ∧ (!hasWid x.wid active0) := by
  induction l generalizing r with
  | nil => simp [pickNonReentrant] at h
  | cons a0 t ih =>
    simp only [pickNonReentrant] at h ⊢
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
theorem pickNonReentrant_xl (active0 : List WorkItem) (l : List WorkItem) (x : WorkItem) (r : List WorkItem) (h : (pickNonReentrant active0 l) = some (x, r)) : r.length + 1 = l.length := by
  obtain ⟨a, b, h1, h2, h3⟩ := pickNonReentrant_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem pickNonReentrant_xm (active0 : List WorkItem) (l : List WorkItem) (x : WorkItem) (r : List WorkItem) (h : (pickNonReentrant active0 l) = some (x, r)) : x ∈ l ∧ (!hasWid x.wid active0) := by
  obtain ⟨a, b, h1, h2, h3⟩ := pickNonReentrant_xs_hh (h := h)
  exact ⟨by rw [h1]; simp, h3⟩
theorem pickNonReentrant_xu (active0 : List WorkItem) (l : List WorkItem) (x : WorkItem) (r : List WorkItem) (h : (pickNonReentrant active0 l) = some (x, r)) (y : WorkItem) (hy : y ∈ r) : y ∈ l := by
  obtain ⟨a, b, h1, h2, h3⟩ := pickNonReentrant_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem pickNonReentrant_wid_xn_hh (active0 : List WorkItem) (l : List WorkItem) (x : WorkItem) (r : List WorkItem) (h : (pickNonReentrant active0 l) = some (x, r)) (hn : (l.map (·.wid)).Nodup) : (r.map (·.wid)).Nodup := by
  obtain ⟨a, b, h1, h2, h3⟩ := pickNonReentrant_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem NoDupNat_pickNonReentrant_wid_xp (active0 : List WorkItem) (l : List WorkItem) (x : WorkItem) (r : List WorkItem) (h : (pickNonReentrant active0 l) = some (x, r)) (hn : NoDupNat (l.map (·.wid))) : NoDupNat (r.map (·.wid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; exact pickNonReentrant_wid_xn_hh (h := h) (hn := hn)
--auto
theorem nn (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp only [NoDupNat, List.nodup_cons, ih]; try simp
theorem px (ac l : List WorkItem) : ∀ x r, pickNonReentrant ac l = some (x, r) → x ∈ l ∧ hasWid x.wid ac = false ∧ ∀ y ∈ r, y ∈ l := by
  induction l with
  | nil => intro x r h; simp [pickNonReentrant] at h
  | cons a t ih => intro x r h; simp only [pickNonReentrant] at h; split at h
                   · rename_i c; cases h; exact ⟨by simp, by simpa using c, fun y hy => by simp [hy]⟩
                   · split at h
                     · cases h
                     · rename_i f q e; cases h; have w := ih _ _ e; refine ⟨by simp [w.1], w.2.1, fun y hy => ?_⟩
                       rcases List.mem_cons.1 hy with g | g
                       · simp [g]
                       · simp [w.2.2 y g]
theorem hw (k : Nat) (l : List WorkItem) (h : hasWid k l = false) : k ∉ l.map (fun w => w.wid) := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [hasWid] at h; simp only [List.map_cons, List.mem_cons]; grind
--nohint nn
--nohint px
--nohint hw

set_option maxHeartbeats 0 in
theorem step_ok (s : WqState) (op : WqOp) (h : ValidWq s) : ValidWq (stepWq s op) := by
  simp only [ValidWq] at h
  cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidWq]); (repeat' apply And.intro)))
  · omega
  · omega
  · grind [NoDupNat, hasWid, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasWid_ex_wid, hasWid_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasWid_app_or, NoDupNat_wid_ap_id]
  · grind [NoDupNat, hasWid, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasWid_ex_wid, hasWid_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasWid_app_or, NoDupNat_wid_ap_id]
  · omega
  · grind [hasWid, hasWid_ex_wid, hasWid_gx, hasWid_app_or]
  · grind [hasWid, hasWid_ex_wid, hasWid_gx, hasWid_app_or]
  · omega
  · omega
  · grind [pickNonReentrant, pickNonReentrant_xl, pickNonReentrant_xu]
  · grind [NoDupNat, pickNonReentrant, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_wid_ap_id, pickNonReentrant_xl, pickNonReentrant_xu, NoDupNat_pickNonReentrant_wid_xp]
  · have w := px _ _ _ _ (by assumption); have k := hw _ _ w.2.1; rw [nn, List.map_append, List.nodup_append]; refine ⟨(nn _).1 h.2.2.2.1, by simp, ?_⟩; intro a ha b hb e; simp at hb; subst hb; subst e; exact k ha
  · omega
  · have w := px _ _ _ _ (by assumption); intro x hx; have v := h.2.2.2.2.2.1 x; rcases List.mem_append.1 hx with g | g
    · exact v (by simp [w.2.2 x g])
    · rcases List.mem_append.1 g with g | g
      · exact v (by simp [g])
      · simp at g; subst g; exact h.2.2.2.2.2.1 _ (by simp [w.1])
  · grind [pickNonReentrant, pickNonReentrant_xl, pickNonReentrant_xu]
  · grind [pickNonReentrant, pickNonReentrant_xl, pickNonReentrant_xu]
  · omega
  · grind [removeWid, removeWid_xl, removeWid_xm, removeWid_xu]
  · grind [NoDupNat, removeWid, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_wid_ap_id, removeWid_xl, removeWid_xm, removeWid_xu, NoDupNat_removeWid_wid_xp]
  · grind [NoDupNat, removeWid, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_wid_ap_id, removeWid_xl, removeWid_xm, removeWid_xu, NoDupNat_removeWid_wid_xp]
  · omega
  · grind [removeWid, removeWid_xl, removeWid_xm, removeWid_xu]
  · grind [removeWid, removeWid_xl, removeWid_xm, removeWid_xu]
  · grind [removeWid, removeWid_xl, removeWid_xm, removeWid_xu]
  · omega
  · omega
  · grind [NoDupNat, removeWid, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_wid_ap_id, removeWid_xl, removeWid_xm, removeWid_xu, NoDupNat_removeWid_wid_xp]
  · grind [NoDupNat, removeWid, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_wid_ap_id, removeWid_xl, removeWid_xm, removeWid_xu, NoDupNat_removeWid_wid_xp]
  · omega
  · grind [removeWid, removeWid_xl, removeWid_xm, removeWid_xu]
  · grind [removeWid, removeWid_xl, removeWid_xm, removeWid_xu]
  · omega
  · omega
  · omega
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_wid_ap_id]
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_wid_ap_id]
  · omega
  · grind []
  · omega
  · omega
  · omega
  · omega
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_wid_ap_id]
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_wid_ap_id]
  · grind []
  · grind []
  · omega
  · omega
  · grind []
  · grind []
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_wid_ap_id]
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_wid_ap_id]
  · omega
  · grind []
  · omega
  · omega
theorem run_ok (ops : List WqOp) : ∀ s, ValidWq s → ValidWq (runWq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidWq (initWq ) := by
  first | (simp [ValidWq, initWq, NoDupNat, hasWid, removeWid, pickNonReentrant, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasWid_ex_wid, hasWid_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasWid_app_or, NoDupNat_wid_ap_id, removeWid_xl, removeWid_xm, removeWid_xu, NoDupNat_removeWid_wid_xp, pickNonReentrant_xl, pickNonReentrant_xm, pickNonReentrant_xu, NoDupNat_pickNonReentrant_wid_xp]; done) | grind [ValidWq, initWq, NoDupNat, hasWid, removeWid, pickNonReentrant, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasWid_ex_wid, hasWid_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasWid_app_or, NoDupNat_wid_ap_id, removeWid_xl, removeWid_xm, removeWid_xu, NoDupNat_removeWid_wid_xp, pickNonReentrant_xl, pickNonReentrant_xm, pickNonReentrant_xu, NoDupNat_pickNonReentrant_wid_xp] | (simp [ValidWq, initWq, NoDupNat, hasWid, removeWid, pickNonReentrant, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasWid_ex_wid, hasWid_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasWid_app_or, NoDupNat_wid_ap_id, removeWid_xl, removeWid_xm, removeWid_xu, NoDupNat_removeWid_wid_xp, pickNonReentrant_xl, pickNonReentrant_xm, pickNonReentrant_xu, NoDupNat_pickNonReentrant_wid_xp]; omega)
theorem reach_ok  (ops : List WqOp) : ValidWq (runWq (initWq ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runWq (initWq ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidWq, initWq, NoDupNat, hasWid, removeWid, pickNonReentrant, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasWid_ex_wid, hasWid_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasWid_app_or, NoDupNat_wid_ap_id, removeWid_xl, removeWid_xm, removeWid_xu, NoDupNat_removeWid_wid_xp, pickNonReentrant_xl, pickNonReentrant_xm, pickNonReentrant_xu, NoDupNat_pickNonReentrant_wid_xp]; done) | grind [ValidWq, initWq, NoDupNat, hasWid, removeWid, pickNonReentrant, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasWid_ex_wid, hasWid_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasWid_app_or, NoDupNat_wid_ap_id, removeWid_xl, removeWid_xm, removeWid_xu, NoDupNat_removeWid_wid_xp, pickNonReentrant_xl, pickNonReentrant_xm, pickNonReentrant_xu, NoDupNat_pickNonReentrant_wid_xp] | (simp [ValidWq, initWq, NoDupNat, hasWid, removeWid, pickNonReentrant, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasWid_ex_wid, hasWid_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasWid_app_or, NoDupNat_wid_ap_id, removeWid_xl, removeWid_xm, removeWid_xu, NoDupNat_removeWid_wid_xp, pickNonReentrant_xl, pickNonReentrant_xm, pickNonReentrant_xu, NoDupNat_pickNonReentrant_wid_xp]; omega))
  · (simp_all [NoDupNat, hasWid, removeWid, pickNonReentrant, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasWid_ex_wid, hasWid_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasWid_app_or, NoDupNat_wid_ap_id, removeWid_xl, removeWid_xm, removeWid_xu, NoDupNat_removeWid_wid_xp, pickNonReentrant_xl, pickNonReentrant_xm, pickNonReentrant_xu, NoDupNat_pickNonReentrant_wid_xp]; done)
  · (simp_all [NoDupNat, hasWid, removeWid, pickNonReentrant, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasWid_ex_wid, hasWid_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasWid_app_or, NoDupNat_wid_ap_id, removeWid_xl, removeWid_xm, removeWid_xu, NoDupNat_removeWid_wid_xp, pickNonReentrant_xl, pickNonReentrant_xm, pickNonReentrant_xu, NoDupNat_pickNonReentrant_wid_xp]; done)
  · (simp_all [NoDupNat, hasWid, removeWid, pickNonReentrant, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasWid_ex_wid, hasWid_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasWid_app_or, NoDupNat_wid_ap_id, removeWid_xl, removeWid_xm, removeWid_xu, NoDupNat_removeWid_wid_xp, pickNonReentrant_xl, pickNonReentrant_xm, pickNonReentrant_xu, NoDupNat_pickNonReentrant_wid_xp]; done)
  · exact (px _ _ _ _ (by assumption)).1
  · exact (px _ _ _ _ (by assumption)).2.1
  · (simp_all [NoDupNat, hasWid, removeWid, pickNonReentrant, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasWid_ex_wid, hasWid_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasWid_app_or, NoDupNat_wid_ap_id, removeWid_xl, removeWid_xm, removeWid_xu, NoDupNat_removeWid_wid_xp, pickNonReentrant_xl, pickNonReentrant_xm, pickNonReentrant_xu, NoDupNat_pickNonReentrant_wid_xp]; done)
  · (simp_all [NoDupNat, hasWid, removeWid, pickNonReentrant, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasWid_ex_wid, hasWid_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasWid_app_or, NoDupNat_wid_ap_id, removeWid_xl, removeWid_xm, removeWid_xu, NoDupNat_removeWid_wid_xp, pickNonReentrant_xl, pickNonReentrant_xm, pickNonReentrant_xu, NoDupNat_pickNonReentrant_wid_xp]; done)
  · grind [ValidWq, stepWq, NoDupNat, hasWid, removeWid, pickNonReentrant, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasWid_ex_wid, hasWid_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasWid_app_or, NoDupNat_wid_ap_id, removeWid_xl, removeWid_xm, removeWid_xu, NoDupNat_removeWid_wid_xp, pickNonReentrant_xl, pickNonReentrant_xm, pickNonReentrant_xu, NoDupNat_pickNonReentrant_wid_xp]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, hasWid, removeWid, pickNonReentrant, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasWid_ex_wid, hasWid_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasWid_app_or, NoDupNat_wid_ap_id, removeWid_xl, removeWid_xm, removeWid_xu, NoDupNat_removeWid_wid_xp, pickNonReentrant_xl, pickNonReentrant_xm, pickNonReentrant_xu, NoDupNat_pickNonReentrant_wid_xp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, hasWid, removeWid, pickNonReentrant, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasWid_ex_wid, hasWid_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasWid_app_or, NoDupNat_wid_ap_id, removeWid_xl, removeWid_xm, removeWid_xu, NoDupNat_removeWid_wid_xp, pickNonReentrant_xl, pickNonReentrant_xm, pickNonReentrant_xu, NoDupNat_pickNonReentrant_wid_xp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, hasWid, removeWid, pickNonReentrant, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasWid_ex_wid, hasWid_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasWid_app_or, NoDupNat_wid_ap_id, removeWid_xl, removeWid_xm, removeWid_xu, NoDupNat_removeWid_wid_xp, pickNonReentrant_xl, pickNonReentrant_xm, pickNonReentrant_xu, NoDupNat_pickNonReentrant_wid_xp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, hasWid, removeWid, pickNonReentrant, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasWid_ex_wid, hasWid_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasWid_app_or, NoDupNat_wid_ap_id, removeWid_xl, removeWid_xm, removeWid_xu, NoDupNat_removeWid_wid_xp, pickNonReentrant_xl, pickNonReentrant_xm, pickNonReentrant_xu, NoDupNat_pickNonReentrant_wid_xp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, hasWid, removeWid, pickNonReentrant, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasWid_ex_wid, hasWid_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasWid_app_or, NoDupNat_wid_ap_id, removeWid_xl, removeWid_xm, removeWid_xu, NoDupNat_removeWid_wid_xp, pickNonReentrant_xl, pickNonReentrant_xm, pickNonReentrant_xu, NoDupNat_pickNonReentrant_wid_xp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, hasWid, removeWid, pickNonReentrant, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasWid_ex_wid, hasWid_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasWid_app_or, NoDupNat_wid_ap_id, removeWid_xl, removeWid_xm, removeWid_xu, NoDupNat_removeWid_wid_xp, pickNonReentrant_xl, pickNonReentrant_xm, pickNonReentrant_xu, NoDupNat_pickNonReentrant_wid_xp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, hasWid, removeWid, pickNonReentrant, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasWid_ex_wid, hasWid_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasWid_app_or, NoDupNat_wid_ap_id, removeWid_xl, removeWid_xm, removeWid_xu, NoDupNat_removeWid_wid_xp, pickNonReentrant_xl, pickNonReentrant_xm, pickNonReentrant_xu, NoDupNat_pickNonReentrant_wid_xp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, hasWid, removeWid, pickNonReentrant, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasWid_ex_wid, hasWid_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasWid_app_or, NoDupNat_wid_ap_id, removeWid_xl, removeWid_xm, removeWid_xu, NoDupNat_removeWid_wid_xp, pickNonReentrant_xl, pickNonReentrant_xm, pickNonReentrant_xu, NoDupNat_pickNonReentrant_wid_xp]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
