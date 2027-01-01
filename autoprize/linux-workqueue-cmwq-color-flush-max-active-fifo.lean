/-
  AutoPrize (autoprize.org), problem linux-workqueue-cmwq-color-flush-max-active-fifo
  Accepted 2026-12-31, proof id 60264, first solver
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
theorem activateFirstInactive_len_le  (l : List WorkItem) : (activateFirstInactive  l).length ≤ l.length := by
  induction l <;> first | grind [activateFirstInactive] | grind (splits := 20) [activateFirstInactive, Option.isSome]
theorem activateFirstInactive_len_eq  (l : List WorkItem) : (activateFirstInactive  l).length = l.length := by
  induction l <;> first | grind [activateFirstInactive] | grind (splits := 20) [activateFirstInactive, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem removeActiveWork_pm (k : Nat) (l : List WorkItem) (x : WorkItem) (h : x ∈ (removeActiveWork k l).1) : x ∈ l := by
  induction l <;> first | grind [removeActiveWork] | grind (splits := 20) [removeActiveWork, Option.isSome]
theorem removeActiveWork_pl (k : Nat) (l : List WorkItem) (h : (removeActiveWork k l).2 = true) : (removeActiveWork k l).1.length + 1 = l.length := by
  induction l <;> first | grind [removeActiveWork] | grind (splits := 20) [removeActiveWork, Option.isSome]
theorem removeActiveWork_pf (k : Nat) (l : List WorkItem) (h : (removeActiveWork k l).2 = false) : (removeActiveWork k l).1 = l := by
  induction l <;> first | grind [removeActiveWork] | grind (splits := 20) [removeActiveWork, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_wid_ap_id (a : WorkItem) (l : List WorkItem) (h : NoDupNat (l.map (·.wid))) (h2 : ∀ x ∈ l, x.wid ≠ a.wid) : NoDupNat ((l ++ [a]).map (·.wid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem activateFirstInactive_wid_s_hh  (l : List WorkItem) : ((activateFirstInactive l).map (·.wid)).Sublist (l.map (·.wid)) := by
  induction l with
  | nil => simp [activateFirstInactive]
  | cons a0 t ih =>
    simp only [activateFirstInactive, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_wid_activateFirstInactive_id  (l : List WorkItem) (h : NoDupNat (l.map (·.wid))) : NoDupNat ((activateFirstInactive l).map (·.wid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (activateFirstInactive_wid_s_hh  l)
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
theorem removeActiveWork_xz (wid0 : Nat) (l : List WorkItem) (h : (removeActiveWork wid0 l).2 = false) : (removeActiveWork wid0 l).1 = l := by
  induction l with
  | nil => simp [removeActiveWork]
  | cons a0 t ih => simp only [removeActiveWork] at h ⊢; split <;> simp_all
--auto
theorem nn (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp only [NoDupNat, List.nodup_cons, ih]
theorem ac (w : WorkItem) (l : List WorkItem) : activeCount (w :: l) = activeCount l + (if w.active then 1 else 0) := by
  unfold activeCount; rw [List.filter_cons]; split <;> simp
theorem ic (w : WorkItem) (l : List WorkItem) : inactiveCount (w :: l) = inactiveCount l + (if w.active then 0 else 1) := by
  unfold inactiveCount; rw [List.filter_cons]; cases w.active <;> simp
theorem ra (k : Nat) (l : List WorkItem) : (removeActiveWork k l).1.Sublist l ∧ ((removeActiveWork k l).2 = true → activeCount l = activeCount (removeActiveWork k l).1 + 1 ∧ inactiveCount l = inactiveCount (removeActiveWork k l).1) := by
  induction l with
  | nil => exact ⟨List.Sublist.refl _, fun h => (by cases h)⟩
  | cons a t ih =>
    simp only [removeActiveWork]; split
    · rename_i c; simp only [Bool.and_eq_true] at c; refine ⟨List.sublist_cons_self _ _, fun _ => ?_⟩; rw [ac, ic, c.2]; exact ⟨rfl, rfl⟩
    · refine ⟨ih.1.cons_cons _, fun h => ?_⟩; have q := ih.2 h; rw [ac, ic, ac, ic]; omega
theorem af (l : List WorkItem) : (activateFirstInactive l).map (fun w => w.wid) = l.map (fun w => w.wid) ∧ (∀ x ∈ activateFirstInactive l, ∃ y ∈ l, x.color = y.color) ∧ (0 < inactiveCount l → activeCount (activateFirstInactive l) = activeCount l + 1) ∧ (inactiveCount l = 0 → activeCount (activateFirstInactive l) = activeCount l ∧ inactiveCount (activateFirstInactive l) = 0) := by
  induction l with
  | nil => exact ⟨rfl, fun x h => (by cases h), fun h => absurd h (by decide), fun _ => ⟨rfl, rfl⟩⟩
  | cons a t ih =>
    simp only [activateFirstInactive]; cases c : a.active
    · rw [if_pos (show (!false) = true from rfl)]; refine ⟨rfl, fun x h => ?_, fun _ => ?_, fun h => ?_⟩
      · rcases List.mem_cons.1 h with g | g
        · exact ⟨a, by simp, by rw [g]⟩
        · exact ⟨x, List.mem_cons_of_mem _ g, rfl⟩
      · rw [ac, ac, c]; simp
      · rw [ic, c] at h; simp at h
    · rw [if_neg (by simp)]; refine ⟨by rw [List.map_cons, ih.1, List.map_cons], fun x h => ?_, fun h => ?_, fun h => ?_⟩
      · rcases List.mem_cons.1 h with g | g
        · exact ⟨a, by simp, by rw [g]⟩
        · obtain ⟨y, y1, y2⟩ := ih.2.1 x g; exact ⟨y, List.mem_cons_of_mem _ y1, y2⟩
      · rw [ic, c] at h; rw [ac, ac, ih.2.2.1 (by simpa using h)]; omega
      · rw [ic, c] at h; have q := ih.2.2.2 (by simpa using h); rw [ac, ac, ic, q.1, q.2, c]; exact ⟨rfl, rfl⟩
theorem rk (s : WqState) (h : ValidWq s) (k : Nat) (c : (removeActiveWork k s.inFlight).2 = true) : activeCount (removeActiveWork k s.inFlight).1 < s.maxActive := by
  have a := ((ra k s.inFlight).2 c).1; have b := h.2.1; omega
theorem at' (s : WqState) (h : ValidWq s) (k : Nat) (c : (removeActiveWork k s.inFlight).2 = true) : activeCount (activateFirstInactive (removeActiveWork k s.inFlight).1) ≤ s.maxActive ∧ (0 < inactiveCount s.inFlight → activeCount (activateFirstInactive (removeActiveWork k s.inFlight).1) = s.maxActive) ∧ (inactiveCount s.inFlight = 0 → inactiveCount (activateFirstInactive (removeActiveWork k s.inFlight).1) = 0) := by
  have a := (ra k s.inFlight).2 c; have b := h.2.1; have d := h.2.2.1; have e := (af (removeActiveWork k s.inFlight).1).2.2; rw [← a.2] at e
  by_cases z : 0 < inactiveCount s.inFlight
  · have q := e.1 z; have r := d z; exact ⟨by omega, fun _ => by omega, fun y => by omega⟩
  · have q := e.2 (by omega); exact ⟨by omega, fun y => absurd y z, fun _ => q.2⟩
theorem sn (s : WqState) (h : ValidWq s) (k : Nat) : ((removeActiveWork k s.inFlight).1.map (fun w => w.wid)).Nodup := ((nn _).1 h.1).sublist ((ra k _).1.map _)
--nohint nn
--nohint ac
--nohint ic
--nohint ra
--nohint af
--nohint rk
--nohint at
--nohint sn

set_option maxHeartbeats 0 in
theorem step_ok (s : WqState) (op : WqOp) (h : ValidWq s) : ValidWq (stepWq s op) := by
  have hv0 := h
  simp only [ValidWq] at h
  cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidWq]); (repeat' apply And.intro)))
  · grind [NoDupNat, activeCount, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_wid_ap_id]
  · grind [activeCount]
  · grind [activeCount, inactiveCount]
  · grind [activeCount]
  · grind [activeCount]
  · rw [nn, (af _).1]; exact sn s h _
  · rename_i c _; exact (at' s h _ (by simpa using c)).1
  · rename_i c _; have q := at' s h _ (by simpa using c); intro z; by_cases y : 0 < inactiveCount s.inFlight
    · exact q.2.1 y
    · have := q.2.2 (by omega); omega
  · intro z; have q := h.2.2.2.1 z; refine ⟨q.1, q.2.1, fun w hw => ?_⟩; obtain ⟨y, y1, y2⟩ := (af _).2.1 w hw; rw [y2]; exact q.2.2 y ((ra _ _).1.subset y1)
  · grind [activeCount, removeActiveWork, activateFirstInactive, activateFirstInactive_len_le, activateFirstInactive_len_eq, removeActiveWork_pm, removeActiveWork_pl, removeActiveWork_pf, removeActiveWork_xz]
  · rename_i c d; exact absurd (by simpa using rk s h _ (by simpa using c)) d
  · rename_i c d; exact absurd (by simpa using rk s h _ (by simpa using c)) d
  · rename_i c d; exact absurd (by simpa using rk s h _ (by simpa using c)) d
  · grind [activeCount, removeActiveWork, removeActiveWork_pm, removeActiveWork_pl, removeActiveWork_pf, removeActiveWork_xz]
  · grind [activeCount, removeActiveWork, removeActiveWork_pm, removeActiveWork_pl, removeActiveWork_pf, removeActiveWork_xz]
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_wid_ap_id]
  · omega
  · omega
  · intro z; have q := h.2.2.2.1 z; exact ⟨Nat.mod_lt _ z, q.2⟩
  · omega
  · grind [NoDupNat, colorCount, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_wid_ap_id]
  · omega
  · omega
  · intro z; have q := h.2.2.2.1 z; exact ⟨q.1, Nat.mod_lt _ z, q.2.2⟩
  · omega
theorem run_ok (ops : List WqOp) : ∀ s, ValidWq s → ValidWq (runWq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (maxAct numCol : Nat) : ValidWq (initWq maxAct numCol) := by
  first | (simp [ValidWq, initWq, NoDupNat, activeCount, inactiveCount, colorCount, removeActiveWork, activateFirstInactive, NoDupNat_append, activateFirstInactive_len_le, activateFirstInactive_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeActiveWork_pm, removeActiveWork_pl, removeActiveWork_pf, NoDupNat_wid_ap_id, NoDupNat_wid_activateFirstInactive_id, removeActiveWork_xz]; done) | grind [ValidWq, initWq, NoDupNat, activeCount, inactiveCount, colorCount, removeActiveWork, activateFirstInactive, NoDupNat_append, activateFirstInactive_len_le, activateFirstInactive_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeActiveWork_pm, removeActiveWork_pl, removeActiveWork_pf, NoDupNat_wid_ap_id, NoDupNat_wid_activateFirstInactive_id, removeActiveWork_xz] | (simp [ValidWq, initWq, NoDupNat, activeCount, inactiveCount, colorCount, removeActiveWork, activateFirstInactive, NoDupNat_append, activateFirstInactive_len_le, activateFirstInactive_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeActiveWork_pm, removeActiveWork_pl, removeActiveWork_pf, NoDupNat_wid_ap_id, NoDupNat_wid_activateFirstInactive_id, removeActiveWork_xz]; omega)
theorem reach_ok (maxAct numCol : Nat) (ops : List WqOp) : ValidWq (runWq (initWq maxAct numCol) ops) := run_ok ops _ (init_ok maxAct numCol)
grind_pattern reach_ok => runWq (initWq maxAct numCol) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidWq, initWq, NoDupNat, activeCount, inactiveCount, colorCount, removeActiveWork, activateFirstInactive, NoDupNat_append, activateFirstInactive_len_le, activateFirstInactive_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeActiveWork_pm, removeActiveWork_pl, removeActiveWork_pf, NoDupNat_wid_ap_id, NoDupNat_wid_activateFirstInactive_id, removeActiveWork_xz]; done) | grind [ValidWq, initWq, NoDupNat, activeCount, inactiveCount, colorCount, removeActiveWork, activateFirstInactive, NoDupNat_append, activateFirstInactive_len_le, activateFirstInactive_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeActiveWork_pm, removeActiveWork_pl, removeActiveWork_pf, NoDupNat_wid_ap_id, NoDupNat_wid_activateFirstInactive_id, removeActiveWork_xz] | (simp [ValidWq, initWq, NoDupNat, activeCount, inactiveCount, colorCount, removeActiveWork, activateFirstInactive, NoDupNat_append, activateFirstInactive_len_le, activateFirstInactive_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeActiveWork_pm, removeActiveWork_pl, removeActiveWork_pf, NoDupNat_wid_ap_id, NoDupNat_wid_activateFirstInactive_id, removeActiveWork_xz]; omega))
  · (simp_all [NoDupNat, activeCount, inactiveCount, colorCount, removeActiveWork, activateFirstInactive, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, NoDupNat_append, activateFirstInactive_len_le, activateFirstInactive_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeActiveWork_pm, removeActiveWork_pl, removeActiveWork_pf, NoDupNat_wid_ap_id, NoDupNat_wid_activateFirstInactive_id, removeActiveWork_xz]; done)
  · (simp_all [NoDupNat, activeCount, inactiveCount, colorCount, removeActiveWork, activateFirstInactive, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, NoDupNat_append, activateFirstInactive_len_le, activateFirstInactive_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeActiveWork_pm, removeActiveWork_pl, removeActiveWork_pf, NoDupNat_wid_ap_id, NoDupNat_wid_activateFirstInactive_id, removeActiveWork_xz]; done)
  · grind [ValidWq, stepWq, NoDupNat, activeCount, inactiveCount, colorCount, removeActiveWork, activateFirstInactive, NoDupNat_append, activateFirstInactive_len_le, activateFirstInactive_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeActiveWork_pm, removeActiveWork_pl, removeActiveWork_pf, NoDupNat_wid_ap_id, NoDupNat_wid_activateFirstInactive_id, removeActiveWork_xz]
  · grind [ValidWq, stepWq, NoDupNat, activeCount, inactiveCount, colorCount, removeActiveWork, activateFirstInactive, NoDupNat_append, activateFirstInactive_len_le, activateFirstInactive_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeActiveWork_pm, removeActiveWork_pl, removeActiveWork_pf, NoDupNat_wid_ap_id, NoDupNat_wid_activateFirstInactive_id, removeActiveWork_xz]
  · rename_i s k h c z; have q := (at' s h k c).2.1 z; have e := rk s h k c
    simp only [stepWq, c, e, Bool.not_true, Bool.false_eq_true, if_false, decide_true, if_true]; exact q
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, activeCount, inactiveCount, colorCount, removeActiveWork, activateFirstInactive, NoDupNat_append, activateFirstInactive_len_le, activateFirstInactive_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeActiveWork_pm, removeActiveWork_pl, removeActiveWork_pf, NoDupNat_wid_ap_id, NoDupNat_wid_activateFirstInactive_id, removeActiveWork_xz])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, activeCount, inactiveCount, colorCount, removeActiveWork, activateFirstInactive, NoDupNat_append, activateFirstInactive_len_le, activateFirstInactive_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeActiveWork_pm, removeActiveWork_pl, removeActiveWork_pf, NoDupNat_wid_ap_id, NoDupNat_wid_activateFirstInactive_id, removeActiveWork_xz]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, activeCount, inactiveCount, colorCount, removeActiveWork, activateFirstInactive, NoDupNat_append, activateFirstInactive_len_le, activateFirstInactive_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeActiveWork_pm, removeActiveWork_pl, removeActiveWork_pf, NoDupNat_wid_ap_id, NoDupNat_wid_activateFirstInactive_id, removeActiveWork_xz])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, activeCount, inactiveCount, colorCount, removeActiveWork, activateFirstInactive, NoDupNat_append, activateFirstInactive_len_le, activateFirstInactive_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeActiveWork_pm, removeActiveWork_pl, removeActiveWork_pf, NoDupNat_wid_ap_id, NoDupNat_wid_activateFirstInactive_id, removeActiveWork_xz]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, activeCount, inactiveCount, colorCount, removeActiveWork, activateFirstInactive, NoDupNat_append, activateFirstInactive_len_le, activateFirstInactive_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeActiveWork_pm, removeActiveWork_pl, removeActiveWork_pf, NoDupNat_wid_ap_id, NoDupNat_wid_activateFirstInactive_id, removeActiveWork_xz])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, activeCount, inactiveCount, colorCount, removeActiveWork, activateFirstInactive, NoDupNat_append, activateFirstInactive_len_le, activateFirstInactive_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeActiveWork_pm, removeActiveWork_pl, removeActiveWork_pf, NoDupNat_wid_ap_id, NoDupNat_wid_activateFirstInactive_id, removeActiveWork_xz]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, activeCount, inactiveCount, colorCount, removeActiveWork, activateFirstInactive, NoDupNat_append, activateFirstInactive_len_le, activateFirstInactive_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeActiveWork_pm, removeActiveWork_pl, removeActiveWork_pf, NoDupNat_wid_ap_id, NoDupNat_wid_activateFirstInactive_id, removeActiveWork_xz])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, activeCount, inactiveCount, colorCount, removeActiveWork, activateFirstInactive, NoDupNat_append, activateFirstInactive_len_le, activateFirstInactive_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeActiveWork_pm, removeActiveWork_pl, removeActiveWork_pf, NoDupNat_wid_ap_id, NoDupNat_wid_activateFirstInactive_id, removeActiveWork_xz]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, activeCount, inactiveCount, colorCount, removeActiveWork, activateFirstInactive, NoDupNat_append, activateFirstInactive_len_le, activateFirstInactive_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeActiveWork_pm, removeActiveWork_pl, removeActiveWork_pf, NoDupNat_wid_ap_id, NoDupNat_wid_activateFirstInactive_id, removeActiveWork_xz])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, activeCount, inactiveCount, colorCount, removeActiveWork, activateFirstInactive, NoDupNat_append, activateFirstInactive_len_le, activateFirstInactive_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeActiveWork_pm, removeActiveWork_pl, removeActiveWork_pf, NoDupNat_wid_ap_id, NoDupNat_wid_activateFirstInactive_id, removeActiveWork_xz]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
