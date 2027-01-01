/-
  AutoPrize (autoprize.org), problem linux-sched-dl-cbs-admission-edf-replenish
  Accepted 2026-12-31, proof id 60216, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem memNat_iff (k : Nat) (l : List Nat) : memNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem memNat_f (k : Nat) (l : List Nat) (h : memNat k l = false) : k ∉ l := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem memNat_app (k : Nat) (l m : List Nat) : memNat k (l ++ m) = (memNat k l || memNat k m) := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem sumBw_append (l m : List DlTask) : sumBw (l ++ m) = sumBw l + sumBw m := by
  induction l <;> first | grind [sumBw] | grind (splits := 20) [sumBw, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat, memNat_iff] | grind (splits := 20) [NoDupNat, memNat_iff, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat, memNat_iff] | grind (splits := 20) [NoDupNat, memNat_iff, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem memNat_app_or (x : Nat) (l m : List Nat) : memNat x (l ++ m) = (memNat x l || memNat x m) := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem sumBw_app_add  (l m : List DlTask) : sumBw  (l ++ m) = sumBw  l + sumBw  m := by
  induction l <;> first | grind [sumBw] | grind (splits := 20) [sumBw, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_tid_ap_id (a : DlTask) (l : List DlTask) (h : NoDupNat (l.map (·.tid))) (h2 : ∀ x ∈ l, x.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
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
theorem NoDupNat_DlTask_tid_uq_hh (l : List DlTask) (hn : NoDupNat (l.map (·.tid))) (x y : DlTask) (hx : x ∈ l) (hy : y ∈ l) (e : x.tid = y.tid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_DlTask_tid_ax_hh (l : List DlTask) (a : DlTask) (hn : NoDupNat (l.map (·.tid))) (h : ∀ y ∈ l, y.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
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
theorem removeTask_xv (tid0 : Nat) (l : List DlTask) (x : DlTask) (r : List DlTask) (h : (removeTask tid0 l) = some (x, r)) (y : DlTask) (hy : y ∈ l) (hc : ¬ (y.tid == tid0)) : y ∈ r := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeTask_xs_hh (h := h)
  rw [h1] at hy; rw [h2]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g | g
  · exact Or.inl g
  · subst g; exact absurd h3 hc
  · exact Or.inr g
theorem sumBw_xa_hh  (l m : List DlTask) : sumBw  (l ++ m) = sumBw  l + sumBw  m := by
  induction l with
  | nil => simp [sumBw]
  | cons a0 t ih => simp only [List.cons_append, sumBw, ih]; omega
theorem sumBw_removeTask_xt_hh  (tid0 : Nat) (l : List DlTask) (x : DlTask) (r : List DlTask) (h : (removeTask tid0 l) = some (x, r)) : sumBw  r + sumBw  [x] = sumBw  l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeTask_xs_hh (h := h)
  rw [h2, h1, sumBw_xa_hh, sumBw_xa_hh, show x :: b = [x] ++ b from rfl, sumBw_xa_hh]; omega
grind_pattern sumBw_removeTask_xt_hh => sumBw  r, removeTask tid0 l, some (x, r)
theorem removeTask_tid_xn_hh (tid0 : Nat) (l : List DlTask) (x : DlTask) (r : List DlTask) (h : (removeTask tid0 l) = some (x, r)) (hn : (l.map (·.tid)).Nodup) : (r.map (·.tid)).Nodup := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeTask_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem NoDupNat_removeTask_tid_xp (tid0 : Nat) (l : List DlTask) (x : DlTask) (r : List DlTask) (h : (removeTask tid0 l) = some (x, r)) (hn : NoDupNat (l.map (·.tid))) : NoDupNat (r.map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; exact removeTask_tid_xn_hh (h := h) (hn := hn)
theorem pickNextEdf_pk_hh  (l : List DlTask) (e : DlTask) (h : pickNextEdf  l = some e) : e ∈ l ∧ (True) := by
  induction l generalizing e with
  | nil => simp [pickNextEdf] at h
  | cons a0 t ih => first | grind [pickNextEdf] | (simp only [pickNextEdf] at h; (repeat' split at h) <;> grind)
grind_pattern pickNextEdf_pk_hh => pickNextEdf  l, some e
theorem pickNextEdf_pk  (l : List DlTask) (e : DlTask) (h : pickNextEdf  l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [pickNextEdf] at h
  | cons a0 t ih => first | grind [pickNextEdf] | (simp only [pickNextEdf] at h; (repeat' split at h) <;> grind)
theorem sumBw_ml_hh  (l : List DlTask) (e : DlTask) (h : e ∈ l) : sumBw  [e] ≤ sumBw  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumBw]; omega
                    · have := ih g; simp only [sumBw] at *; omega
grind_pattern sumBw_ml_hh => sumBw  l, e ∈ l
theorem pickNextEdf_bz_hh  (l : List DlTask) : (pickNextEdf  l = none → ∀ x1 ∈ l, ¬ (x1.throttled = false)) ∧ ∀ b1, pickNextEdf  l = some b1 → (∃ x1 ∈ l, (x1.throttled = false) ∧ b1 = x1) ∧ ∀ x1 ∈ l, (x1.throttled = false) → b1.deadline ≤ x1.deadline := by
  induction l with
  | nil => simp [pickNextEdf]
  | cons a t ih => simp only [pickNextEdf]; constructor <;> grind
theorem pickNextEdf_be  (l : List DlTask) (b1 : DlTask) (h : pickNextEdf  l = some b1) : ∃ x1 ∈ l, (x1.throttled = false) ∧ b1 = x1 := ((pickNextEdf_bz_hh  l).2 b1 h).1
theorem pickNextEdf_bl  (l : List DlTask) (b1 : DlTask) (h : pickNextEdf  l = some b1) (x1 : DlTask) (h1 : x1 ∈ l) (h2 : x1.throttled = false) : b1.deadline ≤ x1.deadline := ((pickNextEdf_bz_hh  l).2 b1 h).2 x1 h1 h2
--auto
theorem tk (k d : Nat) (l : List DlTask) : ∀ r, tickTask k d l = some r → r.map (fun t => t.tid) = l.map (fun t => t.tid) ∧ sumBw r = sumBw l ∧ ∀ x ∈ r, ∃ y ∈ l, x = y ∨ (x = { y with remRuntime := y.remRuntime - d } ∧ d < y.remRuntime ∧ y.throttled = false) ∨ x = { y with remRuntime := 0, throttled := true } := by
  induction l with
  | nil => intro r h; simp [tickTask] at h
  | cons a t ih =>
    have o : ∀ x ∈ t, ∃ y ∈ a :: t, x = y ∨ (x = { y with remRuntime := y.remRuntime - d } ∧ d < y.remRuntime ∧ y.throttled = false) ∨ x = { y with remRuntime := 0, throttled := true } := fun x hx => ⟨x, by simp [hx], Or.inl rfl⟩
    intro r h; simp only [tickTask] at h; split at h
    · split at h
      · cases h
      · rename_i u; simp at u; split at h
        · rename_i v; cases h; refine ⟨by simp, by simp [sumBw], fun x hx => ?_⟩; rcases List.mem_cons.1 hx with g | g
          · exact ⟨a, by simp, Or.inr (Or.inl ⟨g, v, u.1⟩)⟩
          · exact o x g
        · cases h; refine ⟨by simp, by simp [sumBw], fun x hx => ?_⟩; rcases List.mem_cons.1 hx with g | g
          · exact ⟨a, by simp, Or.inr (Or.inr g)⟩
          · exact o x g
    · split at h
      · cases h
      · rename_i u e; cases h; have i := ih _ e; refine ⟨by simp [i.1], by simp [sumBw, i.2.1], fun x hx => ?_⟩; rcases List.mem_cons.1 hx with g | g
        · exact ⟨a, by simp, Or.inl g⟩
        · obtain ⟨y, h1, h2⟩ := i.2.2 x g; exact ⟨y, by simp [h1], h2⟩
theorem rl (n : Nat) (l : List DlTask) : (replenishList n l).2 = l.map (fun t => if t.throttled && t.deadline ≤ n then { t with remRuntime := t.maxRuntime, deadline := n + t.period, throttled := false } else t) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [replenishList, List.map_cons, ← ih]; split <;> rfl
theorem sb (l : List DlTask) (f : DlTask → DlTask) (hf : ∀ t, (f t).bwShare = t.bwShare) : sumBw (l.map f) = sumBw l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, sumBw, ih, hf]
theorem pk (l : List DlTask) : (pickNextEdf l = none → ∀ t ∈ l, t.throttled = true) ∧ ∀ b, pickNextEdf l = some b → ∀ t ∈ l, t.throttled = false → b.deadline ≤ t.deadline := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [pickNextEdf]; split
    · rename_i c; have i := ih.1 c; split
      · rename_i u; refine ⟨by simp, fun b hb x hx hE => ?_⟩; cases hb; rcases List.mem_cons.1 hx with g | g
        · subst g; exact Nat.le_refl _
        · have := i x g; simp_all
      · rename_i u; refine ⟨fun _ x hx => ?_, by simp⟩; rcases List.mem_cons.1 hx with g | g
        · subst g; simpa using u
        · exact i x g
    · rename_i w c; have i := ih.2 w c; refine ⟨by split <;> simp, fun b hb x hx hE => ?_⟩; split at hb
      · rename_i u; simp at u; cases hb; rcases List.mem_cons.1 hx with g | g
        · subst g; exact Nat.le_refl _
        · exact Nat.le_trans u.2 (i x g hE)
      · rename_i u; simp at u; cases hb; rcases List.mem_cons.1 hx with g | g
        · subst g; have := u hE; omega
        · exact i x g hE
theorem rt (n : Nat) (l : List DlTask) : (replenishList n l).2.map (fun t => t.tid) = l.map (fun t => t.tid) := by
  rw [rl, List.map_map]; apply List.map_congr_left; intro t _; simp only [Function.comp]; split <;> rfl
--nohint rt
theorem re (n : Nat) (l : List DlTask) (x : DlTask) (h : x ∈ l) (a : x.throttled = true) (b : x.deadline ≤ n) : { x with remRuntime := x.maxRuntime, deadline := n + x.period, throttled := false } ∈ (replenishList n l).2 := by
  rw [rl]; exact List.mem_map.2 ⟨x, h, by simp [a, b]⟩
--nohint re
--nohint tk
--nohint rl
--nohint sb
--nohint pk

set_option maxHeartbeats 0 in
theorem step_ok (s : DlRqState) (op : DlOp) (h : ValidDlRq s) : ValidDlRq (stepDlRq s op) := by
  simp only [ValidDlRq] at h
  cases op <;> (try simp only [stepDlRq]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidDlRq]); (repeat' apply And.intro)))
  · grind [NoDupNat, memNat, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id]
  · grind [memNat, sumBw, memNat_iff, memNat_f, memNat_app, sumBw_append, memNat_app_or, sumBw_app_add]
  · grind [memNat, memNat_iff, memNat_f, memNat_app, memNat_app_or]
  · grind [memNat, memNat_iff, memNat_f, memNat_app, memNat_app_or]
  · grind [memNat, memNat_iff, memNat_f, memNat_app, memNat_app_or]
  · grind [NoDupNat, removeTask, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeTask_xl, removeTask_xm, removeTask_xu, removeTask_xv, NoDupNat_removeTask_tid_xp]
  · grind [sumBw, removeTask, sumBw_append, sumBw_app_add, removeTask_xl, removeTask_xm, removeTask_xu, removeTask_xv]
  · omega
  · grind [removeTask, removeTask_xl, removeTask_xm, removeTask_xu, removeTask_xv]
  · grind [removeTask, removeTask_xl, removeTask_xm, removeTask_xu, removeTask_xv]
  · rw [(tk _ _ _ _ (by assumption)).1]; exact h.1
  · rw [(tk _ _ _ _ (by assumption)).2.1]; exact h.2.1
  · omega
  · intro x hx; obtain ⟨y, hy, q⟩ := (tk _ _ _ _ (by assumption)).2.2 x hx; have v := h.2.2.2.1 y hy; rcases q with q | ⟨q, q1, q2⟩ | q <;> subst q
    · exact v
    · refine ⟨v.1, v.2.1, v.2.2.1, by have := v.2.2.2.1; simp only; omega, ?_⟩; simp only [q2]; constructor
      · intro z; cases z
      · intro z; omega
    · exact ⟨v.1, v.2.1, v.2.2.1, Nat.zero_le _, by simp⟩
  · have q := congrArg List.length (tk _ _ _ _ (by assumption)).1; simp only [List.length_map] at q; have := h.2.2.2.2; omega
  · rw [rt]; exact h.1
  · rw [rl, sb _ _ (by intro t; split <;> rfl)]; exact h.2.1
  · omega
  · rw [rl]; intro x hx; obtain ⟨y, hy, q⟩ := List.mem_map.1 hx; have v := h.2.2.2.1 y hy; split at q <;> subst q
    · refine ⟨v.1, v.2.1, v.2.2.1, Nat.le_refl _, ?_⟩; have := v.2.1; simp; omega
    · exact v
  · rw [rl, List.length_map]; exact h.2.2.2.2
theorem run_ok (ops : List DlOp) : ∀ s, ValidDlRq s → ValidDlRq (runDlRq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (bwCap : Nat) : ValidDlRq (initDlRq bwCap) := by
  first | (simp [ValidDlRq, initDlRq, NoDupNat, memNat, sumBw, removeTask, tickTask, replenishList, pickNextEdf, memNat_iff, memNat_f, memNat_app, sumBw_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumBw_app_add, NoDupNat_tid_ap_id, removeTask_xl, removeTask_xm, removeTask_xu, removeTask_xv, NoDupNat_removeTask_tid_xp, pickNextEdf_pk, pickNextEdf_be, pickNextEdf_bl]; done) | grind [ValidDlRq, initDlRq, NoDupNat, memNat, sumBw, removeTask, tickTask, replenishList, pickNextEdf, memNat_iff, memNat_f, memNat_app, sumBw_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumBw_app_add, NoDupNat_tid_ap_id, removeTask_xl, removeTask_xm, removeTask_xu, removeTask_xv, NoDupNat_removeTask_tid_xp, pickNextEdf_pk, pickNextEdf_be, pickNextEdf_bl] | (simp [ValidDlRq, initDlRq, NoDupNat, memNat, sumBw, removeTask, tickTask, replenishList, pickNextEdf, memNat_iff, memNat_f, memNat_app, sumBw_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumBw_app_add, NoDupNat_tid_ap_id, removeTask_xl, removeTask_xm, removeTask_xu, removeTask_xv, NoDupNat_removeTask_tid_xp, pickNextEdf_pk, pickNextEdf_be, pickNextEdf_bl]; omega)
theorem reach_ok (bwCap : Nat) (ops : List DlOp) : ValidDlRq (runDlRq (initDlRq bwCap) ops) := run_ok ops _ (init_ok bwCap)
grind_pattern reach_ok => runDlRq (initDlRq bwCap) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDlRq, initDlRq, NoDupNat, memNat, sumBw, removeTask, tickTask, replenishList, pickNextEdf, memNat_iff, memNat_f, memNat_app, sumBw_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumBw_app_add, NoDupNat_tid_ap_id, removeTask_xl, removeTask_xm, removeTask_xu, removeTask_xv, NoDupNat_removeTask_tid_xp, pickNextEdf_pk, pickNextEdf_be, pickNextEdf_bl]; done) | grind [ValidDlRq, initDlRq, NoDupNat, memNat, sumBw, removeTask, tickTask, replenishList, pickNextEdf, memNat_iff, memNat_f, memNat_app, sumBw_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumBw_app_add, NoDupNat_tid_ap_id, removeTask_xl, removeTask_xm, removeTask_xu, removeTask_xv, NoDupNat_removeTask_tid_xp, pickNextEdf_pk, pickNextEdf_be, pickNextEdf_bl] | (simp [ValidDlRq, initDlRq, NoDupNat, memNat, sumBw, removeTask, tickTask, replenishList, pickNextEdf, memNat_iff, memNat_f, memNat_app, sumBw_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumBw_app_add, NoDupNat_tid_ap_id, removeTask_xl, removeTask_xm, removeTask_xu, removeTask_xv, NoDupNat_removeTask_tid_xp, pickNextEdf_pk, pickNextEdf_be, pickNextEdf_bl]; omega))
  · (simp_all [NoDupNat, memNat, sumBw, removeTask, tickTask, replenishList, pickNextEdf, initDlRq, stepDlRq, runDlRq, ValidDlRq, dlWitnessTrace, memNat_iff, memNat_f, memNat_app, sumBw_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumBw_app_add, NoDupNat_tid_ap_id, removeTask_xl, removeTask_xm, removeTask_xu, removeTask_xv, NoDupNat_removeTask_tid_xp, pickNextEdf_pk, pickNextEdf_be, pickNextEdf_bl]; done)
  · (simp_all [NoDupNat, memNat, sumBw, removeTask, tickTask, replenishList, pickNextEdf, initDlRq, stepDlRq, runDlRq, ValidDlRq, dlWitnessTrace, memNat_iff, memNat_f, memNat_app, sumBw_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumBw_app_add, NoDupNat_tid_ap_id, removeTask_xl, removeTask_xm, removeTask_xu, removeTask_xv, NoDupNat_removeTask_tid_xp, pickNextEdf_pk, pickNextEdf_be, pickNextEdf_bl]; done)
  · (simp_all [NoDupNat, memNat, sumBw, removeTask, tickTask, replenishList, pickNextEdf, initDlRq, stepDlRq, runDlRq, ValidDlRq, dlWitnessTrace, memNat_iff, memNat_f, memNat_app, sumBw_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumBw_app_add, NoDupNat_tid_ap_id, removeTask_xl, removeTask_xm, removeTask_xu, removeTask_xv, NoDupNat_removeTask_tid_xp, pickNextEdf_pk, pickNextEdf_be, pickNextEdf_bl]; done)
  · (simp_all [NoDupNat, memNat, sumBw, removeTask, tickTask, replenishList, pickNextEdf, initDlRq, stepDlRq, runDlRq, ValidDlRq, dlWitnessTrace, memNat_iff, memNat_f, memNat_app, sumBw_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumBw_app_add, NoDupNat_tid_ap_id, removeTask_xl, removeTask_xm, removeTask_xu, removeTask_xv, NoDupNat_removeTask_tid_xp, pickNextEdf_pk, pickNextEdf_be, pickNextEdf_bl]; done)
  · grind [ValidDlRq, stepDlRq, NoDupNat, memNat, sumBw, removeTask, tickTask, replenishList, pickNextEdf, memNat_iff, memNat_f, memNat_app, sumBw_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumBw_app_add, NoDupNat_tid_ap_id, removeTask_xl, removeTask_xm, removeTask_xu, removeTask_xv, NoDupNat_removeTask_tid_xp, pickNextEdf_pk, pickNextEdf_be, pickNextEdf_bl]
  · exact (pk _).2 _ (by assumption) _ (by assumption) (by assumption)
  · have m := ‹_ ∈ DlRqState.tasks _›; have a := ‹_ = true›; have b := ‹DlTask.deadline _ ≤ _›
    simp only [stepDlRq]; rw [if_neg (by omega)]; exact ⟨_, re _ _ _ m a b, rfl, rfl, rfl, rfl⟩
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDlRq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, sumBw, removeTask, tickTask, replenishList, pickNextEdf, memNat_iff, memNat_f, memNat_app, sumBw_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumBw_app_add, NoDupNat_tid_ap_id, removeTask_xl, removeTask_xm, removeTask_xu, removeTask_xv, NoDupNat_removeTask_tid_xp, pickNextEdf_pk, pickNextEdf_be, pickNextEdf_bl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDlRq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, sumBw, removeTask, tickTask, replenishList, pickNextEdf, memNat_iff, memNat_f, memNat_app, sumBw_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumBw_app_add, NoDupNat_tid_ap_id, removeTask_xl, removeTask_xm, removeTask_xu, removeTask_xv, NoDupNat_removeTask_tid_xp, pickNextEdf_pk, pickNextEdf_be, pickNextEdf_bl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDlRq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, sumBw, removeTask, tickTask, replenishList, pickNextEdf, memNat_iff, memNat_f, memNat_app, sumBw_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumBw_app_add, NoDupNat_tid_ap_id, removeTask_xl, removeTask_xm, removeTask_xu, removeTask_xv, NoDupNat_removeTask_tid_xp, pickNextEdf_pk, pickNextEdf_be, pickNextEdf_bl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDlRq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, sumBw, removeTask, tickTask, replenishList, pickNextEdf, memNat_iff, memNat_f, memNat_app, sumBw_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumBw_app_add, NoDupNat_tid_ap_id, removeTask_xl, removeTask_xm, removeTask_xu, removeTask_xv, NoDupNat_removeTask_tid_xp, pickNextEdf_pk, pickNextEdf_be, pickNextEdf_bl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDlRq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, sumBw, removeTask, tickTask, replenishList, pickNextEdf, memNat_iff, memNat_f, memNat_app, sumBw_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumBw_app_add, NoDupNat_tid_ap_id, removeTask_xl, removeTask_xm, removeTask_xu, removeTask_xv, NoDupNat_removeTask_tid_xp, pickNextEdf_pk, pickNextEdf_be, pickNextEdf_bl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDlRq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, sumBw, removeTask, tickTask, replenishList, pickNextEdf, memNat_iff, memNat_f, memNat_app, sumBw_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumBw_app_add, NoDupNat_tid_ap_id, removeTask_xl, removeTask_xm, removeTask_xu, removeTask_xv, NoDupNat_removeTask_tid_xp, pickNextEdf_pk, pickNextEdf_be, pickNextEdf_bl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDlRq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, sumBw, removeTask, tickTask, replenishList, pickNextEdf, memNat_iff, memNat_f, memNat_app, sumBw_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumBw_app_add, NoDupNat_tid_ap_id, removeTask_xl, removeTask_xm, removeTask_xu, removeTask_xv, NoDupNat_removeTask_tid_xp, pickNextEdf_pk, pickNextEdf_be, pickNextEdf_bl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDlRq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, sumBw, removeTask, tickTask, replenishList, pickNextEdf, memNat_iff, memNat_f, memNat_app, sumBw_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumBw_app_add, NoDupNat_tid_ap_id, removeTask_xl, removeTask_xm, removeTask_xu, removeTask_xv, NoDupNat_removeTask_tid_xp, pickNextEdf_pk, pickNextEdf_be, pickNextEdf_bl]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
