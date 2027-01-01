/-
  AutoPrize (autoprize.org), problem linux-ipc-sysv-msgq-type-filter-quota
  Accepted 2026-12-31, proof id 60151, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumMsgBytes_append (l m : List SysvMsg) : sumMsgBytes (l ++ m) = sumMsgBytes l + sumMsgBytes m := by
  induction l <;> first | grind [sumMsgBytes] | grind (splits := 20) [sumMsgBytes, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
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
theorem sumMsgBytes_app_add  (l m : List SysvMsg) : sumMsgBytes  (l ++ m) = sumMsgBytes  l + sumMsgBytes  m := by
  induction l <;> first | grind [sumMsgBytes] | grind (splits := 20) [sumMsgBytes, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_mid_ap_id (a : SysvMsg) (l : List SysvMsg) (h : NoDupNat (l.map (·.mid))) (h2 : ∀ x ∈ l, x.mid ≠ a.mid) : NoDupNat ((l ++ [a]).map (·.mid)) := by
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
theorem NoDupNat_SysvMsg_mid_uq_hh (l : List SysvMsg) (hn : NoDupNat (l.map (·.mid))) (x y : SysvMsg) (hx : x ∈ l) (hy : y ∈ l) (e : x.mid = y.mid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_SysvMsg_mid_ax_hh (l : List SysvMsg) (a : SysvMsg) (hn : NoDupNat (l.map (·.mid))) (h : ∀ y ∈ l, y.mid ≠ a.mid) : NoDupNat ((l ++ [a]).map (·.mid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem takeExact_xs_hh (t0 : Nat) (l : List SysvMsg) (x : SysvMsg) (r : List SysvMsg) (h : (takeExact t0 l) = some (x, r)) : ∃ a b, l = a ++ x :: b ∧ r = a ++ b ∧ (x.mtype == t0) := by
  induction l generalizing r with
  | nil => simp [takeExact] at h
  | cons a0 t ih =>
    simp only [takeExact] at h ⊢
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
theorem takeExact_xl (t0 : Nat) (l : List SysvMsg) (x : SysvMsg) (r : List SysvMsg) (h : (takeExact t0 l) = some (x, r)) : r.length + 1 = l.length := by
  obtain ⟨a, b, h1, h2, h3⟩ := takeExact_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem takeExact_xm (t0 : Nat) (l : List SysvMsg) (x : SysvMsg) (r : List SysvMsg) (h : (takeExact t0 l) = some (x, r)) : x ∈ l ∧ (x.mtype == t0) := by
  obtain ⟨a, b, h1, h2, h3⟩ := takeExact_xs_hh (h := h)
  exact ⟨by rw [h1]; simp, h3⟩
theorem takeExact_xu (t0 : Nat) (l : List SysvMsg) (x : SysvMsg) (r : List SysvMsg) (h : (takeExact t0 l) = some (x, r)) (y : SysvMsg) (hy : y ∈ r) : y ∈ l := by
  obtain ⟨a, b, h1, h2, h3⟩ := takeExact_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem takeExact_xv (t0 : Nat) (l : List SysvMsg) (x : SysvMsg) (r : List SysvMsg) (h : (takeExact t0 l) = some (x, r)) (y : SysvMsg) (hy : y ∈ l) (hc : ¬ (y.mtype == t0)) : y ∈ r := by
  obtain ⟨a, b, h1, h2, h3⟩ := takeExact_xs_hh (h := h)
  rw [h1] at hy; rw [h2]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g | g
  · exact Or.inl g
  · subst g; exact absurd h3 hc
  · exact Or.inr g
theorem sumMsgBytes_xa_hh  (l m : List SysvMsg) : sumMsgBytes  (l ++ m) = sumMsgBytes  l + sumMsgBytes  m := by
  induction l with
  | nil => simp [sumMsgBytes]
  | cons a0 t ih => simp only [List.cons_append, sumMsgBytes, ih]; omega
theorem sumMsgBytes_takeExact_xt_hh  (t0 : Nat) (l : List SysvMsg) (x : SysvMsg) (r : List SysvMsg) (h : (takeExact t0 l) = some (x, r)) : sumMsgBytes  r + sumMsgBytes  [x] = sumMsgBytes  l := by
  obtain ⟨a, b, h1, h2, h3⟩ := takeExact_xs_hh (h := h)
  rw [h2, h1, sumMsgBytes_xa_hh, sumMsgBytes_xa_hh, show x :: b = [x] ++ b from rfl, sumMsgBytes_xa_hh]; omega
grind_pattern sumMsgBytes_takeExact_xt_hh => sumMsgBytes  r, takeExact t0 l, some (x, r)
theorem takeExact_mid_xn_hh (t0 : Nat) (l : List SysvMsg) (x : SysvMsg) (r : List SysvMsg) (h : (takeExact t0 l) = some (x, r)) (hn : (l.map (·.mid)).Nodup) : (r.map (·.mid)).Nodup := by
  obtain ⟨a, b, h1, h2, h3⟩ := takeExact_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem NoDupNat_takeExact_mid_xp (t0 : Nat) (l : List SysvMsg) (x : SysvMsg) (r : List SysvMsg) (h : (takeExact t0 l) = some (x, r)) (hn : NoDupNat (l.map (·.mid))) : NoDupNat (r.map (·.mid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; exact takeExact_mid_xn_hh (h := h) (hn := hn)
theorem sumMsgBytes_ml_hh  (l : List SysvMsg) (e : SysvMsg) (h : e ∈ l) : sumMsgBytes  [e] ≤ sumMsgBytes  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumMsgBytes]; omega
                    · have := ih g; simp only [sumMsgBytes] at *; omega
grind_pattern sumMsgBytes_ml_hh => sumMsgBytes  l, e ∈ l
theorem minTypeLeq_bz_hh (bound0 : Nat) (l : List SysvMsg) : (minTypeLeq bound0 l = none → ∀ x1 ∈ l, ¬ (x1.mtype ≤ bound0)) ∧ ∀ b1, minTypeLeq bound0 l = some b1 → (∃ x1 ∈ l, (x1.mtype ≤ bound0) ∧ b1 = x1.mtype) ∧ ∀ x1 ∈ l, (x1.mtype ≤ bound0) → b1 ≤ x1.mtype := by
  induction l with
  | nil => simp [minTypeLeq]
  | cons a t ih => simp only [minTypeLeq]; constructor <;> grind
theorem minTypeLeq_be (bound0 : Nat) (l : List SysvMsg) (b1 : Nat) (h : minTypeLeq bound0 l = some b1) : ∃ x1 ∈ l, (x1.mtype ≤ bound0) ∧ b1 = x1.mtype := ((minTypeLeq_bz_hh bound0 l).2 b1 h).1
theorem minTypeLeq_bl (bound0 : Nat) (l : List SysvMsg) (b1 : Nat) (h : minTypeLeq bound0 l = some b1) (x1 : SysvMsg) (h1 : x1 ∈ l) (h2 : x1.mtype ≤ bound0) : b1 ≤ x1.mtype := ((minTypeLeq_bz_hh bound0 l).2 b1 h).2 x1 h1 h2
theorem takeMinLeq_xs_hh (bound0 : Nat) (q0 : List SysvMsg) (x : SysvMsg) (r : List SysvMsg) (h : takeMinLeq bound0 q0 = some (x, r)) : ∃ a b, q0 = a ++ x :: b ∧ r = a ++ b := by
  simp only [takeMinLeq] at h; (repeat' split at h) <;> first | (cases h; done) | (obtain ⟨a, b, h1, h2, _⟩ := takeExact_xs_hh (h := h); exact ⟨a, b, h1, h2⟩)
theorem takeMinLeq_xl (bound0 : Nat) (q0 : List SysvMsg) (x : SysvMsg) (r : List SysvMsg) (h : takeMinLeq bound0 q0 = some (x, r)) : r.length + 1 = q0.length := by
  obtain ⟨a, b, h1, h2⟩ := takeMinLeq_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem takeMinLeq_xm (bound0 : Nat) (q0 : List SysvMsg) (x : SysvMsg) (r : List SysvMsg) (h : takeMinLeq bound0 q0 = some (x, r)) : x ∈ q0 := by
  obtain ⟨a, b, h1, h2⟩ := takeMinLeq_xs_hh (h := h)
  rw [h1]; simp
theorem takeMinLeq_xu (bound0 : Nat) (q0 : List SysvMsg) (x : SysvMsg) (r : List SysvMsg) (h : takeMinLeq bound0 q0 = some (x, r)) (y : SysvMsg) (hy : y ∈ r) : y ∈ q0 := by
  obtain ⟨a, b, h1, h2⟩ := takeMinLeq_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem sumMsgBytes_takeMinLeq_xt_hh  (bound0 : Nat) (q0 : List SysvMsg) (x : SysvMsg) (r : List SysvMsg) (h : takeMinLeq bound0 q0 = some (x, r)) : sumMsgBytes  r + sumMsgBytes  [x] = sumMsgBytes  q0 := by
  obtain ⟨a, b, h1, h2⟩ := takeMinLeq_xs_hh (h := h)
  rw [h2, h1, sumMsgBytes_xa_hh, sumMsgBytes_xa_hh, show x :: b = [x] ++ b from rfl, sumMsgBytes_xa_hh]; omega
grind_pattern sumMsgBytes_takeMinLeq_xt_hh => sumMsgBytes  r, takeMinLeq bound0 q0, some (x, r)
--auto
theorem nn (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp only [NoDupNat, List.nodup_cons, ih]
theorem te (k : Nat) (l : List SysvMsg) : ∀ m q, takeExact k l = some (m, q) → l.Perm (m :: q) ∧ m.mtype = k := by
  induction l with
  | nil => intro m q h; simp [takeExact] at h
  | cons a t ih =>
    intro m q h; simp only [takeExact] at h; split at h
    · rename_i c; cases h; exact ⟨List.Perm.refl _, by simpa using c⟩
    · split at h
      · cases h
      · rename_i e; cases h; have i := ih _ _ e; exact ⟨(i.1.cons a).trans (List.Perm.swap _ _ _), i.2⟩
theorem mt (b : Nat) (l : List SysvMsg) : (∀ k, minTypeLeq b l = some k → k ≤ b ∧ ∀ x ∈ l, x.mtype ≤ b → k ≤ x.mtype) ∧ (minTypeLeq b l = none → ∀ x ∈ l, ¬ x.mtype ≤ b) := by
  induction l with
  | nil => simp [minTypeLeq]
  | cons a t ih =>
    constructor
    · intro k h; simp only [minTypeLeq] at h; split at h
      · rename_i e; split at h
        · cases h; refine ⟨by assumption, fun x hx y => ?_⟩; rcases List.mem_cons.1 hx with g | g
          · rw [g]; exact Nat.le_refl _
          · exact absurd y (ih.2 e x g)
        · cases h
      · rename_i b' e; have i := ih.1 _ e; split at h
        · rename_i c; simp at c; cases h; refine ⟨c.1, fun x hx y => ?_⟩; rcases List.mem_cons.1 hx with g | g
          · rw [g]; exact Nat.le_refl _
          · have := i.2 x g y; omega
        · rename_i c; simp at c; cases h; refine ⟨i.1, fun x hx y => ?_⟩; rcases List.mem_cons.1 hx with g | g
          · rw [g] at y ⊢; exact c y
          · exact i.2 x g y
    · intro h; simp only [minTypeLeq] at h; split at h
      · rename_i e; split at h
        · cases h
        · rename_i c; intro x hx; rcases List.mem_cons.1 hx with g | g
          · rw [g]; exact c
          · exact ih.2 e x g
      · split at h <;> cases h
theorem tm (b : Nat) (l : List SysvMsg) (m : SysvMsg) (q : List SysvMsg) (h : takeMinLeq b l = some (m, q)) : l.Perm (m :: q) ∧ m.mtype ≤ b ∧ ∀ x ∈ l, x.mtype ≤ b → m.mtype ≤ x.mtype := by
  simp only [takeMinLeq] at h; split at h
  · cases h
  · rename_i e; have i := te _ _ _ _ h; have j := (mt _ _).1 _ e; rw [i.2]; exact ⟨i.1, j⟩
theorem sl (d : RcvMode) (l : List SysvMsg) (m : SysvMsg) (q : List SysvMsg) (h : selectMsg d l = some (m, q)) : l.Perm (m :: q) := by
  cases d with
  | anyFirst => simp only [selectMsg] at h; split at h
                · cases h
                · cases h; exact List.Perm.refl _
  | exactType t => exact (te _ _ _ _ h).1
  | minLeq b => exact (tm _ _ _ _ h).1
theorem sp (l m : List SysvMsg) (h : l.Perm m) : sumMsgBytes l = sumMsgBytes m := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sumMsgBytes, ih]
  | swap => simp only [sumMsgBytes]; omega
  | trans _ _ a b => exact a.trans b
theorem rmv (ops : List MsgqOp) : ∀ s : MsgqState, s.removed = true → s.queue = [] → (runMsgq s ops).queue = [] := by
  induction ops with
  | nil => intro s _ h; exact h
  | cons a t ih => intro s r q; refine ih _ ?_ ?_ <;> cases a <;> simp [stepMsgq, r, q]
--nohint nn
--nohint te
--nohint mt
--nohint tm
--nohint sl
--nohint sp
--nohint rmv

set_option maxHeartbeats 0 in
theorem step_ok (s : MsgqState) (op : MsgqOp) (h : ValidMsgq s) : ValidMsgq (stepMsgq s op) := by
  simp only [ValidMsgq] at h
  cases op <;> (try simp only [stepMsgq]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMsgq]); (repeat' apply And.intro)))
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_mid_ap_id]
  · grind []
  · grind [sumMsgBytes, sumMsgBytes_append, sumMsgBytes_app_add]
  · grind []
  · grind []
  · grind []
  · omega
  · have p := sl _ _ _ _ (by assumption); have q := h.1; rw [nn] at q ⊢; have z := (p.map (fun m => m.mid)).nodup_iff.1 q; exact (List.nodup_cons.1 z).2
  · have p := sl _ _ _ _ (by assumption); exact fun m hm => h.2.1 m (p.mem_iff.2 (List.mem_cons_of_mem _ hm))
  · have p := sp _ _ (sl _ _ _ _ (by assumption)); have r := h.2.2.1; rw [p] at r; simp only [sumMsgBytes] at r; omega
  · omega
  · grind [takeExact, minTypeLeq, takeMinLeq, selectMsg, takeExact_xl, takeExact_xm, takeExact_xu, takeExact_xv, minTypeLeq_be, minTypeLeq_bl, takeMinLeq_xl, takeMinLeq_xm, takeMinLeq_xu]
  · have p := (sl _ _ _ _ (by assumption)).length_eq; have q := h.2.2.2.2.2.1; rw [List.length_cons] at p; omega
  · have p := sp _ _ (sl _ _ _ _ (by assumption)); have q := h.2.2.2.2.2.2; have r := h.2.2.1; rw [p] at r; simp only [sumMsgBytes] at r; omega
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_mid_ap_id]
  · grind []
  · omega
  · grind []
  · grind []
  · omega
  · omega
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_mid_ap_id]
  · grind []
  · grind [sumMsgBytes, sumMsgBytes_append, sumMsgBytes_app_add]
  · omega
  · grind []
  · grind []
  · omega
theorem run_ok (ops : List MsgqOp) : ∀ s, ValidMsgq s → ValidMsgq (runMsgq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidMsgq (initMsgq ) := by
  first | (simp [ValidMsgq, initMsgq, NoDupNat, sumMsgBytes, takeExact, minTypeLeq, takeMinLeq, selectMsg, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_mid_ap_id, takeExact_xl, takeExact_xm, takeExact_xu, takeExact_xv, NoDupNat_takeExact_mid_xp, minTypeLeq_be, minTypeLeq_bl, takeMinLeq_xl, takeMinLeq_xm, takeMinLeq_xu]; done) | grind [ValidMsgq, initMsgq, NoDupNat, sumMsgBytes, takeExact, minTypeLeq, takeMinLeq, selectMsg, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_mid_ap_id, takeExact_xl, takeExact_xm, takeExact_xu, takeExact_xv, NoDupNat_takeExact_mid_xp, minTypeLeq_be, minTypeLeq_bl, takeMinLeq_xl, takeMinLeq_xm, takeMinLeq_xu] | (simp [ValidMsgq, initMsgq, NoDupNat, sumMsgBytes, takeExact, minTypeLeq, takeMinLeq, selectMsg, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_mid_ap_id, takeExact_xl, takeExact_xm, takeExact_xu, takeExact_xv, NoDupNat_takeExact_mid_xp, minTypeLeq_be, minTypeLeq_bl, takeMinLeq_xl, takeMinLeq_xm, takeMinLeq_xu]; omega)
theorem reach_ok  (ops : List MsgqOp) : ValidMsgq (runMsgq (initMsgq ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runMsgq (initMsgq ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMsgq, initMsgq, NoDupNat, sumMsgBytes, takeExact, minTypeLeq, takeMinLeq, selectMsg, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_mid_ap_id, takeExact_xl, takeExact_xm, takeExact_xu, takeExact_xv, NoDupNat_takeExact_mid_xp, minTypeLeq_be, minTypeLeq_bl, takeMinLeq_xl, takeMinLeq_xm, takeMinLeq_xu]; done) | grind [ValidMsgq, initMsgq, NoDupNat, sumMsgBytes, takeExact, minTypeLeq, takeMinLeq, selectMsg, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_mid_ap_id, takeExact_xl, takeExact_xm, takeExact_xu, takeExact_xv, NoDupNat_takeExact_mid_xp, minTypeLeq_be, minTypeLeq_bl, takeMinLeq_xl, takeMinLeq_xm, takeMinLeq_xu] | (simp [ValidMsgq, initMsgq, NoDupNat, sumMsgBytes, takeExact, minTypeLeq, takeMinLeq, selectMsg, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_mid_ap_id, takeExact_xl, takeExact_xm, takeExact_xu, takeExact_xv, NoDupNat_takeExact_mid_xp, minTypeLeq_be, minTypeLeq_bl, takeMinLeq_xl, takeMinLeq_xm, takeMinLeq_xu]; omega))
  · (simp_all [NoDupNat, sumMsgBytes, takeExact, minTypeLeq, takeMinLeq, selectMsg, initMsgq, stepMsgq, runMsgq, ValidMsgq, msgqWitnessTrace, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_mid_ap_id, takeExact_xl, takeExact_xm, takeExact_xu, takeExact_xv, NoDupNat_takeExact_mid_xp, minTypeLeq_be, minTypeLeq_bl, takeMinLeq_xl, takeMinLeq_xm, takeMinLeq_xu]; done)
  · (simp_all [NoDupNat, sumMsgBytes, takeExact, minTypeLeq, takeMinLeq, selectMsg, initMsgq, stepMsgq, runMsgq, ValidMsgq, msgqWitnessTrace, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_mid_ap_id, takeExact_xl, takeExact_xm, takeExact_xu, takeExact_xv, NoDupNat_takeExact_mid_xp, minTypeLeq_be, minTypeLeq_bl, takeMinLeq_xl, takeMinLeq_xm, takeMinLeq_xu]; done)
  · (simp_all [NoDupNat, sumMsgBytes, takeExact, minTypeLeq, takeMinLeq, selectMsg, initMsgq, stepMsgq, runMsgq, ValidMsgq, msgqWitnessTrace, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_mid_ap_id, takeExact_xl, takeExact_xm, takeExact_xu, takeExact_xv, NoDupNat_takeExact_mid_xp, minTypeLeq_be, minTypeLeq_bl, takeMinLeq_xl, takeMinLeq_xm, takeMinLeq_xu]; done)
  · grind [ValidMsgq, stepMsgq, NoDupNat, sumMsgBytes, takeExact, minTypeLeq, takeMinLeq, selectMsg, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_mid_ap_id, takeExact_xl, takeExact_xm, takeExact_xu, takeExact_xv, NoDupNat_takeExact_mid_xp, minTypeLeq_be, minTypeLeq_bl, takeMinLeq_xl, takeMinLeq_xm, takeMinLeq_xu]
  · exact (tm _ _ _ _ (by assumption)).2.1
  · grind [ValidMsgq, stepMsgq, NoDupNat, sumMsgBytes, takeExact, minTypeLeq, takeMinLeq, selectMsg, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_mid_ap_id, takeExact_xl, takeExact_xm, takeExact_xu, takeExact_xv, NoDupNat_takeExact_mid_xp, minTypeLeq_be, minTypeLeq_bl, takeMinLeq_xl, takeMinLeq_xm, takeMinLeq_xu]
  · exact (tm _ _ _ _ (by assumption)).2.2 _ (by assumption) (by assumption)
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runMsgq, NoDupNat, sumMsgBytes, takeExact, minTypeLeq, takeMinLeq, selectMsg, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_mid_ap_id, takeExact_xl, takeExact_xm, takeExact_xu, takeExact_xv, NoDupNat_takeExact_mid_xp, minTypeLeq_be, minTypeLeq_bl, takeMinLeq_xl, takeMinLeq_xm, takeMinLeq_xu]
       | cons op t ih =>
         simp only [runMsgq] at *
         have h1 := ih (stepMsgq s op)
         cases op <;> simp only [stepMsgq] at * <;> (repeat' split at *) <;> first | omega | grind [ValidMsgq, NoDupNat, sumMsgBytes, takeExact, minTypeLeq, takeMinLeq, selectMsg, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_mid_ap_id, takeExact_xl, takeExact_xm, takeExact_xu, takeExact_xv, NoDupNat_takeExact_mid_xp, minTypeLeq_be, minTypeLeq_bl, takeMinLeq_xl, takeMinLeq_xm, takeMinLeq_xu])
  · rename_i v r; exact rmv _ _ r (v.2.2.2.2.1 r)
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runMsgq, NoDupNat, sumMsgBytes, takeExact, minTypeLeq, takeMinLeq, selectMsg, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_mid_ap_id, takeExact_xl, takeExact_xm, takeExact_xu, takeExact_xv, NoDupNat_takeExact_mid_xp, minTypeLeq_be, minTypeLeq_bl, takeMinLeq_xl, takeMinLeq_xm, takeMinLeq_xu]
       | cons op t ih =>
         simp only [runMsgq] at *
         have h1 := ih (stepMsgq s op)
         cases op <;> simp only [stepMsgq] at * <;> (repeat' split at *) <;> first | omega | grind [ValidMsgq, NoDupNat, sumMsgBytes, takeExact, minTypeLeq, takeMinLeq, selectMsg, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_mid_ap_id, takeExact_xl, takeExact_xm, takeExact_xu, takeExact_xv, NoDupNat_takeExact_mid_xp, minTypeLeq_be, minTypeLeq_bl, takeMinLeq_xl, takeMinLeq_xm, takeMinLeq_xu])
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runMsgq, NoDupNat, sumMsgBytes, takeExact, minTypeLeq, takeMinLeq, selectMsg, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_mid_ap_id, takeExact_xl, takeExact_xm, takeExact_xu, takeExact_xv, NoDupNat_takeExact_mid_xp, minTypeLeq_be, minTypeLeq_bl, takeMinLeq_xl, takeMinLeq_xm, takeMinLeq_xu]
       | cons op t ih =>
         simp only [runMsgq] at *
         have h1 := ih (stepMsgq s op)
         cases op <;> simp only [stepMsgq] at * <;> (repeat' split at *) <;> first | omega | grind [ValidMsgq, NoDupNat, sumMsgBytes, takeExact, minTypeLeq, takeMinLeq, selectMsg, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_mid_ap_id, takeExact_xl, takeExact_xm, takeExact_xu, takeExact_xv, NoDupNat_takeExact_mid_xp, minTypeLeq_be, minTypeLeq_bl, takeMinLeq_xl, takeMinLeq_xm, takeMinLeq_xu])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, sumMsgBytes, takeExact, minTypeLeq, takeMinLeq, selectMsg, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_mid_ap_id, takeExact_xl, takeExact_xm, takeExact_xu, takeExact_xv, NoDupNat_takeExact_mid_xp, minTypeLeq_be, minTypeLeq_bl, takeMinLeq_xl, takeMinLeq_xm, takeMinLeq_xu])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, sumMsgBytes, takeExact, minTypeLeq, takeMinLeq, selectMsg, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_mid_ap_id, takeExact_xl, takeExact_xm, takeExact_xu, takeExact_xv, NoDupNat_takeExact_mid_xp, minTypeLeq_be, minTypeLeq_bl, takeMinLeq_xl, takeMinLeq_xm, takeMinLeq_xu]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, sumMsgBytes, takeExact, minTypeLeq, takeMinLeq, selectMsg, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_mid_ap_id, takeExact_xl, takeExact_xm, takeExact_xu, takeExact_xv, NoDupNat_takeExact_mid_xp, minTypeLeq_be, minTypeLeq_bl, takeMinLeq_xl, takeMinLeq_xm, takeMinLeq_xu])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, sumMsgBytes, takeExact, minTypeLeq, takeMinLeq, selectMsg, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_mid_ap_id, takeExact_xl, takeExact_xm, takeExact_xu, takeExact_xv, NoDupNat_takeExact_mid_xp, minTypeLeq_be, minTypeLeq_bl, takeMinLeq_xl, takeMinLeq_xm, takeMinLeq_xu]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, sumMsgBytes, takeExact, minTypeLeq, takeMinLeq, selectMsg, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_mid_ap_id, takeExact_xl, takeExact_xm, takeExact_xu, takeExact_xv, NoDupNat_takeExact_mid_xp, minTypeLeq_be, minTypeLeq_bl, takeMinLeq_xl, takeMinLeq_xm, takeMinLeq_xu])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, sumMsgBytes, takeExact, minTypeLeq, takeMinLeq, selectMsg, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_mid_ap_id, takeExact_xl, takeExact_xm, takeExact_xu, takeExact_xv, NoDupNat_takeExact_mid_xp, minTypeLeq_be, minTypeLeq_bl, takeMinLeq_xl, takeMinLeq_xm, takeMinLeq_xu]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, sumMsgBytes, takeExact, minTypeLeq, takeMinLeq, selectMsg, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_mid_ap_id, takeExact_xl, takeExact_xm, takeExact_xu, takeExact_xv, NoDupNat_takeExact_mid_xp, minTypeLeq_be, minTypeLeq_bl, takeMinLeq_xl, takeMinLeq_xm, takeMinLeq_xu])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, sumMsgBytes, takeExact, minTypeLeq, takeMinLeq, selectMsg, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_mid_ap_id, takeExact_xl, takeExact_xm, takeExact_xu, takeExact_xv, NoDupNat_takeExact_mid_xp, minTypeLeq_be, minTypeLeq_bl, takeMinLeq_xl, takeMinLeq_xm, takeMinLeq_xu]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
