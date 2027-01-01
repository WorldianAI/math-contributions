/-
  AutoPrize (autoprize.org), problem linux-ipc-msg-type-select-qbytes
  Accepted 2026-12-31, proof id 60160, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findMsg_mem (k : Nat) (l : List MsgEntry) (e : MsgEntry) (h : findMsg k l = some e) : e ∈ l ∧ e.mid = k := by
  induction l <;> first | grind [findMsg] | grind (splits := 20) [findMsg, Option.isSome]
theorem findMsg_none (k : Nat) (l : List MsgEntry) (h : findMsg k l = none) : ∀ e ∈ l, e.mid ≠ k := by
  induction l <;> first | grind [findMsg] | grind (splits := 20) [findMsg, Option.isSome]
theorem findMsg_isNone (k : Nat) (l : List MsgEntry) (h : (findMsg k l).isSome = false) : findMsg k l = none := by
  induction l <;> first | grind [findMsg, Option.isSome] | grind (splits := 20) [findMsg, Option.isSome, Option.isSome]
theorem sumBytes_findMsg_le (k : Nat) (l : List MsgEntry) (e : MsgEntry) (h : findMsg k l = some e) : (e.size) ≤ sumBytes l := by
  induction l <;> first | grind [findMsg, sumBytes] | grind (splits := 20) [findMsg, sumBytes, Option.isSome]
theorem sumBytes_append (l m : List MsgEntry) : sumBytes (l ++ m) = sumBytes l + sumBytes m := by
  induction l <;> first | grind [sumBytes] | grind (splits := 20) [sumBytes, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findMsg_gs (mid : Nat) (l : List MsgEntry) (x : MsgEntry) (h : findMsg mid l = some x) : x ∈ l ∧ (x.mid == mid) := by
  induction l <;> first | grind [findMsg] | grind (splits := 20) [findMsg, Option.isSome]
theorem findMsg_gn (mid : Nat) (l : List MsgEntry) (h : findMsg mid l = none) : ∀ x ∈ l, ¬(x.mid == mid) := by
  induction l <;> first | grind [findMsg] | grind (splits := 20) [findMsg, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem sumBytes_app_add  (l m : List MsgEntry) : sumBytes  (l ++ m) = sumBytes  l + sumBytes  m := by
  induction l <;> first | grind [sumBytes] | grind (splits := 20) [sumBytes, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_mid_ap_id (a : MsgEntry) (l : List MsgEntry) (h : NoDupNat (l.map (·.mid))) (h2 : ∀ x ∈ l, x.mid ≠ a.mid) : NoDupNat ((l ++ [a]).map (·.mid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem sumBytes_findMsg_fle  (k0 : Nat) (l0 : List MsgEntry) (e0 : MsgEntry) (h : findMsg k0 l0 = some e0) : e0.size ≤ sumBytes l0 := by
  induction l0 with
  | nil => simp [findMsg] at h
  | cons a0 t0 ih =>
    simp only [findMsg] at h; split at h
    · cases h; simp only [sumBytes]; omega
    · have := ih h; simp only [sumBytes]; omega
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
theorem NoDupNat_MsgEntry_mid_uq_hh (l : List MsgEntry) (hn : NoDupNat (l.map (·.mid))) (x y : MsgEntry) (hx : x ∈ l) (hy : y ∈ l) (e : x.mid = y.mid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_MsgEntry_mid_ax_hh (l : List MsgEntry) (a : MsgEntry) (hn : NoDupNat (l.map (·.mid))) (h : ∀ y ∈ l, y.mid ≠ a.mid) : NoDupNat ((l ++ [a]).map (·.mid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem popFirstPred_xs_hh (p0 : MsgEntry → Bool) (l : List MsgEntry) (x : MsgEntry) (r : List MsgEntry) (h : (popFirstPred p0 l) = some (x, r)) : ∃ a b, l = a ++ x :: b ∧ r = a ++ b ∧ (p0 x) := by
  induction l generalizing r with
  | nil => simp [popFirstPred] at h
  | cons a0 t ih =>
    simp only [popFirstPred] at h ⊢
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
theorem popFirstPred_xl (p0 : MsgEntry → Bool) (l : List MsgEntry) (x : MsgEntry) (r : List MsgEntry) (h : (popFirstPred p0 l) = some (x, r)) : r.length + 1 = l.length := by
  obtain ⟨a, b, h1, h2, h3⟩ := popFirstPred_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem popFirstPred_xm (p0 : MsgEntry → Bool) (l : List MsgEntry) (x : MsgEntry) (r : List MsgEntry) (h : (popFirstPred p0 l) = some (x, r)) : x ∈ l ∧ (p0 x) := by
  obtain ⟨a, b, h1, h2, h3⟩ := popFirstPred_xs_hh (h := h)
  exact ⟨by rw [h1]; simp, h3⟩
theorem popFirstPred_xu (p0 : MsgEntry → Bool) (l : List MsgEntry) (x : MsgEntry) (r : List MsgEntry) (h : (popFirstPred p0 l) = some (x, r)) (y : MsgEntry) (hy : y ∈ r) : y ∈ l := by
  obtain ⟨a, b, h1, h2, h3⟩ := popFirstPred_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem popFirstPred_xv (p0 : MsgEntry → Bool) (l : List MsgEntry) (x : MsgEntry) (r : List MsgEntry) (h : (popFirstPred p0 l) = some (x, r)) (y : MsgEntry) (hy : y ∈ l) (hc : ¬ (p0 y)) : y ∈ r := by
  obtain ⟨a, b, h1, h2, h3⟩ := popFirstPred_xs_hh (h := h)
  rw [h1] at hy; rw [h2]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g | g
  · exact Or.inl g
  · subst g; exact absurd h3 hc
  · exact Or.inr g
theorem sumBytes_xa_hh  (l m : List MsgEntry) : sumBytes  (l ++ m) = sumBytes  l + sumBytes  m := by
  induction l with
  | nil => simp [sumBytes]
  | cons a0 t ih => simp only [List.cons_append, sumBytes, ih]; omega
theorem sumBytes_popFirstPred_xt_hh  (p0 : MsgEntry → Bool) (l : List MsgEntry) (x : MsgEntry) (r : List MsgEntry) (h : (popFirstPred p0 l) = some (x, r)) : sumBytes  r + sumBytes  [x] = sumBytes  l := by
  obtain ⟨a, b, h1, h2, h3⟩ := popFirstPred_xs_hh (h := h)
  rw [h2, h1, sumBytes_xa_hh, sumBytes_xa_hh, show x :: b = [x] ++ b from rfl, sumBytes_xa_hh]; omega
grind_pattern sumBytes_popFirstPred_xt_hh => sumBytes  r, popFirstPred p0 l, some (x, r)
theorem popFirstPred_mid_xn_hh (p0 : MsgEntry → Bool) (l : List MsgEntry) (x : MsgEntry) (r : List MsgEntry) (h : (popFirstPred p0 l) = some (x, r)) (hn : (l.map (·.mid)).Nodup) : (r.map (·.mid)).Nodup := by
  obtain ⟨a, b, h1, h2, h3⟩ := popFirstPred_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem NoDupNat_popFirstPred_mid_xp (p0 : MsgEntry → Bool) (l : List MsgEntry) (x : MsgEntry) (r : List MsgEntry) (h : (popFirstPred p0 l) = some (x, r)) (hn : NoDupNat (l.map (·.mid))) : NoDupNat (r.map (·.mid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; exact popFirstPred_mid_xn_hh (h := h) (hn := hn)
theorem findMsg_pk_hh (mid0 : Nat) (l : List MsgEntry) (e : MsgEntry) (h : findMsg mid0 l = some e) : e ∈ l ∧ (e.mid == mid0) := by
  induction l generalizing e with
  | nil => simp [findMsg] at h
  | cons a0 t ih => first | grind [findMsg] | (simp only [findMsg] at h; (repeat' split at h) <;> grind)
grind_pattern findMsg_pk_hh => findMsg mid0 l, some e
theorem findMsg_pk (mid0 : Nat) (l : List MsgEntry) (e : MsgEntry) (h : findMsg mid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findMsg] at h
  | cons a0 t ih => first | grind [findMsg] | (simp only [findMsg] at h; (repeat' split at h) <;> grind)
theorem sumBytes_ml_hh  (l : List MsgEntry) (e : MsgEntry) (h : e ∈ l) : sumBytes  [e] ≤ sumBytes  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumBytes]; omega
                    · have := ih g; simp only [sumBytes] at *; omega
grind_pattern sumBytes_ml_hh => sumBytes  l, e ∈ l
--auto
--inv V2
def V2 (s : MsgState) : Prop := ValidMsg s ∧ s.qbytesUsed + s.rcvdBytesTotal ≤ s.sentBytesTotal
theorem v2 (s : MsgState) (h : V2 s) : ValidMsg s := h.1
theorem nn (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp only [NoDupNat, List.nodup_cons, ih]
theorem fnn (k : Nat) (l : List MsgEntry) (h : findMsg k l = none) : k ∉ l.map (fun m => m.mid) := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [findMsg] at h; split at h
                   · cases h
                   · rename_i c; simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨fun e => c (by simp [e]), ih h⟩
theorem pf (p : MsgEntry → Bool) (l : List MsgEntry) : ∀ m q, popFirstPred p l = some (m, q) → l.Perm (m :: q) ∧ p m = true := by
  induction l with
  | nil => intro m q h; simp [popFirstPred] at h
  | cons a t ih =>
    intro m q h; simp only [popFirstPred] at h; split at h
    · rename_i c; cases h; exact ⟨List.Perm.refl _, c⟩
    · split at h
      · cases h
      · rename_i e; cases h; have i := ih _ _ e; exact ⟨(i.1.cons a).trans (List.Perm.swap _ _ _), i.2⟩
theorem ml (k : Nat) (l : List MsgEntry) : (∀ b, minLeType k l = some b → b ≤ k ∧ ∀ x ∈ l, x.mtype ≤ k → b ≤ x.mtype) ∧ (minLeType k l = none → ∀ x ∈ l, ¬ x.mtype ≤ k) := by
  induction l with
  | nil => simp [minLeType]
  | cons a t ih =>
    simp only [minLeType]; by_cases c : a.mtype ≤ k
    · simp only [c, if_true]; cases e : minLeType k t with
      | none => refine ⟨fun b hb => ?_, fun g => by cases g⟩; cases hb; refine ⟨c, fun x hx y => ?_⟩; rcases List.mem_cons.1 hx with g | g
                · rw [g]; exact Nat.le_refl _
                · exact absurd y (ih.2 e x g)
      | some z => have i := ih.1 _ e; refine ⟨fun b hb => ?_, fun g => by cases g⟩; cases hb; refine ⟨by omega, fun x hx y => ?_⟩; rcases List.mem_cons.1 hx with g | g
                  · rw [g]; omega
                  · have := i.2 x g y; omega
    · simp only [c, if_false]; refine ⟨fun b hb => ?_, fun g x hx => ?_⟩
      · have i := ih.1 _ hb; refine ⟨i.1, fun x hx y => ?_⟩; rcases List.mem_cons.1 hx with g | g
        · rw [g] at y; exact absurd y c
        · exact i.2 x g y
      · rcases List.mem_cons.1 hx with q | q
        · rw [q]; exact c
        · exact ih.2 g x q
theorem lm (k : Nat) (l : List MsgEntry) (m : MsgEntry) (q : List MsgEntry) (h : selectMsg (.leMin k) l = some (m, q)) : l.Perm (m :: q) ∧ m.mtype ≤ k ∧ ∀ x ∈ l, x.mtype ≤ k → m.mtype ≤ x.mtype := by
  simp only [selectMsg] at h; split at h
  · cases h
  · rename_i e; have i := pf _ _ _ _ h; have j := (ml _ _).1 _ e; have z := i.2; simp at z; rw [z]; exact ⟨i.1, j⟩
theorem sl (d : RcvMode) (l : List MsgEntry) (m : MsgEntry) (q : List MsgEntry) (h : selectMsg d l = some (m, q)) : l.Perm (m :: q) := by
  cases d with
  | any => simp only [selectMsg] at h; split at h
           · cases h
           · cases h; exact List.Perm.refl _
  | exact t => exact (pf _ _ _ _ h).1
  | except t => exact (pf _ _ _ _ h).1
  | leMin b => exact (lm _ _ _ _ h).1
theorem sp (l m : List MsgEntry) (h : l.Perm m) : sumBytes l = sumBytes m := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sumBytes, ih]
  | swap => simp only [sumBytes]; omega
  | trans _ _ a b => exact a.trans b
theorem sba (l : List MsgEntry) (m : MsgEntry) : sumBytes (l ++ [m]) = sumBytes l + m.size := by rw [sp _ _ (List.perm_append_comm (l₁ := l) (l₂ := [m]))]; exact Nat.add_comm _ _
theorem step_ok (s : MsgState) (op : MsgOp) (h : V2 s) : V2 (stepMsg s op) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ := h; cases op with
  | msgsnd i t z =>
    simp only [stepMsg]; split
    · exact ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩
    · rename_i c; simp at c; obtain ⟨⟨c1, c2⟩, c3⟩ := c
      refine ⟨⟨?_, ?_, ?_, c3, ?_, ?_⟩, ?_⟩ <;> dsimp only
      · rw [nn] at h1 ⊢; rw [List.map_append]; exact (List.perm_append_comm (l₁ := s.queue.map (fun m => m.mid)) (l₂ := [i])).nodup_iff.2 (by rw [List.singleton_append, List.nodup_cons]; exact ⟨fnn _ _ c2, h1⟩)
      · intro m hm; rcases List.mem_append.1 hm with g | g
        · exact h2 m g
        · rw [List.mem_singleton.1 g]; dsimp only; omega
      · rw [sba, h3]
      · rw [List.length_append, List.length_singleton]; omega
      · omega
      · omega
  | msgrcv d b n =>
    simp only [stepMsg]; split
    · exact ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩
    · rename_i m q e; split
      · exact ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩
      · have p := sl _ _ _ _ e; have p1 := sp _ _ p; have p2 := p.length_eq; simp only [sumBytes] at p1; rw [List.length_cons] at p2
        have z : min m.size b ≤ m.size := Nat.min_le_left _ _
        refine ⟨⟨?_, fun x hx => h2 x (p.mem_iff.2 (List.mem_cons_of_mem _ hx)), ?_, ?_, ?_, ?_⟩, ?_⟩ <;> dsimp only
        · rw [nn] at h1 ⊢; exact (List.nodup_cons.1 ((p.map (fun m => m.mid)).nodup_iff.1 h1)).2
        · omega
        · omega
        · omega
        · omega
        · omega
--nohint V2
--nohint v2
--nohint nn
--nohint fnn
--nohint pf
--nohint ml
--nohint lm
--nohint sl
--nohint sp
--nohint sba
theorem rq (ops : List MsgOp) : ∀ s, V2 s → V2 (runMsg s ops) := by
  induction ops with
  | nil => exact fun s h => h
  | cons a t ih => exact fun s h => ih _ (step_ok s a h)
theorem rv (c : Nat) (ops : List MsgOp) : ValidMsg (runMsg (initMsg c) ops) := (rq ops (initMsg c) ⟨⟨trivial, fun m hm => (by cases hm), rfl, Nat.zero_le _, rfl, Nat.le_refl _⟩, Nat.le_refl _⟩).1



theorem run_ok (ops : List MsgOp) : ∀ s, V2 s → V2 (runMsg s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) : V2 (initMsg cap) := by
  first | (simp [V2, initMsg, NoDupNat, findMsg, sumBytes, popFirstPred, minLeType, selectMsg, ValidMsg, findMsg_mem, findMsg_none, findMsg_isNone, sumBytes_findMsg_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findMsg_gs, findMsg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_mid_ap_id, sumBytes_findMsg_fle, popFirstPred_xl, popFirstPred_xm, popFirstPred_xu, popFirstPred_xv, NoDupNat_popFirstPred_mid_xp, findMsg_pk, rq, rv]; done) | grind [V2, initMsg, NoDupNat, findMsg, sumBytes, popFirstPred, minLeType, selectMsg, ValidMsg, findMsg_mem, findMsg_none, findMsg_isNone, sumBytes_findMsg_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findMsg_gs, findMsg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_mid_ap_id, sumBytes_findMsg_fle, popFirstPred_xl, popFirstPred_xm, popFirstPred_xu, popFirstPred_xv, NoDupNat_popFirstPred_mid_xp, findMsg_pk, rq, rv] | (simp [V2, initMsg, NoDupNat, findMsg, sumBytes, popFirstPred, minLeType, selectMsg, ValidMsg, findMsg_mem, findMsg_none, findMsg_isNone, sumBytes_findMsg_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findMsg_gs, findMsg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_mid_ap_id, sumBytes_findMsg_fle, popFirstPred_xl, popFirstPred_xm, popFirstPred_xu, popFirstPred_xv, NoDupNat_popFirstPred_mid_xp, findMsg_pk, rq, rv]; omega)
theorem reach_ok (cap : Nat) (ops : List MsgOp) : V2 (runMsg (initMsg cap) ops) := run_ok ops _ (init_ok cap)
grind_pattern reach_ok => runMsg (initMsg cap) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact (rv _ _).1
  · exact (rv _ _).2.1 _ (by assumption)
  · exact (rv _ _).2.2.1
  · exact (rv _ _).2.2.2.1
  · exact (rv _ _).2.2.2.2.1
  · exact (rv _ _).2.2.2.2.2
  · grind [V2, stepMsg, NoDupNat, findMsg, sumBytes, popFirstPred, minLeType, selectMsg, ValidMsg, findMsg_mem, findMsg_none, findMsg_isNone, sumBytes_findMsg_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findMsg_gs, findMsg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_mid_ap_id, sumBytes_findMsg_fle, popFirstPred_xl, popFirstPred_xm, popFirstPred_xu, popFirstPred_xv, NoDupNat_popFirstPred_mid_xp, findMsg_pk, rq, rv]
  · exact (lm _ _ _ _ (by assumption)).2.1
  · exact (lm _ _ _ _ (by assumption)).2.2 _ (by assumption) (by assumption)
  · (simp_all [NoDupNat, findMsg, sumBytes, popFirstPred, minLeType, selectMsg, initMsg, stepMsg, runMsg, ValidMsg, msgWitnessTrace, findMsg_mem, findMsg_none, findMsg_isNone, sumBytes_findMsg_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findMsg_gs, findMsg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_mid_ap_id, sumBytes_findMsg_fle, popFirstPred_xl, popFirstPred_xm, popFirstPred_xu, popFirstPred_xv, NoDupNat_popFirstPred_mid_xp, findMsg_pk, rq, rv]; done)
  · (simp_all [NoDupNat, findMsg, sumBytes, popFirstPred, minLeType, selectMsg, initMsg, stepMsg, runMsg, ValidMsg, msgWitnessTrace, findMsg_mem, findMsg_none, findMsg_isNone, sumBytes_findMsg_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findMsg_gs, findMsg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_mid_ap_id, sumBytes_findMsg_fle, popFirstPred_xl, popFirstPred_xm, popFirstPred_xu, popFirstPred_xv, NoDupNat_popFirstPred_mid_xp, findMsg_pk, rq, rv]; done)
  · (simp_all [NoDupNat, findMsg, sumBytes, popFirstPred, minLeType, selectMsg, initMsg, stepMsg, runMsg, ValidMsg, msgWitnessTrace, findMsg_mem, findMsg_none, findMsg_isNone, sumBytes_findMsg_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findMsg_gs, findMsg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_mid_ap_id, sumBytes_findMsg_fle, popFirstPred_xl, popFirstPred_xm, popFirstPred_xu, popFirstPred_xv, NoDupNat_popFirstPred_mid_xp, findMsg_pk, rq, rv]; done)
  · (simp_all [NoDupNat, findMsg, sumBytes, popFirstPred, minLeType, selectMsg, initMsg, stepMsg, runMsg, ValidMsg, msgWitnessTrace, findMsg_mem, findMsg_none, findMsg_isNone, sumBytes_findMsg_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findMsg_gs, findMsg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_mid_ap_id, sumBytes_findMsg_fle, popFirstPred_xl, popFirstPred_xm, popFirstPred_xu, popFirstPred_xv, NoDupNat_popFirstPred_mid_xp, findMsg_pk, rq, rv]; done)
  · (simp_all [NoDupNat, findMsg, sumBytes, popFirstPred, minLeType, selectMsg, initMsg, stepMsg, runMsg, ValidMsg, msgWitnessTrace, findMsg_mem, findMsg_none, findMsg_isNone, sumBytes_findMsg_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findMsg_gs, findMsg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_mid_ap_id, sumBytes_findMsg_fle, popFirstPred_xl, popFirstPred_xm, popFirstPred_xu, popFirstPred_xv, NoDupNat_popFirstPred_mid_xp, findMsg_pk, rq, rv]; done)
  · (simp_all [NoDupNat, findMsg, sumBytes, popFirstPred, minLeType, selectMsg, initMsg, stepMsg, runMsg, ValidMsg, msgWitnessTrace, findMsg_mem, findMsg_none, findMsg_isNone, sumBytes_findMsg_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findMsg_gs, findMsg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_mid_ap_id, sumBytes_findMsg_fle, popFirstPred_xl, popFirstPred_xm, popFirstPred_xu, popFirstPred_xv, NoDupNat_popFirstPred_mid_xp, findMsg_pk, rq, rv]; done)
  · (simp_all [NoDupNat, findMsg, sumBytes, popFirstPred, minLeType, selectMsg, initMsg, stepMsg, runMsg, ValidMsg, msgWitnessTrace, findMsg_mem, findMsg_none, findMsg_isNone, sumBytes_findMsg_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findMsg_gs, findMsg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_mid_ap_id, sumBytes_findMsg_fle, popFirstPred_xl, popFirstPred_xm, popFirstPred_xu, popFirstPred_xv, NoDupNat_popFirstPred_mid_xp, findMsg_pk, rq, rv]; done)
  · (simp_all [NoDupNat, findMsg, sumBytes, popFirstPred, minLeType, selectMsg, initMsg, stepMsg, runMsg, ValidMsg, msgWitnessTrace, findMsg_mem, findMsg_none, findMsg_isNone, sumBytes_findMsg_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findMsg_gs, findMsg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_mid_ap_id, sumBytes_findMsg_fle, popFirstPred_xl, popFirstPred_xm, popFirstPred_xu, popFirstPred_xv, NoDupNat_popFirstPred_mid_xp, findMsg_pk, rq, rv]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsg]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findMsg, sumBytes, popFirstPred, minLeType, selectMsg, ValidMsg, findMsg_mem, findMsg_none, findMsg_isNone, sumBytes_findMsg_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findMsg_gs, findMsg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_mid_ap_id, sumBytes_findMsg_fle, popFirstPred_xl, popFirstPred_xm, popFirstPred_xu, popFirstPred_xv, NoDupNat_popFirstPred_mid_xp, findMsg_pk, rq, rv])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsg]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findMsg, sumBytes, popFirstPred, minLeType, selectMsg, ValidMsg, findMsg_mem, findMsg_none, findMsg_isNone, sumBytes_findMsg_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findMsg_gs, findMsg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_mid_ap_id, sumBytes_findMsg_fle, popFirstPred_xl, popFirstPred_xm, popFirstPred_xu, popFirstPred_xv, NoDupNat_popFirstPred_mid_xp, findMsg_pk, rq, rv]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsg]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findMsg, sumBytes, popFirstPred, minLeType, selectMsg, ValidMsg, findMsg_mem, findMsg_none, findMsg_isNone, sumBytes_findMsg_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findMsg_gs, findMsg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_mid_ap_id, sumBytes_findMsg_fle, popFirstPred_xl, popFirstPred_xm, popFirstPred_xu, popFirstPred_xv, NoDupNat_popFirstPred_mid_xp, findMsg_pk, rq, rv])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsg]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findMsg, sumBytes, popFirstPred, minLeType, selectMsg, ValidMsg, findMsg_mem, findMsg_none, findMsg_isNone, sumBytes_findMsg_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findMsg_gs, findMsg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_mid_ap_id, sumBytes_findMsg_fle, popFirstPred_xl, popFirstPred_xm, popFirstPred_xu, popFirstPred_xv, NoDupNat_popFirstPred_mid_xp, findMsg_pk, rq, rv]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsg]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findMsg, sumBytes, popFirstPred, minLeType, selectMsg, ValidMsg, findMsg_mem, findMsg_none, findMsg_isNone, sumBytes_findMsg_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findMsg_gs, findMsg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_mid_ap_id, sumBytes_findMsg_fle, popFirstPred_xl, popFirstPred_xm, popFirstPred_xu, popFirstPred_xv, NoDupNat_popFirstPred_mid_xp, findMsg_pk, rq, rv])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsg]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findMsg, sumBytes, popFirstPred, minLeType, selectMsg, ValidMsg, findMsg_mem, findMsg_none, findMsg_isNone, sumBytes_findMsg_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findMsg_gs, findMsg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_mid_ap_id, sumBytes_findMsg_fle, popFirstPred_xl, popFirstPred_xm, popFirstPred_xu, popFirstPred_xv, NoDupNat_popFirstPred_mid_xp, findMsg_pk, rq, rv]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsg]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findMsg, sumBytes, popFirstPred, minLeType, selectMsg, ValidMsg, findMsg_mem, findMsg_none, findMsg_isNone, sumBytes_findMsg_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findMsg_gs, findMsg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_mid_ap_id, sumBytes_findMsg_fle, popFirstPred_xl, popFirstPred_xm, popFirstPred_xu, popFirstPred_xv, NoDupNat_popFirstPred_mid_xp, findMsg_pk, rq, rv])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsg]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findMsg, sumBytes, popFirstPred, minLeType, selectMsg, ValidMsg, findMsg_mem, findMsg_none, findMsg_isNone, sumBytes_findMsg_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findMsg_gs, findMsg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_mid_ap_id, sumBytes_findMsg_fle, popFirstPred_xl, popFirstPred_xm, popFirstPred_xu, popFirstPred_xv, NoDupNat_popFirstPred_mid_xp, findMsg_pk, rq, rv]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
