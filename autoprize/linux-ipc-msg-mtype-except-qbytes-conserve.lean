/-
  AutoPrize (autoprize.org), problem linux-ipc-msg-mtype-except-qbytes-conserve
  Accepted 2026-12-31, proof id 60032, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumBytes_append (l m : List SysVMsg) : sumBytes (l ++ m) = sumBytes l + sumBytes m := by
  induction l <;> first | grind [sumBytes] | grind (splits := 20) [sumBytes, Option.isSome]
theorem sumBytes_app_add  (l m : List SysVMsg) : sumBytes  (l ++ m) = sumBytes  l + sumBytes  m := by
  induction l <;> first | grind [sumBytes] | grind (splits := 20) [sumBytes, Option.isSome]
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
theorem removeFirstPred_xs_hh (p0 : SysVMsg → Bool) (l : List SysVMsg) (x : SysVMsg) (r : List SysVMsg) (h : (removeFirstPred p0 l) = some (x, r)) : ∃ a b, l = a ++ x :: b ∧ r = a ++ b ∧ (p0 x) := by
  induction l generalizing r with
  | nil => simp [removeFirstPred] at h
  | cons a0 t ih =>
    simp only [removeFirstPred] at h ⊢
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
theorem removeFirstPred_xl (p0 : SysVMsg → Bool) (l : List SysVMsg) (x : SysVMsg) (r : List SysVMsg) (h : (removeFirstPred p0 l) = some (x, r)) : r.length + 1 = l.length := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeFirstPred_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem removeFirstPred_xm (p0 : SysVMsg → Bool) (l : List SysVMsg) (x : SysVMsg) (r : List SysVMsg) (h : (removeFirstPred p0 l) = some (x, r)) : x ∈ l ∧ (p0 x) := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeFirstPred_xs_hh (h := h)
  exact ⟨by rw [h1]; simp, h3⟩
theorem removeFirstPred_xu (p0 : SysVMsg → Bool) (l : List SysVMsg) (x : SysVMsg) (r : List SysVMsg) (h : (removeFirstPred p0 l) = some (x, r)) (y : SysVMsg) (hy : y ∈ r) : y ∈ l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeFirstPred_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem removeFirstPred_xv (p0 : SysVMsg → Bool) (l : List SysVMsg) (x : SysVMsg) (r : List SysVMsg) (h : (removeFirstPred p0 l) = some (x, r)) (y : SysVMsg) (hy : y ∈ l) (hc : ¬ (p0 y)) : y ∈ r := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeFirstPred_xs_hh (h := h)
  rw [h1] at hy; rw [h2]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g | g
  · exact Or.inl g
  · subst g; exact absurd h3 hc
  · exact Or.inr g
theorem sumBytes_xa_hh  (l m : List SysVMsg) : sumBytes  (l ++ m) = sumBytes  l + sumBytes  m := by
  induction l with
  | nil => simp [sumBytes]
  | cons a0 t ih => simp only [List.cons_append, sumBytes, ih]; omega
theorem sumBytes_removeFirstPred_xt_hh  (p0 : SysVMsg → Bool) (l : List SysVMsg) (x : SysVMsg) (r : List SysVMsg) (h : (removeFirstPred p0 l) = some (x, r)) : sumBytes  r + sumBytes  [x] = sumBytes  l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeFirstPred_xs_hh (h := h)
  rw [h2, h1, sumBytes_xa_hh, sumBytes_xa_hh, show x :: b = [x] ++ b from rfl, sumBytes_xa_hh]; omega
grind_pattern sumBytes_removeFirstPred_xt_hh => sumBytes  r, removeFirstPred p0 l, some (x, r)
theorem findLeqMin_pk_hh (bound0 : Nat) (l : List SysVMsg) (e : SysVMsg) (h : findLeqMin bound0 l = some e) : e ∈ l ∧ (True) := by
  induction l generalizing e with
  | nil => simp [findLeqMin] at h
  | cons a0 t ih => first | grind [findLeqMin] | (simp only [findLeqMin] at h; (repeat' split at h) <;> grind)
grind_pattern findLeqMin_pk_hh => findLeqMin bound0 l, some e
theorem findLeqMin_pk (bound0 : Nat) (l : List SysVMsg) (e : SysVMsg) (h : findLeqMin bound0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findLeqMin] at h
  | cons a0 t ih => first | grind [findLeqMin] | (simp only [findLeqMin] at h; (repeat' split at h) <;> grind)
theorem sumBytes_ml_hh  (l : List SysVMsg) (e : SysVMsg) (h : e ∈ l) : sumBytes  [e] ≤ sumBytes  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumBytes]; omega
                    · have := ih g; simp only [sumBytes] at *; omega
grind_pattern sumBytes_ml_hh => sumBytes  l, e ∈ l
theorem findLeqMin_bz_hh (bound0 : Nat) (l : List SysVMsg) : (findLeqMin bound0 l = none → ∀ x1 ∈ l, ¬ (x1.mtype ≤ bound0)) ∧ ∀ b1, findLeqMin bound0 l = some b1 → (∃ x1 ∈ l, (x1.mtype ≤ bound0) ∧ b1 = x1) ∧ ∀ x1 ∈ l, (x1.mtype ≤ bound0) → b1.mtype ≤ x1.mtype := by
  induction l with
  | nil => simp [findLeqMin]
  | cons a t ih => simp only [findLeqMin]; constructor <;> grind
theorem findLeqMin_be (bound0 : Nat) (l : List SysVMsg) (b1 : SysVMsg) (h : findLeqMin bound0 l = some b1) : ∃ x1 ∈ l, (x1.mtype ≤ bound0) ∧ b1 = x1 := ((findLeqMin_bz_hh bound0 l).2 b1 h).1
theorem findLeqMin_bl (bound0 : Nat) (l : List SysVMsg) (b1 : SysVMsg) (h : findLeqMin bound0 l = some b1) (x1 : SysVMsg) (h1 : x1 ∈ l) (h2 : x1.mtype ≤ bound0) : b1.mtype ≤ x1.mtype := ((findLeqMin_bz_hh bound0 l).2 b1 h).2 x1 h1 h2
theorem dequeueMsg_xs_hh (mode0 : RecvMode) (q0 : List SysVMsg) (x : SysVMsg) (r : List SysVMsg) (h : dequeueMsg mode0 q0 = some (x, r)) : ∃ a b, q0 = a ++ x :: b ∧ r = a ++ b := by
  simp only [dequeueMsg] at h; (repeat' split at h) <;> first | (cases h; done) | (obtain ⟨a, b, h1, h2, _⟩ := removeFirstPred_xs_hh (h := h); exact ⟨a, b, h1, h2⟩)
theorem dequeueMsg_xl (mode0 : RecvMode) (q0 : List SysVMsg) (x : SysVMsg) (r : List SysVMsg) (h : dequeueMsg mode0 q0 = some (x, r)) : r.length + 1 = q0.length := by
  obtain ⟨a, b, h1, h2⟩ := dequeueMsg_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem dequeueMsg_xm (mode0 : RecvMode) (q0 : List SysVMsg) (x : SysVMsg) (r : List SysVMsg) (h : dequeueMsg mode0 q0 = some (x, r)) : x ∈ q0 := by
  obtain ⟨a, b, h1, h2⟩ := dequeueMsg_xs_hh (h := h)
  rw [h1]; simp
theorem dequeueMsg_xu (mode0 : RecvMode) (q0 : List SysVMsg) (x : SysVMsg) (r : List SysVMsg) (h : dequeueMsg mode0 q0 = some (x, r)) (y : SysVMsg) (hy : y ∈ r) : y ∈ q0 := by
  obtain ⟨a, b, h1, h2⟩ := dequeueMsg_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem sumBytes_dequeueMsg_xt_hh  (mode0 : RecvMode) (q0 : List SysVMsg) (x : SysVMsg) (r : List SysVMsg) (h : dequeueMsg mode0 q0 = some (x, r)) : sumBytes  r + sumBytes  [x] = sumBytes  q0 := by
  obtain ⟨a, b, h1, h2⟩ := dequeueMsg_xs_hh (h := h)
  rw [h2, h1, sumBytes_xa_hh, sumBytes_xa_hh, show x :: b = [x] ++ b from rfl, sumBytes_xa_hh]; omega
grind_pattern sumBytes_dequeueMsg_xt_hh => sumBytes  r, dequeueMsg mode0 q0, some (x, r)
--auto
theorem rp (p : SysVMsg → Bool) (l r : List SysVMsg) (m : SysVMsg) (h : removeFirstPred p l = some (m, r)) : p m = true := by
  induction l generalizing r with
  | nil => simp [removeFirstPred] at h
  | cons a t ih => simp only [removeFirstPred] at h; split at h
                   · rename_i c; cases h; exact c
                   · split at h
                     · cases h
                     · rename_i e; cases h; exact ih _ e
theorem lm (b : Nat) (l : List SysVMsg) : (∀ c, findLeqMin b l = some c → ∀ m ∈ l, m.mtype ≤ b → c.mtype ≤ m.mtype) ∧ (findLeqMin b l = none → ∀ m ∈ l, ¬ m.mtype ≤ b) := by
  induction l with
  | nil => simp [findLeqMin]
  | cons a t ih =>
    cases e : findLeqMin b t with
    | none => simp only [findLeqMin, e]; have i := ih.2 e; constructor
              · intro c hc m hm hb; split at hc
                · cases hc; rcases List.mem_cons.1 hm with g | g
                  · rw [g]; exact Nat.le_refl _
                  · exact absurd hb (i m g)
                · cases hc
              · intro hc m hm hb; split at hc
                · cases hc
                · rename_i d; simp at d; rcases List.mem_cons.1 hm with g | g
                  · rw [g] at hb; omega
                  · exact i m g hb
    | some x => simp only [findLeqMin, e]; have i := ih.1 x e; constructor
                · intro c hc m hm hb; split at hc
                  · rename_i d; simp at d; cases hc; rcases List.mem_cons.1 hm with g | g
                    · rw [g]; exact Nat.le_refl _
                    · have := i m g hb; omega
                  · rename_i d; simp at d; cases hc; rcases List.mem_cons.1 hm with g | g
                    · rw [g] at hb ⊢; have := d hb; omega
                    · exact i m g hb
                · intro hc; split at hc <;> cases hc
theorem dx (q r : List SysVMsg) (k : Nat) (m : SysVMsg) (h : dequeueMsg (RecvMode.except k) q = some (m, r)) : m.mtype ≠ k := by
  simp only [dequeueMsg] at h; have := rp _ _ _ _ h; simpa using this
--nohint rp
--nohint lm
--nohint dx


set_option maxHeartbeats 0 in
theorem step_ok (s : MsgQState) (op : MsgOp) (h : ValidMsgQ s) : ValidMsgQ (stepMsgQ s op) := by
  simp only [ValidMsgQ] at h
  cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMsgQ]); (repeat' apply And.intro)))
  · omega
  · grind []
  · grind [sumBytes, sumBytes_append, sumBytes_app_add]
  · grind []
  · grind []
  · omega
  · omega
  · grind [findLeqMin, removeFirstPred, dequeueMsg, removeFirstPred_xl, removeFirstPred_xm, removeFirstPred_xu, removeFirstPred_xv, findLeqMin_pk, findLeqMin_be, findLeqMin_bl, dequeueMsg_xl, dequeueMsg_xm, dequeueMsg_xu]
  · grind [sumBytes, findLeqMin, removeFirstPred, dequeueMsg, sumBytes_append, sumBytes_app_add, removeFirstPred_xl, removeFirstPred_xm, removeFirstPred_xu, removeFirstPred_xv, findLeqMin_pk, findLeqMin_be, findLeqMin_bl, dequeueMsg_xl, dequeueMsg_xm, dequeueMsg_xu]
  · omega
  · grind [findLeqMin, removeFirstPred, dequeueMsg, removeFirstPred_xl, removeFirstPred_xm, removeFirstPred_xu, removeFirstPred_xv, findLeqMin_pk, findLeqMin_be, findLeqMin_bl, dequeueMsg_xl, dequeueMsg_xm, dequeueMsg_xu]
  · grind [findLeqMin, removeFirstPred, dequeueMsg, sumBytes, removeFirstPred_xl, removeFirstPred_xm, removeFirstPred_xu, removeFirstPred_xv, findLeqMin_pk, findLeqMin_be, findLeqMin_bl, dequeueMsg_xl, dequeueMsg_xm, dequeueMsg_xu]
theorem run_ok (ops : List MsgOp) : ∀ s, ValidMsgQ s → ValidMsgQ (runMsgQ s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidMsgQ (initMsgQ ) := by
  first | (simp [ValidMsgQ, initMsgQ, sumBytes, findLeqMin, removeFirstPred, dequeueMsg, sumBytes_append, sumBytes_app_add, removeFirstPred_xl, removeFirstPred_xm, removeFirstPred_xu, removeFirstPred_xv, findLeqMin_pk, findLeqMin_be, findLeqMin_bl, dequeueMsg_xl, dequeueMsg_xm, dequeueMsg_xu]; done) | grind [ValidMsgQ, initMsgQ, sumBytes, findLeqMin, removeFirstPred, dequeueMsg, sumBytes_append, sumBytes_app_add, removeFirstPred_xl, removeFirstPred_xm, removeFirstPred_xu, removeFirstPred_xv, findLeqMin_pk, findLeqMin_be, findLeqMin_bl, dequeueMsg_xl, dequeueMsg_xm, dequeueMsg_xu] | (simp [ValidMsgQ, initMsgQ, sumBytes, findLeqMin, removeFirstPred, dequeueMsg, sumBytes_append, sumBytes_app_add, removeFirstPred_xl, removeFirstPred_xm, removeFirstPred_xu, removeFirstPred_xv, findLeqMin_pk, findLeqMin_be, findLeqMin_bl, dequeueMsg_xl, dequeueMsg_xm, dequeueMsg_xu]; omega)
theorem reach_ok  (ops : List MsgOp) : ValidMsgQ (runMsgQ (initMsgQ ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runMsgQ (initMsgQ ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMsgQ, initMsgQ, sumBytes, findLeqMin, removeFirstPred, dequeueMsg, sumBytes_append, sumBytes_app_add, removeFirstPred_xl, removeFirstPred_xm, removeFirstPred_xu, removeFirstPred_xv, findLeqMin_pk, findLeqMin_be, findLeqMin_bl, dequeueMsg_xl, dequeueMsg_xm, dequeueMsg_xu]; done) | grind [ValidMsgQ, initMsgQ, sumBytes, findLeqMin, removeFirstPred, dequeueMsg, sumBytes_append, sumBytes_app_add, removeFirstPred_xl, removeFirstPred_xm, removeFirstPred_xu, removeFirstPred_xv, findLeqMin_pk, findLeqMin_be, findLeqMin_bl, dequeueMsg_xl, dequeueMsg_xm, dequeueMsg_xu] | (simp [ValidMsgQ, initMsgQ, sumBytes, findLeqMin, removeFirstPred, dequeueMsg, sumBytes_append, sumBytes_app_add, removeFirstPred_xl, removeFirstPred_xm, removeFirstPred_xu, removeFirstPred_xv, findLeqMin_pk, findLeqMin_be, findLeqMin_bl, dequeueMsg_xl, dequeueMsg_xm, dequeueMsg_xu]; omega))
  · grind [ValidMsgQ, stepMsgQ, sumBytes, findLeqMin, removeFirstPred, dequeueMsg, sumBytes_append, sumBytes_app_add, removeFirstPred_xl, removeFirstPred_xm, removeFirstPred_xu, removeFirstPred_xv, findLeqMin_pk, findLeqMin_be, findLeqMin_bl, dequeueMsg_xl, dequeueMsg_xm, dequeueMsg_xu]
  · grind [ValidMsgQ, stepMsgQ, sumBytes, findLeqMin, removeFirstPred, dequeueMsg, sumBytes_append, sumBytes_app_add, removeFirstPred_xl, removeFirstPred_xm, removeFirstPred_xu, removeFirstPred_xv, findLeqMin_pk, findLeqMin_be, findLeqMin_bl, dequeueMsg_xl, dequeueMsg_xm, dequeueMsg_xu]
  · rename_i e m hm hb; exact (lm _ _).1 _ e m hm hb
  · grind [ValidMsgQ, stepMsgQ, sumBytes, findLeqMin, removeFirstPred, dequeueMsg, sumBytes_append, sumBytes_app_add, removeFirstPred_xl, removeFirstPred_xm, removeFirstPred_xu, removeFirstPred_xv, findLeqMin_pk, findLeqMin_be, findLeqMin_bl, dequeueMsg_xl, dequeueMsg_xm, dequeueMsg_xu]
  · grind [ValidMsgQ, stepMsgQ, sumBytes, findLeqMin, removeFirstPred, dequeueMsg, sumBytes_append, sumBytes_app_add, removeFirstPred_xl, removeFirstPred_xm, removeFirstPred_xu, removeFirstPred_xv, findLeqMin_pk, findLeqMin_be, findLeqMin_bl, dequeueMsg_xl, dequeueMsg_xm, dequeueMsg_xu]
  · grind [ValidMsgQ, stepMsgQ, sumBytes, findLeqMin, removeFirstPred, dequeueMsg, sumBytes_append, sumBytes_app_add, removeFirstPred_xl, removeFirstPred_xm, removeFirstPred_xu, removeFirstPred_xv, findLeqMin_pk, findLeqMin_be, findLeqMin_bl, dequeueMsg_xl, dequeueMsg_xm, dequeueMsg_xu]
  · grind [ValidMsgQ, stepMsgQ, sumBytes, findLeqMin, removeFirstPred, dequeueMsg, sumBytes_append, sumBytes_app_add, removeFirstPred_xl, removeFirstPred_xm, removeFirstPred_xu, removeFirstPred_xv, findLeqMin_pk, findLeqMin_be, findLeqMin_bl, dequeueMsg_xl, dequeueMsg_xm, dequeueMsg_xu]
  · rename_i e z; exact dx _ _ _ _ e z
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumBytes, findLeqMin, removeFirstPred, dequeueMsg, sumBytes_append, sumBytes_app_add, removeFirstPred_xl, removeFirstPred_xm, removeFirstPred_xu, removeFirstPred_xv, findLeqMin_pk, findLeqMin_be, findLeqMin_bl, dequeueMsg_xl, dequeueMsg_xm, dequeueMsg_xu])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | rfl | grind [sumBytes, findLeqMin, removeFirstPred, dequeueMsg, sumBytes_append, sumBytes_app_add, removeFirstPred_xl, removeFirstPred_xm, removeFirstPred_xu, removeFirstPred_xv, findLeqMin_pk, findLeqMin_be, findLeqMin_bl, dequeueMsg_xl, dequeueMsg_xm, dequeueMsg_xu]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumBytes, findLeqMin, removeFirstPred, dequeueMsg, sumBytes_append, sumBytes_app_add, removeFirstPred_xl, removeFirstPred_xm, removeFirstPred_xu, removeFirstPred_xv, findLeqMin_pk, findLeqMin_be, findLeqMin_bl, dequeueMsg_xl, dequeueMsg_xm, dequeueMsg_xu])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | rfl | grind [sumBytes, findLeqMin, removeFirstPred, dequeueMsg, sumBytes_append, sumBytes_app_add, removeFirstPred_xl, removeFirstPred_xm, removeFirstPred_xu, removeFirstPred_xv, findLeqMin_pk, findLeqMin_be, findLeqMin_bl, dequeueMsg_xl, dequeueMsg_xm, dequeueMsg_xu]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumBytes, findLeqMin, removeFirstPred, dequeueMsg, sumBytes_append, sumBytes_app_add, removeFirstPred_xl, removeFirstPred_xm, removeFirstPred_xu, removeFirstPred_xv, findLeqMin_pk, findLeqMin_be, findLeqMin_bl, dequeueMsg_xl, dequeueMsg_xm, dequeueMsg_xu])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | rfl | grind [sumBytes, findLeqMin, removeFirstPred, dequeueMsg, sumBytes_append, sumBytes_app_add, removeFirstPred_xl, removeFirstPred_xm, removeFirstPred_xu, removeFirstPred_xv, findLeqMin_pk, findLeqMin_be, findLeqMin_bl, dequeueMsg_xl, dequeueMsg_xm, dequeueMsg_xu]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumBytes, findLeqMin, removeFirstPred, dequeueMsg, sumBytes_append, sumBytes_app_add, removeFirstPred_xl, removeFirstPred_xm, removeFirstPred_xu, removeFirstPred_xv, findLeqMin_pk, findLeqMin_be, findLeqMin_bl, dequeueMsg_xl, dequeueMsg_xm, dequeueMsg_xu])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | rfl | grind [sumBytes, findLeqMin, removeFirstPred, dequeueMsg, sumBytes_append, sumBytes_app_add, removeFirstPred_xl, removeFirstPred_xm, removeFirstPred_xu, removeFirstPred_xv, findLeqMin_pk, findLeqMin_be, findLeqMin_bl, dequeueMsg_xl, dequeueMsg_xm, dequeueMsg_xu]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumBytes, findLeqMin, removeFirstPred, dequeueMsg, sumBytes_append, sumBytes_app_add, removeFirstPred_xl, removeFirstPred_xm, removeFirstPred_xu, removeFirstPred_xv, findLeqMin_pk, findLeqMin_be, findLeqMin_bl, dequeueMsg_xl, dequeueMsg_xm, dequeueMsg_xu])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | rfl | grind [sumBytes, findLeqMin, removeFirstPred, dequeueMsg, sumBytes_append, sumBytes_app_add, removeFirstPred_xl, removeFirstPred_xm, removeFirstPred_xu, removeFirstPred_xv, findLeqMin_pk, findLeqMin_be, findLeqMin_bl, dequeueMsg_xl, dequeueMsg_xm, dequeueMsg_xu]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumBytes, findLeqMin, removeFirstPred, dequeueMsg, sumBytes_append, sumBytes_app_add, removeFirstPred_xl, removeFirstPred_xm, removeFirstPred_xu, removeFirstPred_xv, findLeqMin_pk, findLeqMin_be, findLeqMin_bl, dequeueMsg_xl, dequeueMsg_xm, dequeueMsg_xu])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | rfl | grind [sumBytes, findLeqMin, removeFirstPred, dequeueMsg, sumBytes_append, sumBytes_app_add, removeFirstPred_xl, removeFirstPred_xm, removeFirstPred_xu, removeFirstPred_xv, findLeqMin_pk, findLeqMin_be, findLeqMin_bl, dequeueMsg_xl, dequeueMsg_xm, dequeueMsg_xu]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumBytes, findLeqMin, removeFirstPred, dequeueMsg, sumBytes_append, sumBytes_app_add, removeFirstPred_xl, removeFirstPred_xm, removeFirstPred_xu, removeFirstPred_xv, findLeqMin_pk, findLeqMin_be, findLeqMin_bl, dequeueMsg_xl, dequeueMsg_xm, dequeueMsg_xu])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | rfl | grind [sumBytes, findLeqMin, removeFirstPred, dequeueMsg, sumBytes_append, sumBytes_app_add, removeFirstPred_xl, removeFirstPred_xm, removeFirstPred_xu, removeFirstPred_xv, findLeqMin_pk, findLeqMin_be, findLeqMin_bl, dequeueMsg_xl, dequeueMsg_xm, dequeueMsg_xu]))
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
