/-
  AutoPrize (autoprize.org), problem linux-ipc-sysv-msg-typed-qbytes-quota
  Accepted 2026-12-31, proof id 60007, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem totalBytes_append (l m : List SysvMsg) : totalBytes (l ++ m) = totalBytes l + totalBytes m := by
  induction l <;> first | grind [totalBytes] | grind (splits := 20) [totalBytes, Option.isSome]
theorem totalBytes_app_add  (l m : List SysvMsg) : totalBytes  (l ++ m) = totalBytes  l + totalBytes  m := by
  induction l <;> first | grind [totalBytes] | grind (splits := 20) [totalBytes, Option.isSome]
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
theorem takeFirstMatch_xs_hh (p0 : SysvMsg → Bool) (l : List SysvMsg) (x : SysvMsg) (r : List SysvMsg) (h : (takeFirstMatch p0 l) = some (x, r)) : ∃ a b, l = a ++ x :: b ∧ r = a ++ b ∧ (p0 x) := by
  induction l generalizing r with
  | nil => simp [takeFirstMatch] at h
  | cons a0 t ih =>
    simp only [takeFirstMatch] at h ⊢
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
theorem takeFirstMatch_xl (p0 : SysvMsg → Bool) (l : List SysvMsg) (x : SysvMsg) (r : List SysvMsg) (h : (takeFirstMatch p0 l) = some (x, r)) : r.length + 1 = l.length := by
  obtain ⟨a, b, h1, h2, h3⟩ := takeFirstMatch_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem takeFirstMatch_xm (p0 : SysvMsg → Bool) (l : List SysvMsg) (x : SysvMsg) (r : List SysvMsg) (h : (takeFirstMatch p0 l) = some (x, r)) : x ∈ l ∧ (p0 x) := by
  obtain ⟨a, b, h1, h2, h3⟩ := takeFirstMatch_xs_hh (h := h)
  exact ⟨by rw [h1]; simp, h3⟩
theorem takeFirstMatch_xu (p0 : SysvMsg → Bool) (l : List SysvMsg) (x : SysvMsg) (r : List SysvMsg) (h : (takeFirstMatch p0 l) = some (x, r)) (y : SysvMsg) (hy : y ∈ r) : y ∈ l := by
  obtain ⟨a, b, h1, h2, h3⟩ := takeFirstMatch_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem totalBytes_xa_hh  (l m : List SysvMsg) : totalBytes  (l ++ m) = totalBytes  l + totalBytes  m := by
  induction l with
  | nil => simp [totalBytes]
  | cons a0 t ih => simp only [List.cons_append, totalBytes, ih]; omega
theorem totalBytes_takeFirstMatch_xt_hh  (p0 : SysvMsg → Bool) (l : List SysvMsg) (x : SysvMsg) (r : List SysvMsg) (h : (takeFirstMatch p0 l) = some (x, r)) : totalBytes  r + totalBytes  [x] = totalBytes  l := by
  obtain ⟨a, b, h1, h2, h3⟩ := takeFirstMatch_xs_hh (h := h)
  rw [h2, h1, totalBytes_xa_hh, totalBytes_xa_hh, show x :: b = [x] ++ b from rfl, totalBytes_xa_hh]; omega
grind_pattern totalBytes_takeFirstMatch_xt_hh => totalBytes  r, takeFirstMatch p0 l, some (x, r)
theorem totalBytes_ml_hh  (l : List SysvMsg) (e : SysvMsg) (h : e ∈ l) : totalBytes  [e] ≤ totalBytes  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [totalBytes]; omega
                    · have := ih g; simp only [totalBytes] at *; omega
grind_pattern totalBytes_ml_hh => totalBytes  l, e ∈ l
theorem findMsg_xs_hh (mode0 : MsgTypMode) (q0 : List SysvMsg) (x : SysvMsg) (r : List SysvMsg) (h : findMsg mode0 q0 = some (x, r)) : ∃ a b, q0 = a ++ x :: b ∧ r = a ++ b := by
  simp only [findMsg] at h; (repeat' split at h) <;> first | (cases h; done) | (obtain ⟨a, b, h1, h2, _⟩ := takeFirstMatch_xs_hh (h := h); exact ⟨a, b, h1, h2⟩)
theorem findMsg_xl (mode0 : MsgTypMode) (q0 : List SysvMsg) (x : SysvMsg) (r : List SysvMsg) (h : findMsg mode0 q0 = some (x, r)) : r.length + 1 = q0.length := by
  obtain ⟨a, b, h1, h2⟩ := findMsg_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem findMsg_xm (mode0 : MsgTypMode) (q0 : List SysvMsg) (x : SysvMsg) (r : List SysvMsg) (h : findMsg mode0 q0 = some (x, r)) : x ∈ q0 := by
  obtain ⟨a, b, h1, h2⟩ := findMsg_xs_hh (h := h)
  rw [h1]; simp
theorem findMsg_xu (mode0 : MsgTypMode) (q0 : List SysvMsg) (x : SysvMsg) (r : List SysvMsg) (h : findMsg mode0 q0 = some (x, r)) (y : SysvMsg) (hy : y ∈ r) : y ∈ q0 := by
  obtain ⟨a, b, h1, h2⟩ := findMsg_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem totalBytes_findMsg_xt_hh  (mode0 : MsgTypMode) (q0 : List SysvMsg) (x : SysvMsg) (r : List SysvMsg) (h : findMsg mode0 q0 = some (x, r)) : totalBytes  r + totalBytes  [x] = totalBytes  q0 := by
  obtain ⟨a, b, h1, h2⟩ := findMsg_xs_hh (h := h)
  rw [h2, h1, totalBytes_xa_hh, totalBytes_xa_hh, show x :: b = [x] ++ b from rfl, totalBytes_xa_hh]; omega
grind_pattern totalBytes_findMsg_xt_hh => totalBytes  r, findMsg mode0 q0, some (x, r)
--auto
theorem mt (b : Nat) (l : List SysvMsg) : ∀ t, minTypeLe b l = some t → t ≤ b ∧ ∀ m ∈ l, m.mtype ≤ b → t ≤ m.mtype := by
  induction l with
  | nil => intro t h; simp [minTypeLe] at h
  | cons a r ih => intro t h; have q : ∀ m ∈ r, minTypeLe b r = none → ¬ m.mtype ≤ b := by
                     clear ih h; induction r with
                     | nil => simp
                     | cons c u ih2 => intro m hm e; simp only [minTypeLe] at e; grind
                   simp only [minTypeLe] at h; grind
theorem fm (b : Nat) (l r : List SysvMsg) (m : SysvMsg) (h : findMsg (MsgTypMode.leMin b) l = some (m, r)) : m.mtype ≤ b ∧ ∀ x ∈ l, x.mtype ≤ b → m.mtype ≤ x.mtype := by
  simp only [findMsg] at h; split at h
  · cases h
  · rename_i t e; have q := mt b l t e; obtain ⟨_, _, _, _, c⟩ := takeFirstMatch_xs_hh (h := h); simp at c; rw [c]; exact q
theorem rq (ops : List MsgQOp) : ∀ s, ValidMsgQ s → s.removed = true → (runMsgQ s ops).queue = [] := by
  induction ops with
  | nil => intro s h r; simp only [ValidMsgQ] at h; simp only [runMsgQ]; simp_all
  | cons a t ih => intro s h r; simp only [runMsgQ]; have e : ∃ n, stepMsgQ s a = { s with rejectTotal := n } := by cases a <;> simp only [stepMsgQ, r] <;> exact ⟨_, rfl⟩
                   obtain ⟨n, e⟩ := e; rw [e]; exact ih _ (by simpa only [ValidMsgQ] using h) r
--nohint mt
--nohint fm
--nohint rq


set_option maxHeartbeats 0 in
theorem step_ok (s : MsgQState) (op : MsgQOp) (h : ValidMsgQ s) : ValidMsgQ (stepMsgQ s op) := by
  simp only [ValidMsgQ] at h
  cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMsgQ]); (repeat' apply And.intro)))
  · grind [totalBytes, totalBytes_append, totalBytes_app_add]
  · grind [totalBytes, totalBytes_append, totalBytes_app_add]
  · grind [totalBytes, totalBytes_append, totalBytes_app_add]
  · grind [totalBytes, totalBytes_append, totalBytes_app_add]
  · grind [totalBytes, totalBytes_append, totalBytes_app_add]
  · grind [totalBytes, takeFirstMatch, minTypeLe, findMsg, totalBytes_append, totalBytes_app_add, takeFirstMatch_xl, takeFirstMatch_xm, takeFirstMatch_xu, findMsg_xl, findMsg_xm, findMsg_xu]
  · grind [takeFirstMatch, minTypeLe, findMsg, takeFirstMatch_xl, takeFirstMatch_xm, takeFirstMatch_xu, findMsg_xl, findMsg_xm, findMsg_xu]
  · grind [takeFirstMatch, minTypeLe, findMsg, takeFirstMatch_xl, takeFirstMatch_xm, takeFirstMatch_xu, findMsg_xl, findMsg_xm, findMsg_xu]
  · grind [takeFirstMatch, minTypeLe, findMsg, takeFirstMatch_xl, takeFirstMatch_xm, takeFirstMatch_xu, findMsg_xl, findMsg_xm, findMsg_xu]
  · grind [totalBytes, takeFirstMatch, minTypeLe, findMsg, totalBytes_append, totalBytes_app_add, takeFirstMatch_xl, takeFirstMatch_xm, takeFirstMatch_xu, findMsg_xl, findMsg_xm, findMsg_xu]
  · grind [totalBytes, totalBytes_append, totalBytes_app_add]
  · grind []
  · grind []
  · grind []
  · grind [totalBytes, totalBytes_append, totalBytes_app_add]
theorem run_ok (ops : List MsgQOp) : ∀ s, ValidMsgQ s → ValidMsgQ (runMsgQ s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (qbytes msgMax : Nat) : ValidMsgQ (initMsgQ qbytes msgMax) := by
  first | (simp [ValidMsgQ, initMsgQ, totalBytes, takeFirstMatch, minTypeLe, findMsg, totalBytes_append, totalBytes_app_add, takeFirstMatch_xl, takeFirstMatch_xm, takeFirstMatch_xu, findMsg_xl, findMsg_xm, findMsg_xu]; done) | grind [ValidMsgQ, initMsgQ, totalBytes, takeFirstMatch, minTypeLe, findMsg, totalBytes_append, totalBytes_app_add, takeFirstMatch_xl, takeFirstMatch_xm, takeFirstMatch_xu, findMsg_xl, findMsg_xm, findMsg_xu] | (simp [ValidMsgQ, initMsgQ, totalBytes, takeFirstMatch, minTypeLe, findMsg, totalBytes_append, totalBytes_app_add, takeFirstMatch_xl, takeFirstMatch_xm, takeFirstMatch_xu, findMsg_xl, findMsg_xm, findMsg_xu]; omega)
theorem reach_ok (qbytes msgMax : Nat) (ops : List MsgQOp) : ValidMsgQ (runMsgQ (initMsgQ qbytes msgMax) ops) := run_ok ops _ (init_ok qbytes msgMax)
grind_pattern reach_ok => runMsgQ (initMsgQ qbytes msgMax) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMsgQ, initMsgQ, totalBytes, takeFirstMatch, minTypeLe, findMsg, totalBytes_append, totalBytes_app_add, takeFirstMatch_xl, takeFirstMatch_xm, takeFirstMatch_xu, findMsg_xl, findMsg_xm, findMsg_xu]; done) | grind [ValidMsgQ, initMsgQ, totalBytes, takeFirstMatch, minTypeLe, findMsg, totalBytes_append, totalBytes_app_add, takeFirstMatch_xl, takeFirstMatch_xm, takeFirstMatch_xu, findMsg_xl, findMsg_xm, findMsg_xu] | (simp [ValidMsgQ, initMsgQ, totalBytes, takeFirstMatch, minTypeLe, findMsg, totalBytes_append, totalBytes_app_add, takeFirstMatch_xl, takeFirstMatch_xm, takeFirstMatch_xu, findMsg_xl, findMsg_xm, findMsg_xu]; omega))
  · grind [ValidMsgQ, stepMsgQ, totalBytes, takeFirstMatch, minTypeLe, findMsg, totalBytes_append, totalBytes_app_add, takeFirstMatch_xl, takeFirstMatch_xm, takeFirstMatch_xu, findMsg_xl, findMsg_xm, findMsg_xu]
  · exact (fm _ _ _ _ (by assumption)).1
  · exact (fm _ _ _ _ (by assumption)).2 _ (by assumption) (by assumption)
  · (simp_all [totalBytes, takeFirstMatch, minTypeLe, findMsg, initMsgQ, stepMsgQ, runMsgQ, ValidMsgQ, msgqWitnessTrace, totalBytes_append, totalBytes_app_add, takeFirstMatch_xl, takeFirstMatch_xm, takeFirstMatch_xu, findMsg_xl, findMsg_xm, findMsg_xu]; done)
  · (simp_all [totalBytes, takeFirstMatch, minTypeLe, findMsg, initMsgQ, stepMsgQ, runMsgQ, ValidMsgQ, msgqWitnessTrace, totalBytes_append, totalBytes_app_add, takeFirstMatch_xl, takeFirstMatch_xm, takeFirstMatch_xu, findMsg_xl, findMsg_xm, findMsg_xu]; done)
  · (simp_all [totalBytes, takeFirstMatch, minTypeLe, findMsg, initMsgQ, stepMsgQ, runMsgQ, ValidMsgQ, msgqWitnessTrace, totalBytes_append, totalBytes_app_add, takeFirstMatch_xl, takeFirstMatch_xm, takeFirstMatch_xu, findMsg_xl, findMsg_xm, findMsg_xu]; done)
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runMsgQ, totalBytes, takeFirstMatch, minTypeLe, findMsg, totalBytes_append, totalBytes_app_add, takeFirstMatch_xl, takeFirstMatch_xm, takeFirstMatch_xu, findMsg_xl, findMsg_xm, findMsg_xu]
       | cons op t ih =>
         simp only [runMsgQ] at *
         have h1 := ih (stepMsgQ s op)
         cases op <;> simp only [stepMsgQ] at * <;> (repeat' split at *) <;> first | omega | grind [ValidMsgQ, totalBytes, takeFirstMatch, minTypeLe, findMsg, totalBytes_append, totalBytes_app_add, takeFirstMatch_xl, takeFirstMatch_xm, takeFirstMatch_xu, findMsg_xl, findMsg_xm, findMsg_xu])
  · exact rq _ _ (by assumption) (by assumption)
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runMsgQ, totalBytes, takeFirstMatch, minTypeLe, findMsg, totalBytes_append, totalBytes_app_add, takeFirstMatch_xl, takeFirstMatch_xm, takeFirstMatch_xu, findMsg_xl, findMsg_xm, findMsg_xu]
       | cons op t ih =>
         simp only [runMsgQ] at *
         have h1 := ih (stepMsgQ s op)
         cases op <;> simp only [stepMsgQ] at * <;> (repeat' split at *) <;> first | omega | grind [ValidMsgQ, totalBytes, takeFirstMatch, minTypeLe, findMsg, totalBytes_append, totalBytes_app_add, takeFirstMatch_xl, takeFirstMatch_xm, takeFirstMatch_xu, findMsg_xl, findMsg_xm, findMsg_xu])
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runMsgQ, totalBytes, takeFirstMatch, minTypeLe, findMsg, totalBytes_append, totalBytes_app_add, takeFirstMatch_xl, takeFirstMatch_xm, takeFirstMatch_xu, findMsg_xl, findMsg_xm, findMsg_xu]
       | cons op t ih =>
         simp only [runMsgQ] at *
         have h1 := ih (stepMsgQ s op)
         cases op <;> simp only [stepMsgQ] at * <;> (repeat' split at *) <;> first | omega | grind [ValidMsgQ, totalBytes, takeFirstMatch, minTypeLe, findMsg, totalBytes_append, totalBytes_app_add, takeFirstMatch_xl, takeFirstMatch_xm, takeFirstMatch_xu, findMsg_xl, findMsg_xm, findMsg_xu])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [totalBytes, takeFirstMatch, minTypeLe, findMsg, totalBytes_append, totalBytes_app_add, takeFirstMatch_xl, takeFirstMatch_xm, takeFirstMatch_xu, findMsg_xl, findMsg_xm, findMsg_xu])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | rfl | grind [totalBytes, takeFirstMatch, minTypeLe, findMsg, totalBytes_append, totalBytes_app_add, takeFirstMatch_xl, takeFirstMatch_xm, takeFirstMatch_xu, findMsg_xl, findMsg_xm, findMsg_xu]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [totalBytes, takeFirstMatch, minTypeLe, findMsg, totalBytes_append, totalBytes_app_add, takeFirstMatch_xl, takeFirstMatch_xm, takeFirstMatch_xu, findMsg_xl, findMsg_xm, findMsg_xu])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | rfl | grind [totalBytes, takeFirstMatch, minTypeLe, findMsg, totalBytes_append, totalBytes_app_add, takeFirstMatch_xl, takeFirstMatch_xm, takeFirstMatch_xu, findMsg_xl, findMsg_xm, findMsg_xu]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [totalBytes, takeFirstMatch, minTypeLe, findMsg, totalBytes_append, totalBytes_app_add, takeFirstMatch_xl, takeFirstMatch_xm, takeFirstMatch_xu, findMsg_xl, findMsg_xm, findMsg_xu])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | rfl | grind [totalBytes, takeFirstMatch, minTypeLe, findMsg, totalBytes_append, totalBytes_app_add, takeFirstMatch_xl, takeFirstMatch_xm, takeFirstMatch_xu, findMsg_xl, findMsg_xm, findMsg_xu]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [totalBytes, takeFirstMatch, minTypeLe, findMsg, totalBytes_append, totalBytes_app_add, takeFirstMatch_xl, takeFirstMatch_xm, takeFirstMatch_xu, findMsg_xl, findMsg_xm, findMsg_xu])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | rfl | grind [totalBytes, takeFirstMatch, minTypeLe, findMsg, totalBytes_append, totalBytes_app_add, takeFirstMatch_xl, takeFirstMatch_xm, takeFirstMatch_xu, findMsg_xl, findMsg_xm, findMsg_xu]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
