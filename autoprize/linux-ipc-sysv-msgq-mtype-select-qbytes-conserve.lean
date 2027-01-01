/-
  AutoPrize (autoprize.org), problem linux-ipc-sysv-msgq-mtype-select-qbytes-conserve
  Accepted 2026-12-31, proof id 60051, first solver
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
theorem sumMsgBytes_app_add  (l m : List SysvMsg) : sumMsgBytes  (l ++ m) = sumMsgBytes  l + sumMsgBytes  m := by
  induction l <;> first | grind [sumMsgBytes] | grind (splits := 20) [sumMsgBytes, Option.isSome]
theorem removeFirstMsg_pm (k : SysvMsg) (l : List SysvMsg) (x : SysvMsg) (h : x ∈ (removeFirstMsg k l).1) : x ∈ l := by
  induction l <;> first | grind [removeFirstMsg] | grind (splits := 20) [removeFirstMsg, Option.isSome]
theorem removeFirstMsg_pl (k : SysvMsg) (l : List SysvMsg) (h : (removeFirstMsg k l).2 = true) : (removeFirstMsg k l).1.length + 1 = l.length := by
  induction l <;> first | grind [removeFirstMsg] | grind (splits := 20) [removeFirstMsg, Option.isSome]
theorem removeFirstMsg_pf (k : SysvMsg) (l : List SysvMsg) (h : (removeFirstMsg k l).2 = false) : (removeFirstMsg k l).1 = l := by
  induction l <;> first | grind [removeFirstMsg] | grind (splits := 20) [removeFirstMsg, Option.isSome]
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
theorem removeFirstMsg_xs_hh (target0 : SysvMsg) (l : List SysvMsg) (h : (removeFirstMsg target0 l).2 = true) : ∃ x a b, l = a ++ x :: b ∧ (removeFirstMsg target0 l).1 = a ++ b ∧ (x == target0) := by
  induction l with
  | nil => simp [removeFirstMsg] at h
  | cons a0 t ih =>
    simp only [removeFirstMsg] at h ⊢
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
theorem removeFirstMsg_xl (target0 : SysvMsg) (l : List SysvMsg) (h : (removeFirstMsg target0 l).2 = true) : (removeFirstMsg target0 l).1.length + 1 = l.length := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeFirstMsg_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem removeFirstMsg_xu (target0 : SysvMsg) (l : List SysvMsg) (h : (removeFirstMsg target0 l).2 = true) (y : SysvMsg) (hy : y ∈ (removeFirstMsg target0 l).1) : y ∈ l := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeFirstMsg_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem sumMsgBytes_xa_hh  (l m : List SysvMsg) : sumMsgBytes  (l ++ m) = sumMsgBytes  l + sumMsgBytes  m := by
  induction l with
  | nil => simp [sumMsgBytes]
  | cons a0 t ih => simp only [List.cons_append, sumMsgBytes, ih]; omega
theorem removeFirstMsg_xz (target0 : SysvMsg) (l : List SysvMsg) (h : (removeFirstMsg target0 l).2 = false) : (removeFirstMsg target0 l).1 = l := by
  induction l with
  | nil => simp [removeFirstMsg]
  | cons a0 t ih => simp only [removeFirstMsg] at h ⊢; split <;> simp_all
theorem findBestLe_pk (t0 : Nat) (l : List SysvMsg) : ∀ (o : Option SysvMsg) (e : SysvMsg) (h : findBestLe t0 o l = some e), o = some e ∨ e ∈ l := by
  induction l with
  | nil => intro o e h; simp [findBestLe] at h; simp [h]
  | cons a0 t ih => intro o e h; first | grind [findBestLe] | (cases o <;> simp only [findBestLe] at h <;> grind)
theorem sumMsgBytes_ml_hh  (l : List SysvMsg) (e : SysvMsg) (h : e ∈ l) : sumMsgBytes  [e] ≤ sumMsgBytes  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumMsgBytes]; omega
                    · have := ih g; simp only [sumMsgBytes] at *; omega
grind_pattern sumMsgBytes_ml_hh => sumMsgBytes  l, e ∈ l
--auto
theorem fb (t : Nat) (l : List SysvMsg) : ∀ (b : Option SysvMsg) (m : SysvMsg), (∀ c, b = some c → c.mtype ≤ t) → findBestLe t b l = some m → (b = some m ∨ m ∈ l) ∧ m.mtype ≤ t ∧ (∀ c, b = some c → m.mtype ≤ c.mtype) ∧ ∀ u ∈ l, u.mtype ≤ t → m.mtype ≤ u.mtype := by
  induction l with
  | nil => intro b m h e; simp only [findBestLe] at e; subst e; simp; exact h m rfl
  | cons a r ih =>
    intro b m h e; simp only [findBestLe] at e; split at e
    · rename_i c; simp at c; split at e
      · have w := ih _ _ (by intro c hc; cases hc; assumption) e; have := w.2.2.1 a rfl; grind
      · rename_i b'; split at e
        · rename_i d; simp at d; have w := ih _ _ (by intro c hc; cases hc; assumption) e; have := w.2.2.1 a rfl; grind
        · rename_i d; simp at d; have w := ih _ _ h e; have := w.2.2.1 b' rfl; grind
    · rename_i c; simp at c; have w := ih _ _ h e; grind
theorem fme (f : MsgFilter) (l : List SysvMsg) (m : SysvMsg) (h : findMsg f l = some m) : m ∈ l := by
  cases f with
  | any => exact List.mem_of_mem_head? (by simpa [findMsg] using h)
  | exact t => exact List.mem_of_find?_eq_some h
  | «except» t => exact List.mem_of_find?_eq_some h
  | leMin t => have w := fb t l none m (by simp) h; simpa using w.1
theorem ms (l : List SysvMsg) (m : SysvMsg) (h : m ∈ l) : m.size ≤ sumMsgBytes l := by
  induction l with
  | nil => simp at h
  | cons a t ih => simp only [sumMsgBytes]; rcases List.mem_cons.1 h with g | g
                   · rw [g]; omega
                   · have := ih g; omega
theorem rl (x : SysvMsg) (l : List SysvMsg) (h : x ∈ l) : (removeFirstMsg x l).1.length + 1 = l.length ∧ sumMsgBytes (removeFirstMsg x l).1 + x.size = sumMsgBytes l := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    by_cases c : a = x
    · subst c; simp [removeFirstMsg, sumMsgBytes]; omega
    · have := ih (by rcases List.mem_cons.1 h with g | g; exact absurd g.symm c; exact g); simp [removeFirstMsg, sumMsgBytes, c]; omega
--nohint rl
--nohint fb
--nohint fme
--nohint ms

set_option maxHeartbeats 0 in
theorem step_ok (s : MsgqState) (op : MsgqOp) (h : ValidMsgq s) : ValidMsgq (stepMsgq s op) := by
  simp only [ValidMsgq] at h
  cases op <;> (try simp only [stepMsgq]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMsgq]); (repeat' apply And.intro)))
  · grind [qbytesCap, sumMsgBytes, sumMsgBytes_append, sumMsgBytes_app_add]
  · grind [qbytesCap]
  · grind [qbytesCap]
  · grind [qbytesCap]
  · grind [qbytesCap]
  · omega
  · have q := (rl _ _ (fme _ _ _ (by assumption))).2; have := h.1; omega
  · omega
  · grind [findBestLe, findMsg, removeFirstMsg, removeFirstMsg_pm, removeFirstMsg_pl, removeFirstMsg_pf, removeFirstMsg_xl, removeFirstMsg_xu, removeFirstMsg_xz, findBestLe_pk]
  · grind [findBestLe, findMsg, removeFirstMsg, removeFirstMsg_pm, removeFirstMsg_pl, removeFirstMsg_pf, removeFirstMsg_xl, removeFirstMsg_xu, removeFirstMsg_xz, findBestLe_pk]
  · have q := (rl _ _ (fme _ _ _ (by assumption))).1; have := h.2.2.2.2.1; omega
  · have q := ms _ _ (fme _ _ _ (by assumption)); have := h.1; have := h.2.2.2.2.2; omega
  · grind [sumMsgBytes, sumMsgBytes_append, sumMsgBytes_app_add]
  · omega
  · grind []
  · grind []
  · grind []
  · omega
theorem run_ok (ops : List MsgqOp) : ∀ s, ValidMsgq s → ValidMsgq (runMsgq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidMsgq (initMsgq ) := by
  first | (simp [ValidMsgq, initMsgq, qbytesCap, sumMsgBytes, findBestLe, findMsg, removeFirstMsg, sumMsgBytes_append, sumMsgBytes_app_add, removeFirstMsg_pm, removeFirstMsg_pl, removeFirstMsg_pf, removeFirstMsg_xl, removeFirstMsg_xu, removeFirstMsg_xz, findBestLe_pk]; done) | grind [ValidMsgq, initMsgq, qbytesCap, sumMsgBytes, findBestLe, findMsg, removeFirstMsg, sumMsgBytes_append, sumMsgBytes_app_add, removeFirstMsg_pm, removeFirstMsg_pl, removeFirstMsg_pf, removeFirstMsg_xl, removeFirstMsg_xu, removeFirstMsg_xz, findBestLe_pk] | (simp [ValidMsgq, initMsgq, qbytesCap, sumMsgBytes, findBestLe, findMsg, removeFirstMsg, sumMsgBytes_append, sumMsgBytes_app_add, removeFirstMsg_pm, removeFirstMsg_pl, removeFirstMsg_pf, removeFirstMsg_xl, removeFirstMsg_xu, removeFirstMsg_xz, findBestLe_pk]; omega)
theorem reach_ok  (ops : List MsgqOp) : ValidMsgq (runMsgq (initMsgq ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runMsgq (initMsgq ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMsgq, initMsgq, qbytesCap, sumMsgBytes, findBestLe, findMsg, removeFirstMsg, sumMsgBytes_append, sumMsgBytes_app_add, removeFirstMsg_pm, removeFirstMsg_pl, removeFirstMsg_pf, removeFirstMsg_xl, removeFirstMsg_xu, removeFirstMsg_xz, findBestLe_pk]; done) | grind [ValidMsgq, initMsgq, qbytesCap, sumMsgBytes, findBestLe, findMsg, removeFirstMsg, sumMsgBytes_append, sumMsgBytes_app_add, removeFirstMsg_pm, removeFirstMsg_pl, removeFirstMsg_pf, removeFirstMsg_xl, removeFirstMsg_xu, removeFirstMsg_xz, findBestLe_pk] | (simp [ValidMsgq, initMsgq, qbytesCap, sumMsgBytes, findBestLe, findMsg, removeFirstMsg, sumMsgBytes_append, sumMsgBytes_app_add, removeFirstMsg_pm, removeFirstMsg_pl, removeFirstMsg_pf, removeFirstMsg_xl, removeFirstMsg_xu, removeFirstMsg_xz, findBestLe_pk]; omega))
  · grind [ValidMsgq, stepMsgq, qbytesCap, sumMsgBytes, findBestLe, findMsg, removeFirstMsg, sumMsgBytes_append, sumMsgBytes_app_add, removeFirstMsg_pm, removeFirstMsg_pl, removeFirstMsg_pf, removeFirstMsg_xl, removeFirstMsg_xu, removeFirstMsg_xz, findBestLe_pk]
  · exact (fb _ _ none _ (by simp) (by assumption)).2.1
  · exact (fb _ _ none _ (by simp) (by assumption)).2.2.2 _ (by assumption) (by assumption)
  · (simp_all [qbytesCap, sumMsgBytes, findBestLe, findMsg, removeFirstMsg, initMsgq, stepMsgq, runMsgq, ValidMsgq, msgqWitnessTrace, sumMsgBytes_append, sumMsgBytes_app_add, removeFirstMsg_pm, removeFirstMsg_pl, removeFirstMsg_pf, removeFirstMsg_xl, removeFirstMsg_xu, removeFirstMsg_xz, findBestLe_pk]; done)
  · (simp_all [qbytesCap, sumMsgBytes, findBestLe, findMsg, removeFirstMsg, initMsgq, stepMsgq, runMsgq, ValidMsgq, msgqWitnessTrace, sumMsgBytes_append, sumMsgBytes_app_add, removeFirstMsg_pm, removeFirstMsg_pl, removeFirstMsg_pf, removeFirstMsg_xl, removeFirstMsg_xu, removeFirstMsg_xz, findBestLe_pk]; done)
  · (simp_all [qbytesCap, sumMsgBytes, findBestLe, findMsg, removeFirstMsg, initMsgq, stepMsgq, runMsgq, ValidMsgq, msgqWitnessTrace, sumMsgBytes_append, sumMsgBytes_app_add, removeFirstMsg_pm, removeFirstMsg_pl, removeFirstMsg_pf, removeFirstMsg_xl, removeFirstMsg_xu, removeFirstMsg_xz, findBestLe_pk]; done)
  · (simp_all [qbytesCap, sumMsgBytes, findBestLe, findMsg, removeFirstMsg, initMsgq, stepMsgq, runMsgq, ValidMsgq, msgqWitnessTrace, sumMsgBytes_append, sumMsgBytes_app_add, removeFirstMsg_pm, removeFirstMsg_pl, removeFirstMsg_pf, removeFirstMsg_xl, removeFirstMsg_xu, removeFirstMsg_xz, findBestLe_pk]; done)
  · (simp_all [qbytesCap, sumMsgBytes, findBestLe, findMsg, removeFirstMsg, initMsgq, stepMsgq, runMsgq, ValidMsgq, msgqWitnessTrace, sumMsgBytes_append, sumMsgBytes_app_add, removeFirstMsg_pm, removeFirstMsg_pl, removeFirstMsg_pf, removeFirstMsg_xl, removeFirstMsg_xu, removeFirstMsg_xz, findBestLe_pk]; done)
  · (simp_all [qbytesCap, sumMsgBytes, findBestLe, findMsg, removeFirstMsg, initMsgq, stepMsgq, runMsgq, ValidMsgq, msgqWitnessTrace, sumMsgBytes_append, sumMsgBytes_app_add, removeFirstMsg_pm, removeFirstMsg_pl, removeFirstMsg_pf, removeFirstMsg_xl, removeFirstMsg_xu, removeFirstMsg_xz, findBestLe_pk]; done)
  · (simp_all [qbytesCap, sumMsgBytes, findBestLe, findMsg, removeFirstMsg, initMsgq, stepMsgq, runMsgq, ValidMsgq, msgqWitnessTrace, sumMsgBytes_append, sumMsgBytes_app_add, removeFirstMsg_pm, removeFirstMsg_pl, removeFirstMsg_pf, removeFirstMsg_xl, removeFirstMsg_xu, removeFirstMsg_xz, findBestLe_pk]; done)
  · grind [ValidMsgq, stepMsgq, qbytesCap, sumMsgBytes, findBestLe, findMsg, removeFirstMsg, sumMsgBytes_append, sumMsgBytes_app_add, removeFirstMsg_pm, removeFirstMsg_pl, removeFirstMsg_pf, removeFirstMsg_xl, removeFirstMsg_xu, removeFirstMsg_xz, findBestLe_pk]
  · grind [ValidMsgq, stepMsgq, qbytesCap, sumMsgBytes, findBestLe, findMsg, removeFirstMsg, sumMsgBytes_append, sumMsgBytes_app_add, removeFirstMsg_pm, removeFirstMsg_pl, removeFirstMsg_pf, removeFirstMsg_xl, removeFirstMsg_xu, removeFirstMsg_xz, findBestLe_pk]
  · grind [ValidMsgq, stepMsgq, qbytesCap, sumMsgBytes, findBestLe, findMsg, removeFirstMsg, sumMsgBytes_append, sumMsgBytes_app_add, removeFirstMsg_pm, removeFirstMsg_pl, removeFirstMsg_pf, removeFirstMsg_xl, removeFirstMsg_xu, removeFirstMsg_xz, findBestLe_pk]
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
