/-
  AutoPrize (autoprize.org), problem linux-net-skbprio-preempt-evict-fsm
  Accepted 2026-12-31, proof id 60053, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumPktBytes_append (l m : List PrioPkt) : sumPktBytes (l ++ m) = sumPktBytes l + sumPktBytes m := by
  induction l <;> first | grind [sumPktBytes] | grind (splits := 20) [sumPktBytes, Option.isSome]
theorem removeFirstPkt_len_le (target : PrioPkt) (l : List PrioPkt) : (removeFirstPkt target l).length ≤ l.length := by
  induction l <;> first | grind [removeFirstPkt] | grind (splits := 20) [removeFirstPkt, Option.isSome]
theorem removeFirstPkt_sub (target : PrioPkt) (l : List PrioPkt) (x : PrioPkt) (h : x ∈ removeFirstPkt target l) : x ∈ l := by
  induction l <;> first | grind [removeFirstPkt] | grind (splits := 20) [removeFirstPkt, Option.isSome]
theorem sumPktBytes_removeFirstPkt_le (target : PrioPkt) (l : List PrioPkt) : sumPktBytes (removeFirstPkt target l) ≤ sumPktBytes l := by
  induction l <;> first | grind [removeFirstPkt, sumPktBytes] | grind (splits := 20) [removeFirstPkt, sumPktBytes, Option.isSome]
theorem allValidPkts_cat (k : Nat) (l m : List PrioPkt) : allValidPkts k (l ++ m) ↔ allValidPkts k l ∧ allValidPkts k m := by
  induction l <;> first | grind [allValidPkts] | grind (splits := 20) [allValidPkts, Option.isSome]
theorem allValidPkts_removeFirstPkt_p (k : Nat) (q : PrioPkt) (l : List PrioPkt) (h : allValidPkts k l) : allValidPkts k (removeFirstPkt q l) := by
  induction l <;> first | grind [allValidPkts, removeFirstPkt] | grind (splits := 20) [allValidPkts, removeFirstPkt, Option.isSome]
theorem allValidPkts_mono (k j : Nat) (l : List PrioPkt) (h : allValidPkts k l) (hj : k ≤ j) : allValidPkts j l := by
  induction l <;> first | grind [allValidPkts] | grind (splits := 20) [allValidPkts, Option.isSome]
theorem allValidPkts_lt_prio (k : Nat) (l : List PrioPkt) (e : PrioPkt) (h : allValidPkts k l) (hm : e ∈ l) : e.prio < k := by
  induction l <;> first | grind [allValidPkts] | grind (splits := 20) [allValidPkts, Option.isSome]
theorem allValidPkts_gp (numPrios : Nat) (l : List PrioPkt) : allValidPkts numPrios l ↔ ∀ x ∈ l, (1 ≤ x.bytes ∧ x.prio < numPrios) := by
  induction l <;> first | grind [allValidPkts] | grind (splits := 20) [allValidPkts, Option.isSome]
theorem removeFirstPkt_gm (target : PrioPkt) (l : List PrioPkt) (x : PrioPkt) (h : x ∈ removeFirstPkt target l) : x ∈ l := by
  induction l <;> first | grind [removeFirstPkt] | grind (splits := 20) [removeFirstPkt, Option.isSome]
theorem removeFirstPkt_gk (target : PrioPkt) (l : List PrioPkt) (x : PrioPkt) (h : x ∈ l) (hc : ¬(x == target)) : x ∈ removeFirstPkt target l := by
  induction l <;> first | grind [removeFirstPkt] | grind (splits := 20) [removeFirstPkt, Option.isSome]
theorem sumPktBytes_app_add  (l m : List PrioPkt) : sumPktBytes  (l ++ m) = sumPktBytes  l + sumPktBytes  m := by
  induction l <;> first | grind [sumPktBytes] | grind (splits := 20) [sumPktBytes, Option.isSome]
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
theorem minPrioPkt_pk_hh  (l : List PrioPkt) (e : PrioPkt) (h : minPrioPkt  l = some e) : e ∈ l ∧ (True) := by
  induction l generalizing e with
  | nil => simp [minPrioPkt] at h
  | cons a0 t ih => first | grind [minPrioPkt] | (simp only [minPrioPkt] at h; (repeat' split at h) <;> grind)
grind_pattern minPrioPkt_pk_hh => minPrioPkt  l, some e
theorem minPrioPkt_pk  (l : List PrioPkt) (e : PrioPkt) (h : minPrioPkt  l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [minPrioPkt] at h
  | cons a0 t ih => first | grind [minPrioPkt] | (simp only [minPrioPkt] at h; (repeat' split at h) <;> grind)
theorem maxPrioPkt_pk_hh  (l : List PrioPkt) (e : PrioPkt) (h : maxPrioPkt  l = some e) : e ∈ l ∧ (True) := by
  induction l generalizing e with
  | nil => simp [maxPrioPkt] at h
  | cons a0 t ih => first | grind [maxPrioPkt] | (simp only [maxPrioPkt] at h; (repeat' split at h) <;> grind)
grind_pattern maxPrioPkt_pk_hh => maxPrioPkt  l, some e
theorem maxPrioPkt_pk  (l : List PrioPkt) (e : PrioPkt) (h : maxPrioPkt  l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [maxPrioPkt] at h
  | cons a0 t ih => first | grind [maxPrioPkt] | (simp only [maxPrioPkt] at h; (repeat' split at h) <;> grind)
theorem sumPktBytes_ml_hh  (l : List PrioPkt) (e : PrioPkt) (h : e ∈ l) : sumPktBytes  [e] ≤ sumPktBytes  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumPktBytes]; omega
                    · have := ih g; simp only [sumPktBytes] at *; omega
grind_pattern sumPktBytes_ml_hh => sumPktBytes  l, e ∈ l
theorem sumPktBytes_removeFirstPkt_lx_hh  (target0 : PrioPkt) (l : List PrioPkt) : sumPktBytes  (removeFirstPkt target0 l) ≤ sumPktBytes  l := by
  induction l with
  | nil => simp [removeFirstPkt, sumPktBytes]
  | cons a0 t ih => simp only [removeFirstPkt, sumPktBytes]; (repeat' split) <;> simp_all [sumPktBytes] <;> omega
grind_pattern sumPktBytes_removeFirstPkt_lx_hh => sumPktBytes  (removeFirstPkt target0 l)
theorem minPrioPkt_bz_hh  (l : List PrioPkt) : (minPrioPkt  l = none → ∀ x1 ∈ l, ¬ (True)) ∧ ∀ b1, minPrioPkt  l = some b1 → (∃ x1 ∈ l, (True) ∧ b1 = x1) ∧ ∀ x1 ∈ l, (True) → b1.prio ≤ x1.prio := by
  induction l with
  | nil => simp [minPrioPkt]
  | cons a t ih => simp only [minPrioPkt]; constructor <;> grind
theorem minPrioPkt_be  (l : List PrioPkt) (b1 : PrioPkt) (h : minPrioPkt  l = some b1) : ∃ x1 ∈ l, (True) ∧ b1 = x1 := ((minPrioPkt_bz_hh  l).2 b1 h).1
theorem minPrioPkt_bl  (l : List PrioPkt) (b1 : PrioPkt) (h : minPrioPkt  l = some b1) (x1 : PrioPkt) (h1 : x1 ∈ l) (h2 : True) : b1.prio ≤ x1.prio := ((minPrioPkt_bz_hh  l).2 b1 h).2 x1 h1 h2
theorem maxPrioPkt_bz_hh  (l : List PrioPkt) : (maxPrioPkt  l = none → ∀ x1 ∈ l, ¬ (True)) ∧ ∀ b1, maxPrioPkt  l = some b1 → (∃ x1 ∈ l, (True) ∧ b1 = x1) ∧ ∀ x1 ∈ l, (True) → x1.prio ≤ b1.prio := by
  induction l with
  | nil => simp [maxPrioPkt]
  | cons a t ih => simp only [maxPrioPkt]; constructor <;> grind
theorem maxPrioPkt_be  (l : List PrioPkt) (b1 : PrioPkt) (h : maxPrioPkt  l = some b1) : ∃ x1 ∈ l, (True) ∧ b1 = x1 := ((maxPrioPkt_bz_hh  l).2 b1 h).1
theorem maxPrioPkt_bl  (l : List PrioPkt) (b1 : PrioPkt) (h : maxPrioPkt  l = some b1) (x1 : PrioPkt) (h1 : x1 ∈ l) (h2 : True) : x1.prio ≤ b1.prio := ((maxPrioPkt_bz_hh  l).2 b1 h).2 x1 h1 h2
--auto
theorem rl (x : PrioPkt) (l : List PrioPkt) (h : x ∈ l) : (removeFirstPkt x l).length + 1 = l.length ∧ sumPktBytes (removeFirstPkt x l) + x.bytes = sumPktBytes l := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    by_cases c : a = x
    · subst c; simp [removeFirstPkt, sumPktBytes]; omega
    · have := ih (by rcases List.mem_cons.1 h with g | g; exact absurd g.symm c; exact g); simp [removeFirstPkt, sumPktBytes, c]; omega
theorem sa (l m : List PrioPkt) : sumPktBytes (l ++ m) = sumPktBytes l + sumPktBytes m := by
  induction l with
  | nil => simp [sumPktBytes]
  | cons a t ih => simp only [List.cons_append, sumPktBytes, ih]; omega
theorem mm (l : List PrioPkt) (x : PrioPkt) (h : minPrioPkt l = some x) : x ∈ l := by
  obtain ⟨y, h1, _, h2⟩ := minPrioPkt_be l x h; rw [h2]; exact h1
theorem mx (l : List PrioPkt) (h : l ≠ []) : ∃ x, maxPrioPkt l = some x ∧ x ∈ l ∧ ∀ p ∈ l, p.prio ≤ x.prio := by
  cases e : maxPrioPkt l with
  | none => cases l with
    | nil => exact absurd rfl h
    | cons a t => exact absurd trivial ((maxPrioPkt_bz_hh (a :: t)).1 e a (by simp))
  | some x => obtain ⟨y, h1, _, h2⟩ := maxPrioPkt_be l x e; exact ⟨x, rfl, by rw [h2]; exact h1, fun p hp => maxPrioPkt_bl l x e p hp trivial⟩
theorem mxx (l : List PrioPkt) (x : PrioPkt) (h : maxPrioPkt l = some x) : x ∈ l := by
  obtain ⟨y, h1, _, h2⟩ := maxPrioPkt_be l x h; rw [h2]; exact h1
--nohint mxx
--stepalt (have r := rl _ _ (mxx _ _ (by assumption)); have h1 := h.2.2.2.1; have h2 := h.2.2.2.2.1; have h3 := h.2.2.2.2.2.1; have h4 := h.2.2.2.2.2.2; omega)
--nohint rl
--nohint sa
--nohint mm
--nohint mx

set_option maxHeartbeats 0 in
theorem step_ok (s : SkbPrioState) (op : SkbPrioOp) (h : ValidSkbPrio s) : ValidSkbPrio (stepSkbPrio s op) := by
  simp only [ValidSkbPrio] at h
  cases op <;> (try simp only [stepSkbPrio]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSkbPrio]); (repeat' apply And.intro)))
  · omega
  · omega
  · grind [allValidPkts, allValidPkts_cat, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp]
  · grind []
  · grind [sumPktBytes, sumPktBytes_append, sumPktBytes_app_add]
  · grind []
  · omega
  · omega
  · omega
  · grind [allValidPkts, minPrioPkt, removeFirstPkt, removeFirstPkt_len_le, removeFirstPkt_sub, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, minPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl]
  · have r := rl _ _ (mm _ _ (by assumption)); have := h.2.2.2.1; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · have r := rl _ _ (mm _ _ (by assumption)); have := h.2.2.2.2.1; rw [sa]; simp only [sumPktBytes]; omega
  · have r := rl _ _ (mm _ _ (by assumption)); have := h.2.2.2.2.2.1; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · grind [minPrioPkt, sumPktBytes, minPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl]
  · omega
  · omega
  · grind [allValidPkts, minPrioPkt, allValidPkts_cat, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, minPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl]
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind [allValidPkts, minPrioPkt, allValidPkts_cat, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, minPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl]
  · omega
  · omega
  · omega
  · omega
  · ((have r := rl _ _ (mxx _ _ (by assumption)); have h1 := h.2.2.2.1; have h2 := h.2.2.2.2.1; have h3 := h.2.2.2.2.2.1; have h4 := h.2.2.2.2.2.2; omega))
  · ((have r := rl _ _ (mxx _ _ (by assumption)); have h1 := h.2.2.2.1; have h2 := h.2.2.2.2.1; have h3 := h.2.2.2.2.2.1; have h4 := h.2.2.2.2.2.2; omega))
  · grind [allValidPkts, maxPrioPkt, removeFirstPkt, removeFirstPkt_len_le, removeFirstPkt_sub, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, maxPrioPkt_pk, maxPrioPkt_be, maxPrioPkt_bl]
  · ((have r := rl _ _ (mxx _ _ (by assumption)); have h1 := h.2.2.2.1; have h2 := h.2.2.2.2.1; have h3 := h.2.2.2.2.2.1; have h4 := h.2.2.2.2.2.2; omega))
  · have r := rl _ _ (mxx _ _ (by assumption)); have := h.2.2.2.2.1; omega
  · have r := rl _ _ (mxx _ _ (by assumption)); have h1 := h.2.2.2.2.2.1; omega
  · have r := rl _ _ (mxx _ _ (by assumption)); have h2 := h.2.2.2.2.1; have h1 := h.2.2.2.2.2.2; omega
  · omega
  · omega
  · grind [allValidPkts, allValidPkts_cat, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp]
  · grind []
  · grind [sumPktBytes, sumPktBytes_append, sumPktBytes_app_add]
  · grind []
  · omega
theorem run_ok (ops : List SkbPrioOp) : ∀ s, ValidSkbPrio s → ValidSkbPrio (runSkbPrio s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (limIn priosIn : Nat) : ValidSkbPrio (initSkbPrio limIn priosIn) := by
  first | (simp [ValidSkbPrio, initSkbPrio, sumPktBytes, allValidPkts, minPrioPkt, maxPrioPkt, removeFirstPkt, sumPktBytes_append, removeFirstPkt_len_le, removeFirstPkt_sub, sumPktBytes_removeFirstPkt_le, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, removeFirstPkt_gk, sumPktBytes_app_add, minPrioPkt_pk, maxPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl, maxPrioPkt_be, maxPrioPkt_bl]; done) | grind [ValidSkbPrio, initSkbPrio, sumPktBytes, allValidPkts, minPrioPkt, maxPrioPkt, removeFirstPkt, sumPktBytes_append, removeFirstPkt_len_le, removeFirstPkt_sub, sumPktBytes_removeFirstPkt_le, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, removeFirstPkt_gk, sumPktBytes_app_add, minPrioPkt_pk, maxPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl, maxPrioPkt_be, maxPrioPkt_bl] | (simp [ValidSkbPrio, initSkbPrio, sumPktBytes, allValidPkts, minPrioPkt, maxPrioPkt, removeFirstPkt, sumPktBytes_append, removeFirstPkt_len_le, removeFirstPkt_sub, sumPktBytes_removeFirstPkt_le, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, removeFirstPkt_gk, sumPktBytes_app_add, minPrioPkt_pk, maxPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl, maxPrioPkt_be, maxPrioPkt_bl]; omega)
theorem reach_ok (limIn priosIn : Nat) (ops : List SkbPrioOp) : ValidSkbPrio (runSkbPrio (initSkbPrio limIn priosIn) ops) := run_ok ops _ (init_ok limIn priosIn)
grind_pattern reach_ok => runSkbPrio (initSkbPrio limIn priosIn) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSkbPrio, initSkbPrio, sumPktBytes, allValidPkts, minPrioPkt, maxPrioPkt, removeFirstPkt, sumPktBytes_append, removeFirstPkt_len_le, removeFirstPkt_sub, sumPktBytes_removeFirstPkt_le, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, removeFirstPkt_gk, sumPktBytes_app_add, minPrioPkt_pk, maxPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl, maxPrioPkt_be, maxPrioPkt_bl]; done) | grind [ValidSkbPrio, initSkbPrio, sumPktBytes, allValidPkts, minPrioPkt, maxPrioPkt, removeFirstPkt, sumPktBytes_append, removeFirstPkt_len_le, removeFirstPkt_sub, sumPktBytes_removeFirstPkt_le, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, removeFirstPkt_gk, sumPktBytes_app_add, minPrioPkt_pk, maxPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl, maxPrioPkt_be, maxPrioPkt_bl] | (simp [ValidSkbPrio, initSkbPrio, sumPktBytes, allValidPkts, minPrioPkt, maxPrioPkt, removeFirstPkt, sumPktBytes_append, removeFirstPkt_len_le, removeFirstPkt_sub, sumPktBytes_removeFirstPkt_le, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, removeFirstPkt_gk, sumPktBytes_app_add, minPrioPkt_pk, maxPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl, maxPrioPkt_be, maxPrioPkt_bl]; omega))
  · have r := rl _ _ (mm _ _ (by assumption)); have e : min _ (SkbPrioState.numPrios _ - 1) = _ := Nat.min_eq_left (Nat.le_sub_one_of_lt (by assumption)); simp only [stepSkbPrio]; rw [if_neg (by simp; omega), if_neg (by omega)]; simp only [*]; simp; omega
  · grind [ValidSkbPrio, stepSkbPrio, sumPktBytes, allValidPkts, minPrioPkt, maxPrioPkt, removeFirstPkt, sumPktBytes_append, removeFirstPkt_len_le, removeFirstPkt_sub, sumPktBytes_removeFirstPkt_le, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, removeFirstPkt_gk, sumPktBytes_app_add, minPrioPkt_pk, maxPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl, maxPrioPkt_be, maxPrioPkt_bl]
  · grind [ValidSkbPrio, stepSkbPrio, sumPktBytes, allValidPkts, minPrioPkt, maxPrioPkt, removeFirstPkt, sumPktBytes_append, removeFirstPkt_len_le, removeFirstPkt_sub, sumPktBytes_removeFirstPkt_le, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, removeFirstPkt_gk, sumPktBytes_app_add, minPrioPkt_pk, maxPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl, maxPrioPkt_be, maxPrioPkt_bl]
  · grind [ValidSkbPrio, stepSkbPrio, sumPktBytes, allValidPkts, minPrioPkt, maxPrioPkt, removeFirstPkt, sumPktBytes_append, removeFirstPkt_len_le, removeFirstPkt_sub, sumPktBytes_removeFirstPkt_le, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, removeFirstPkt_gk, sumPktBytes_app_add, minPrioPkt_pk, maxPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl, maxPrioPkt_be, maxPrioPkt_bl]
  · grind [ValidSkbPrio, stepSkbPrio, sumPktBytes, allValidPkts, minPrioPkt, maxPrioPkt, removeFirstPkt, sumPktBytes_append, removeFirstPkt_len_le, removeFirstPkt_sub, sumPktBytes_removeFirstPkt_le, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, removeFirstPkt_gk, sumPktBytes_app_add, minPrioPkt_pk, maxPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl, maxPrioPkt_be, maxPrioPkt_bl]
  · grind [ValidSkbPrio, stepSkbPrio, sumPktBytes, allValidPkts, minPrioPkt, maxPrioPkt, removeFirstPkt, sumPktBytes_append, removeFirstPkt_len_le, removeFirstPkt_sub, sumPktBytes_removeFirstPkt_le, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, removeFirstPkt_gk, sumPktBytes_app_add, minPrioPkt_pk, maxPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl, maxPrioPkt_be, maxPrioPkt_bl]
  · grind [ValidSkbPrio, stepSkbPrio, sumPktBytes, allValidPkts, minPrioPkt, maxPrioPkt, removeFirstPkt, sumPktBytes_append, removeFirstPkt_len_le, removeFirstPkt_sub, sumPktBytes_removeFirstPkt_le, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, removeFirstPkt_gk, sumPktBytes_app_add, minPrioPkt_pk, maxPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl, maxPrioPkt_be, maxPrioPkt_bl]
  · grind [ValidSkbPrio, stepSkbPrio, sumPktBytes, allValidPkts, minPrioPkt, maxPrioPkt, removeFirstPkt, sumPktBytes_append, removeFirstPkt_len_le, removeFirstPkt_sub, sumPktBytes_removeFirstPkt_le, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, removeFirstPkt_gk, sumPktBytes_app_add, minPrioPkt_pk, maxPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl, maxPrioPkt_be, maxPrioPkt_bl]
  · grind [ValidSkbPrio, stepSkbPrio, sumPktBytes, allValidPkts, minPrioPkt, maxPrioPkt, removeFirstPkt, sumPktBytes_append, removeFirstPkt_len_le, removeFirstPkt_sub, sumPktBytes_removeFirstPkt_le, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, removeFirstPkt_gk, sumPktBytes_app_add, minPrioPkt_pk, maxPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl, maxPrioPkt_be, maxPrioPkt_bl]
  · obtain ⟨x, e, h1, h2⟩ := mx _ (by assumption); refine ⟨x, e, h1, h2, ?_⟩; have r := rl _ _ h1; have v := (‹ValidSkbPrio _›).2.2.2.2.1; simp only [stepSkbPrio, e]; refine ⟨by omega, by omega, by simp, by simp⟩
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSkbPrio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumPktBytes, allValidPkts, minPrioPkt, maxPrioPkt, removeFirstPkt, sumPktBytes_append, removeFirstPkt_len_le, removeFirstPkt_sub, sumPktBytes_removeFirstPkt_le, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, removeFirstPkt_gk, sumPktBytes_app_add, minPrioPkt_pk, maxPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl, maxPrioPkt_be, maxPrioPkt_bl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSkbPrio]) <;> (repeat' split) <;> first | rfl | grind [sumPktBytes, allValidPkts, minPrioPkt, maxPrioPkt, removeFirstPkt, sumPktBytes_append, removeFirstPkt_len_le, removeFirstPkt_sub, sumPktBytes_removeFirstPkt_le, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, removeFirstPkt_gk, sumPktBytes_app_add, minPrioPkt_pk, maxPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl, maxPrioPkt_be, maxPrioPkt_bl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSkbPrio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumPktBytes, allValidPkts, minPrioPkt, maxPrioPkt, removeFirstPkt, sumPktBytes_append, removeFirstPkt_len_le, removeFirstPkt_sub, sumPktBytes_removeFirstPkt_le, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, removeFirstPkt_gk, sumPktBytes_app_add, minPrioPkt_pk, maxPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl, maxPrioPkt_be, maxPrioPkt_bl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSkbPrio]) <;> (repeat' split) <;> first | rfl | grind [sumPktBytes, allValidPkts, minPrioPkt, maxPrioPkt, removeFirstPkt, sumPktBytes_append, removeFirstPkt_len_le, removeFirstPkt_sub, sumPktBytes_removeFirstPkt_le, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, removeFirstPkt_gk, sumPktBytes_app_add, minPrioPkt_pk, maxPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl, maxPrioPkt_be, maxPrioPkt_bl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSkbPrio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumPktBytes, allValidPkts, minPrioPkt, maxPrioPkt, removeFirstPkt, sumPktBytes_append, removeFirstPkt_len_le, removeFirstPkt_sub, sumPktBytes_removeFirstPkt_le, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, removeFirstPkt_gk, sumPktBytes_app_add, minPrioPkt_pk, maxPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl, maxPrioPkt_be, maxPrioPkt_bl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSkbPrio]) <;> (repeat' split) <;> first | rfl | grind [sumPktBytes, allValidPkts, minPrioPkt, maxPrioPkt, removeFirstPkt, sumPktBytes_append, removeFirstPkt_len_le, removeFirstPkt_sub, sumPktBytes_removeFirstPkt_le, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, removeFirstPkt_gk, sumPktBytes_app_add, minPrioPkt_pk, maxPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl, maxPrioPkt_be, maxPrioPkt_bl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSkbPrio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumPktBytes, allValidPkts, minPrioPkt, maxPrioPkt, removeFirstPkt, sumPktBytes_append, removeFirstPkt_len_le, removeFirstPkt_sub, sumPktBytes_removeFirstPkt_le, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, removeFirstPkt_gk, sumPktBytes_app_add, minPrioPkt_pk, maxPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl, maxPrioPkt_be, maxPrioPkt_bl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSkbPrio]) <;> (repeat' split) <;> first | rfl | grind [sumPktBytes, allValidPkts, minPrioPkt, maxPrioPkt, removeFirstPkt, sumPktBytes_append, removeFirstPkt_len_le, removeFirstPkt_sub, sumPktBytes_removeFirstPkt_le, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, removeFirstPkt_gk, sumPktBytes_app_add, minPrioPkt_pk, maxPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl, maxPrioPkt_be, maxPrioPkt_bl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSkbPrio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumPktBytes, allValidPkts, minPrioPkt, maxPrioPkt, removeFirstPkt, sumPktBytes_append, removeFirstPkt_len_le, removeFirstPkt_sub, sumPktBytes_removeFirstPkt_le, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, removeFirstPkt_gk, sumPktBytes_app_add, minPrioPkt_pk, maxPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl, maxPrioPkt_be, maxPrioPkt_bl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSkbPrio]) <;> (repeat' split) <;> first | rfl | grind [sumPktBytes, allValidPkts, minPrioPkt, maxPrioPkt, removeFirstPkt, sumPktBytes_append, removeFirstPkt_len_le, removeFirstPkt_sub, sumPktBytes_removeFirstPkt_le, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, removeFirstPkt_gk, sumPktBytes_app_add, minPrioPkt_pk, maxPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl, maxPrioPkt_be, maxPrioPkt_bl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSkbPrio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumPktBytes, allValidPkts, minPrioPkt, maxPrioPkt, removeFirstPkt, sumPktBytes_append, removeFirstPkt_len_le, removeFirstPkt_sub, sumPktBytes_removeFirstPkt_le, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, removeFirstPkt_gk, sumPktBytes_app_add, minPrioPkt_pk, maxPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl, maxPrioPkt_be, maxPrioPkt_bl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSkbPrio]) <;> (repeat' split) <;> first | rfl | grind [sumPktBytes, allValidPkts, minPrioPkt, maxPrioPkt, removeFirstPkt, sumPktBytes_append, removeFirstPkt_len_le, removeFirstPkt_sub, sumPktBytes_removeFirstPkt_le, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, removeFirstPkt_gk, sumPktBytes_app_add, minPrioPkt_pk, maxPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl, maxPrioPkt_be, maxPrioPkt_bl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSkbPrio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumPktBytes, allValidPkts, minPrioPkt, maxPrioPkt, removeFirstPkt, sumPktBytes_append, removeFirstPkt_len_le, removeFirstPkt_sub, sumPktBytes_removeFirstPkt_le, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, removeFirstPkt_gk, sumPktBytes_app_add, minPrioPkt_pk, maxPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl, maxPrioPkt_be, maxPrioPkt_bl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSkbPrio]) <;> (repeat' split) <;> first | rfl | grind [sumPktBytes, allValidPkts, minPrioPkt, maxPrioPkt, removeFirstPkt, sumPktBytes_append, removeFirstPkt_len_le, removeFirstPkt_sub, sumPktBytes_removeFirstPkt_le, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, removeFirstPkt_gk, sumPktBytes_app_add, minPrioPkt_pk, maxPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl, maxPrioPkt_be, maxPrioPkt_bl]))
  · (with_reducible apply run_ok; first | (simp [ValidSkbPrio, initSkbPrio, sumPktBytes, allValidPkts, minPrioPkt, maxPrioPkt, removeFirstPkt, sumPktBytes_append, removeFirstPkt_len_le, removeFirstPkt_sub, sumPktBytes_removeFirstPkt_le, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, removeFirstPkt_gk, sumPktBytes_app_add, minPrioPkt_pk, maxPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl, maxPrioPkt_be, maxPrioPkt_bl]; done) | grind [ValidSkbPrio, initSkbPrio, sumPktBytes, allValidPkts, minPrioPkt, maxPrioPkt, removeFirstPkt, sumPktBytes_append, removeFirstPkt_len_le, removeFirstPkt_sub, sumPktBytes_removeFirstPkt_le, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, removeFirstPkt_gk, sumPktBytes_app_add, minPrioPkt_pk, maxPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl, maxPrioPkt_be, maxPrioPkt_bl] | (simp [ValidSkbPrio, initSkbPrio, sumPktBytes, allValidPkts, minPrioPkt, maxPrioPkt, removeFirstPkt, sumPktBytes_append, removeFirstPkt_len_le, removeFirstPkt_sub, sumPktBytes_removeFirstPkt_le, allValidPkts_cat, allValidPkts_removeFirstPkt_p, allValidPkts_mono, allValidPkts_lt_prio, allValidPkts_gp, removeFirstPkt_gm, removeFirstPkt_gk, sumPktBytes_app_add, minPrioPkt_pk, maxPrioPkt_pk, minPrioPkt_be, minPrioPkt_bl, maxPrioPkt_be, maxPrioPkt_bl]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
