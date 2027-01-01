/-
  AutoPrize (autoprize.org), problem linux-time-tmigr-group-nextevt-liveness
  Accepted 2026-12-31, proof id 60257, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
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
--auto
theorem m1 (t : Nat) (b : Option Nat) : ∃ x, minOpt (some t) b = some x ∧ x ≤ t := by
  cases b with
  | none => exact ⟨t, rfl, Nat.le_refl _⟩
  | some b => exact ⟨min t b, rfl, Nat.min_le_left _ _⟩
theorem m2 (t : Nat) (b : Option Nat) : ∃ x, minOpt b (some t) = some x ∧ x ≤ t := by
  cases b with
  | none => exact ⟨t, rfl, Nat.le_refl _⟩
  | some b => exact ⟨min b t, rfl, Nat.min_le_right _ _⟩
theorem l1 (a b : CpuId) (m n : CpuNode) (t : Nat) (h : m.active = false) (e : m.nextExpiry = some t) : ∃ x, (recomputeLeaf a b m n).nextEvt = some x ∧ x ≤ t := by
  simp only [recomputeLeaf, idleExpiry, h, e, Bool.false_eq_true, if_false]; exact m1 _ _
theorem l2 (a b : CpuId) (m n : CpuNode) (t : Nat) (h : n.active = false) (e : n.nextExpiry = some t) : ∃ x, (recomputeLeaf a b m n).nextEvt = some x ∧ x ≤ t := by
  simp only [recomputeLeaf, idleExpiry, h, e, Bool.false_eq_true, if_false]; exact m2 _ _
theorem t1 (a b : LeafGroup) (t : Nat) (h : a.migrator = none) (e : ∃ x, a.nextEvt = some x ∧ x ≤ t) : ∃ x, (recomputeTop a b).nextEvt = some x ∧ x ≤ t := by
  obtain ⟨x, e, l⟩ := e; simp only [recomputeTop, h, e, Option.isSome_none, Bool.false_eq_true, if_false]; obtain ⟨y, p, q⟩ := m1 x (if b.migrator.isSome = true then none else b.nextEvt); exact ⟨y, p, Nat.le_trans q l⟩
theorem t2 (a b : LeafGroup) (t : Nat) (h : b.migrator = none) (e : ∃ x, b.nextEvt = some x ∧ x ≤ t) : ∃ x, (recomputeTop a b).nextEvt = some x ∧ x ≤ t := by
  obtain ⟨x, e, l⟩ := e; simp only [recomputeTop, h, e, Option.isSome_none, Bool.false_eq_true, if_false]; obtain ⟨y, p, q⟩ := m2 x (if a.migrator.isSome = true then none else a.nextEvt); exact ⟨y, p, Nat.le_trans q l⟩
theorem sv (s : TmigrState) (i : CpuId) (n : CpuNode) (h : ValidTmigr s) (hn : n.active = true → n.nextExpiry = none) : ValidTmigr (setCpu s i n) := by
  have H := h.2.2.2
  cases i <;> refine ⟨rfl, rfl, rfl, fun c a => ?_⟩ <;> cases c <;> first | exact hn a | exact H .c0 a | exact H .c1 a | exact H .c2 a | exact H .c3 a
theorem step_ok (s : TmigrState) (op : TmigrOp) (h : ValidTmigr s) : ValidTmigr (stepTmigr s op) := by
  cases op with
  | cpuGoIdle i e => exact sv s i _ h (fun a => (by cases a))
  | cpuGoActive i => exact sv s i _ h (fun _ => rfl)
  | updateIdleExpiry i e => simp only [stepTmigr]; split
                            · exact h
                            · rename_i z; exact sv s i _ h (fun a => absurd a z)
theorem c2 (s : TmigrState) (i : CpuId) (t : Nat) (h : ValidTmigr s) (a : (getCpu s i).active = false) (n : (getCpu s i).nextExpiry = some t) (m : (getLeaf s (cpuLeaf i)).migrator = none) : ∃ x, s.top.nextEvt = some x ∧ x ≤ t := by
  obtain ⟨h1, h2, h3, _⟩ := h; rw [h3]; cases i
  · exact t1 _ _ t m (by rw [h1]; exact l1 _ _ _ _ t a n)
  · exact t1 _ _ t m (by rw [h1]; exact l2 _ _ _ _ t a n)
  · exact t2 _ _ t m (by rw [h2]; exact l1 _ _ _ _ t a n)
  · exact t2 _ _ t m (by rw [h2]; exact l2 _ _ _ _ t a n)
theorem ii : ValidTmigr initTmigr := ⟨rfl, rfl, rfl, fun c _ => by cases c <;> rfl⟩
--nohint m1
--nohint m2
--nohint l1
--nohint l2
--nohint t1
--nohint t2
--nohint sv
--nohint c2
--nohint ii



theorem run_ok (ops : List TmigrOp) : ∀ s, ValidTmigr s → ValidTmigr (runTmigr s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ ii
  · ((try simp only [ValidTmigr, stepTmigr] at *); (repeat' split) <;> grind [Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, minOpt, getCpu, getLeaf, cpuLeaf, idleExpiry, recomputeLeaf, recomputeTop, syncTree, setCpu, cases CpuId, cases LeafId])
  · exact c2 _ _ _ (by assumption) (by assumption) (by assumption) (by assumption)
  · (simp_all [minOpt, getCpu, getLeaf, cpuLeaf, idleExpiry, recomputeLeaf, recomputeTop, syncTree, initTmigr, setCpu, stepTmigr, runTmigr, ValidTmigr, tmigrWitnessTrace]; done)
  · (simp_all [minOpt, getCpu, getLeaf, cpuLeaf, idleExpiry, recomputeLeaf, recomputeTop, syncTree, initTmigr, setCpu, stepTmigr, runTmigr, ValidTmigr, tmigrWitnessTrace]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
