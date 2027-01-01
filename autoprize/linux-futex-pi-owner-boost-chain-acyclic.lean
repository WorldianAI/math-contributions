/-
  AutoPrize (autoprize.org), problem linux-futex-pi-owner-boost-chain-acyclic
  Accepted 2026-12-31, proof id 59980, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
--w111
theorem en (l : List Waiter) (h : extractTopWaiter l = none) : l = [] := by
  cases l with
  | nil => rfl
  | cons a t => cases t with
    | nil => simp [extractTopWaiter] at h
    | cons b r => simp only [extractTopWaiter] at h; (repeat' split at h) <;> cases h
theorem ex (l : List Waiter) : ∀ a r, extractTopWaiter l = some (a, r) → l.length = r.length + 1 ∧ (∀ w ∈ l, a.prio ≤ w.prio) := by
  induction l with
  | nil => intro a r h; simp [extractTopWaiter] at h
  | cons x t ih => intro a r h; cases t with
    | nil => simp [extractTopWaiter] at h; obtain ⟨h1, h2⟩ := h; subst h1; subst h2; simp
    | cons b q => simp only [extractTopWaiter] at h; split at h
                  · rename_i e; exact absurd (en _ e) (by simp)
                  · rename_i p u e; have k := ih _ _ e; split at h <;> cases h
                    · rename_i c; refine ⟨by simpa using k.1, fun w hw => ?_⟩; rcases List.mem_cons.1 hw with g | g
                      · rw [g]; exact Nat.le_refl _
                      · exact Nat.le_trans c (k.2 w g)
                    · rename_i c; refine ⟨by simpa using k.1, fun w hw => ?_⟩; rcases List.mem_cons.1 hw with g | g
                      · rw [g]; omega
                      · exact k.2 w g
theorem exl (l r : List Waiter) (a : Waiter) (h : extractTopWaiter l = some (a, r)) : l.length = r.length + 1 := (ex l a r h).1
theorem mp (l : List Waiter) : ∀ w ∈ l, ∃ m, minPrio l = some m ∧ m ≤ w.prio := by
  induction l with
  | nil => simp
  | cons a t ih => intro w hw; simp only [minPrio]; rcases List.mem_cons.1 hw with g | g
                   · subst g; split
                     · exact ⟨_, rfl, Nat.le_refl _⟩
                     · exact ⟨_, rfl, Nat.min_le_left _ _⟩
                   · obtain ⟨m, h1, h2⟩ := ih w g; rw [h1]; exact ⟨_, rfl, Nat.le_trans (Nat.min_le_right _ _) h2⟩
theorem ep (b : Nat) (l : List Waiter) (w : Waiter) (h : w ∈ l) : effPrioOf b l ≤ w.prio ∧ effPrioOf b l ≤ b := by
  obtain ⟨m, h1, h2⟩ := mp l w h; simp only [effPrioOf, h1]; omega
theorem e0 (b : Nat) : effPrioOf b [] = b := rfl
--nohint ex
--nohint mp
theorem mnp (l : List Waiter) : ∀ w ∈ l, ∃ m, minPrio l = some m ∧ m ≤ w.prio := by
  induction l with
  | nil => simp
  | cons a t ih => intro w hw; simp only [minPrio]; rcases List.mem_cons.1 hw with g | g
                   · subst g; split
                     · exact ⟨_, rfl, Nat.le_refl _⟩
                     · exact ⟨_, rfl, Nat.min_le_left _ _⟩
                   · obtain ⟨m, m1, m2⟩ := ih w g; rw [m1]; exact ⟨_, rfl, Nat.le_trans (Nat.min_le_right _ _) m2⟩
theorem epl (b : Nat) (l : List Waiter) (w : Waiter) (h : w ∈ l) : effPrioOf b l ≤ w.prio := by
  obtain ⟨m, m1, m2⟩ := mnp l w h; simp only [effPrioOf, m1]; exact Nat.le_trans (Nat.min_le_right _ _) m2
theorem etn (l : List Waiter) (h : extractTopWaiter l = none) : l = [] := by
  cases l with
  | nil => rfl
  | cons a t => cases t with
                | nil => simp [extractTopWaiter] at h
                | cons b u => simp only [extractTopWaiter] at h; split at h
                              · cases h
                              · split at h <;> cases h
theorem etl (l : List Waiter) : ∀ a r, extractTopWaiter l = some (a, r) → ∀ w ∈ l, a.prio ≤ w.prio := by
  induction l with
  | nil => simp
  | cons x t ih => intro a r h w hw; cases t with
                   | nil => simp only [extractTopWaiter] at h; cases h; simp at hw; rw [hw]; exact Nat.le_refl _
                   | cons b u => simp only [extractTopWaiter] at h; split at h
                                 · rename_i e; exact absurd (etn _ e) (by simp)
                                 · rename_i y q e; have k := ih _ _ e; split at h <;> cases h <;> rcases List.mem_cons.1 hw with g | g
                                   · rw [g]; exact Nat.le_refl _
                                   · exact Nat.le_trans (by assumption) (k w g)
                                   · rw [g]; omega
                                   · exact k w g
theorem iz : ValidPi initPi := by simp [ValidPi, initPi]
--nohint mnp
--nohint epl
--nohint etn
--nohint etl
--nohint iz

theorem step_ok (s : PiFutexState) (op : PiOp) (h : ValidPi s) : ValidPi (stepPi s op) := by
  simp only [ValidPi] at h
  cases op <;> (try simp only [stepPi]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidPi]); (repeat' apply And.intro) <;> first | omega | grind [ValidPi, minPrio, effPrioOf, extractTopWaiter, en, exl, ep, e0] | grind (splits := 20) [ValidPi, Option.isSome, minPrio, effPrioOf, extractTopWaiter, en, exl, ep, e0] | (simp_all; done) | ((cases hq0 : s.ownerTid) <;> simp_all [Option.isSome] <;> grind [ValidPi, minPrio, effPrioOf, extractTopWaiter, en, exl, ep, e0]) | ((cases hq0 : s.ownerTid) <;> grind [ValidPi, Option.isSome, minPrio, effPrioOf, extractTopWaiter, en, exl, ep, e0]) | (simp_all [Option.isSome]; grind [minPrio, effPrioOf, extractTopWaiter, en, exl, ep, e0]) | grind (splits := 25) (ematch := 10) [ValidPi, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, minPrio, effPrioOf, extractTopWaiter, en, exl, ep, e0]))
theorem run_ok (ops : List PiOp) : ∀ s, ValidPi s → ValidPi (runPi s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidPi (initPi ) := by
  first | (simp [ValidPi, initPi, minPrio, effPrioOf, extractTopWaiter, en, exl, ep, e0]; done) | grind [ValidPi, initPi, minPrio, effPrioOf, extractTopWaiter, en, exl, ep, e0] | (simp [ValidPi, initPi, minPrio, effPrioOf, extractTopWaiter, en, exl, ep, e0]; omega)
theorem reach_ok  (ops : List PiOp) : ValidPi (runPi (initPi ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runPi (initPi ) ops

theorem dm (ops : List PiOp) (w : Waiter) (h : (runPi initPi ops).ownerTid.isSome = true) (hw : w ∈ (runPi initPi ops).waiters) : (runPi initPi ops).ownerEffPrio ≤ w.prio ∧ (runPi initPi ops).ownerEffPrio ≤ (runPi initPi ops).ownerBasePrio := by
  have q : ValidPi (runPi initPi ops) := run_ok ops _ (by simp [ValidPi, initPi])
  rw [q.2.2.1 h]; exact ep _ _ _ hw
theorem tp (l r : List Waiter) (a : Waiter) (h : extractTopWaiter l = some (a, r)) : ∀ w ∈ l, a.prio ≤ w.prio := (ex l a r h).2
--post
theorem rz (ops : List PiOp) : ∀ s : PiFutexState, ValidPi s → ValidPi (runPi s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons o r ih => intro s h; exact ih _ (step_ok s o h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPi, initPi, minPrio, effPrioOf, extractTopWaiter, en, exl, ep, e0]; done) | grind [ValidPi, initPi, minPrio, effPrioOf, extractTopWaiter, en, exl, ep, e0] | (simp [ValidPi, initPi, minPrio, effPrioOf, extractTopWaiter, en, exl, ep, e0]; omega))
  · rename_i ops w h1 h2
    rw [(rz ops _ iz).2.2.1 h1]; exact epl _ _ _ h2
  · grind [ValidPi, stepPi, minPrio, effPrioOf, extractTopWaiter, en, exl, ep, e0]
  · (simp_all [minPrio, effPrioOf, extractTopWaiter, initPi, stepPi, runPi, ValidPi, piWitnessTrace, en, exl, ep, e0]; done)
  · (simp_all [minPrio, effPrioOf, extractTopWaiter, initPi, stepPi, runPi, ValidPi, piWitnessTrace, en, exl, ep, e0]; done)
  · (simp_all [minPrio, effPrioOf, extractTopWaiter, initPi, stepPi, runPi, ValidPi, piWitnessTrace, en, exl, ep, e0]; done)
  · (simp_all [minPrio, effPrioOf, extractTopWaiter, initPi, stepPi, runPi, ValidPi, piWitnessTrace, en, exl, ep, e0]; done)
  · (simp_all [minPrio, effPrioOf, extractTopWaiter, initPi, stepPi, runPi, ValidPi, piWitnessTrace, en, exl, ep, e0]; done)
  · rename_i s t a r h1 h2 w h3
    exact etl _ _ _ h2 w h3
  · (simp_all [minPrio, effPrioOf, extractTopWaiter, initPi, stepPi, runPi, ValidPi, piWitnessTrace, en, exl, ep, e0]; done)
  · (simp_all [minPrio, effPrioOf, extractTopWaiter, initPi, stepPi, runPi, ValidPi, piWitnessTrace, en, exl, ep, e0]; done)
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
