/-
  AutoPrize (autoprize.org), problem linux-time-itimer-reload-oneshot-disarm
  Accepted 2026-12-31, proof id 59725, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem fa (n : Nat) : ∀ t : ItimerSlot, t.value = n + 1 → tickSlotN (n + 1) t = tickSlot { t with value := 1 } := by
  induction n with
  | zero => intro t h; cases t; simp at h; subst h; rfl
  | succ n ih =>
    intro t h
    have e : tickSlot t = { t with value := n + 1 } := by simp [tickSlot, h]
    show tickSlotN (n + 1) (tickSlot t) = _
    rw [e, ih _ rfl]
theorem ad (a b : Nat) : ∀ t, tickSlotN (a + b) t = tickSlotN b (tickSlotN a t) := by
  induction a with
  | zero => intro t; simp [tickSlotN]
  | succ a ih => intro t; rw [show a + 1 + b = (a + b) + 1 by omega]; exact ih _
theorem z0 (k : Nat) (t : ItimerSlot) (h : t.value = 0) : tickSlotN k t = t := by
  induction k with
  | zero => rfl
  | succ k ih => show tickSlotN k (tickSlot t) = t; rw [show tickSlot t = t by simp [tickSlot, h]]; exact ih
theorem fv (t : ItimerSlot) (h : 0 < t.value) : tickSlotN t.value t = tickSlot { t with value := 1 } := by
  obtain ⟨n, e⟩ : ∃ n, t.value = n + 1 := ⟨t.value - 1, by omega⟩
  rw [e]; exact fa n t e
theorem pr (m : Nat) : ∀ t : ItimerSlot, t.value = t.interval → 0 < t.interval → tickSlotN (m * t.interval) t = { t with firedCount := t.firedCount + m, reloadCount := t.reloadCount + m } := by
  induction m with
  | zero => intro t _ _; simp [tickSlotN]
  | succ m ih =>
    intro t h h0
    have h1 := fv t (by omega)
    rw [h] at h1
    have h2 : tickSlot { t with value := 1 } = { t with firedCount := t.firedCount + 1, reloadCount := t.reloadCount + 1 } := by
      have : ¬ t.interval = 0 := by omega
      cases t; simp_all [tickSlot]
    rw [Nat.succ_mul, Nat.add_comm, ad, h1, h2]
    have := ih { t with firedCount := t.firedCount + 1, reloadCount := t.reloadCount + 1 } h h0
    dsimp only at this; rw [this]; simp only [ItimerSlot.mk.injEq, true_and, and_true]; omega
theorem os (t : ItimerSlot) (h : 0 < t.value) (h0 : t.interval = 0) : tickSlotN t.value t = { t with value := 0, firedCount := t.firedCount + 1, disarmCount := t.disarmCount + 1 } := by
  rw [fv t h]; simp [tickSlot, h0]
theorem pe (t : ItimerSlot) (m : Nat) (h : 0 < t.value) (h0 : 0 < t.interval) : tickSlotN (t.value + m * t.interval) t = { t with value := t.interval, firedCount := t.firedCount + 1 + m, reloadCount := t.reloadCount + 1 + m } := by
  have h9 : ¬ t.interval = 0 := by omega
  have h2 : tickSlot { t with value := 1 } = { t with value := t.interval, firedCount := t.firedCount + 1, reloadCount := t.reloadCount + 1 } := by
    simp [tickSlot, h9]
  rw [ad, fv t h, h2]
  exact pr m { t with value := t.interval, firedCount := t.firedCount + 1, reloadCount := t.reloadCount + 1 } rfl h0
--nohint fa
--nohint ad
--nohint z0
--nohint fv
--nohint pr
--nohint os
--nohint pe

theorem step_ok (s : ItimerState) (op : ItimerOp) (h : ValidItimer s) : ValidItimer (stepItimer s op) := by
  simp only [ValidItimer] at h
  cases op <;> (try simp only [stepItimer]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidItimer]); (repeat' apply And.intro) <;> first | omega | grind [ValidItimer, initSlot, setSlot, tickSlot, tickSlotN, ValidSlot] | grind (splits := 20) [ValidItimer, Option.isSome, initSlot, setSlot, tickSlot, tickSlotN, ValidSlot, cases ItimerWhich, cases TickDomain] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidItimer, initSlot, setSlot, tickSlot, tickSlotN, ValidSlot, cases ItimerWhich, cases TickDomain]) | ((skip) <;> grind [ValidItimer, Option.isSome, initSlot, setSlot, tickSlot, tickSlotN, ValidSlot, cases ItimerWhich, cases TickDomain]) | (simp_all [Option.isSome]; grind [initSlot, setSlot, tickSlot, tickSlotN, ValidSlot]) | grind (splits := 25) (ematch := 10) [ValidItimer, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, initSlot, setSlot, tickSlot, tickSlotN, ValidSlot, cases ItimerWhich, cases TickDomain]))
theorem run_ok (ops : List ItimerOp) : ∀ s, ValidItimer s → ValidItimer (runItimer s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidItimer (initItimer ) := by
  first | (simp [ValidItimer, initItimer, initSlot, setSlot, tickSlot, tickSlotN, ValidSlot]; done) | grind [ValidItimer, initItimer, initSlot, setSlot, tickSlot, tickSlotN, ValidSlot] | (simp [ValidItimer, initItimer, initSlot, setSlot, tickSlot, tickSlotN, ValidSlot]; omega)
theorem reach_ok  (ops : List ItimerOp) : ValidItimer (runItimer (initItimer ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runItimer (initItimer ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidItimer, initItimer, initSlot, setSlot, tickSlot, tickSlotN, ValidSlot]; done) | grind [ValidItimer, initItimer, initSlot, setSlot, tickSlot, tickSlotN, ValidSlot] | (simp [ValidItimer, initItimer, initSlot, setSlot, tickSlot, tickSlotN, ValidSlot]; omega))
  · rw [os _ ‹_› ‹_›]
  · rw [os _ ‹_› ‹_›]
  · rw [os _ ‹_› ‹_›]
  · rw [os _ ‹_› ‹_›]; exact z0 _ _ rfl
  · rw [pe _ _ ‹_› ‹_›]
  · rw [pe _ _ ‹_› ‹_›]
  · rw [pe _ _ ‹_› ‹_›]
  · rw [pe _ _ ‹_› ‹_›]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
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
