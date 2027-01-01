/-
  AutoPrize (autoprize.org), problem linux-security-lockdown-monotonic-ratchet-fsm
  Accepted 2026-12-31, proof id 59710, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
--auto

theorem step_ok (s : LockdownState) (op : LockdownOp) (h : ValidLockdown s) : ValidLockdown (stepLockdown s op) := by
  simp only [ValidLockdown] at h
  cases op <;> (try simp only [stepLockdown]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidLockdown]); (repeat' apply And.intro) <;> first | omega | grind [ValidLockdown, levelRank, requiredLevel, reasonBlocked] | grind (splits := 20) [ValidLockdown, Option.isSome, levelRank, requiredLevel, reasonBlocked, cases LockdownLevel, cases LockdownReason] | (simp_all; done) | ((cases hq0 : s.bootLevel <;> cases hq1 : s.level) <;> simp_all [Option.isSome] <;> grind [ValidLockdown, levelRank, requiredLevel, reasonBlocked, cases LockdownLevel, cases LockdownReason]) | ((cases hq0 : s.bootLevel <;> cases hq1 : s.level) <;> grind [ValidLockdown, Option.isSome, levelRank, requiredLevel, reasonBlocked, cases LockdownLevel, cases LockdownReason]) | (simp_all [Option.isSome]; grind [levelRank, requiredLevel, reasonBlocked]) | grind (splits := 25) (ematch := 10) [ValidLockdown, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, levelRank, requiredLevel, reasonBlocked, cases LockdownLevel, cases LockdownReason]))
theorem run_ok (ops : List LockdownOp) : ∀ s, ValidLockdown s → ValidLockdown (runLockdown s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (boot : LockdownLevel) : ValidLockdown (initLockdown boot) := by
  first | (simp [ValidLockdown, initLockdown, levelRank, requiredLevel, reasonBlocked]; done) | grind [ValidLockdown, initLockdown, levelRank, requiredLevel, reasonBlocked] | (simp [ValidLockdown, initLockdown, levelRank, requiredLevel, reasonBlocked]; omega)
theorem reach_ok (boot : LockdownLevel) (ops : List LockdownOp) : ValidLockdown (runLockdown (initLockdown boot) ops) := run_ok ops _ (init_ok boot)
grind_pattern reach_ok => runLockdown (initLockdown boot) ops

theorem az2s (sz : LockdownState) (op : LockdownOp) (hv : ValidLockdown sz) (h : True) : (True) ∧ (levelRank sz.level ≤ levelRank (stepLockdown sz op).level) := by
  cases op <;> simp only [stepLockdown, ValidLockdown] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [levelRank, requiredLevel, reasonBlocked, initLockdown, stepLockdown, runLockdown, ValidLockdown, lockdownWitnessTrace] | (rename_i xx _; cases xx <;> simp_all [levelRank, requiredLevel, reasonBlocked, initLockdown, stepLockdown, runLockdown, ValidLockdown, lockdownWitnessTrace]; done) | (rename_i xx _ _; cases xx <;> simp_all [levelRank, requiredLevel, reasonBlocked, initLockdown, stepLockdown, runLockdown, ValidLockdown, lockdownWitnessTrace]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [levelRank, requiredLevel, reasonBlocked, initLockdown, stepLockdown, runLockdown, ValidLockdown, lockdownWitnessTrace]; done)
theorem az2 (opsz : List LockdownOp) : ∀ sz : LockdownState, ValidLockdown sz → (True) → levelRank sz.level ≤ levelRank (runLockdown sz opsz).level := by
  induction opsz with
  | nil => intro sz hv h; simp only [runLockdown, ValidLockdown] at * <;> first | (simp_all; done) | omega | grind | grind [levelRank, requiredLevel, reasonBlocked, initLockdown, stepLockdown, runLockdown, ValidLockdown, lockdownWitnessTrace]
  | cons op opsz ih =>
    intro sz hv h
    have h1 := az2s  sz op hv h
    have h2 := ih (stepLockdown sz op) (step_ok _ _ hv) h1.1
    have h3 := h1.2
    simp only [runLockdown] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az2s
--nohint az2
theorem lk (s : LockdownState) (op : LockdownOp) (h : s.level = .confidentiality) : (stepLockdown s op).level = .confidentiality := by
  obtain ⟨⟩ := s; dsimp only at h; subst h
  cases op with
  | setLockdown t => cases t <;> rfl
  | checkLockdown r => cases r <;> rfl
theorem lr (ops : List LockdownOp) : ∀ s : LockdownState, s.level = .confidentiality → (runLockdown s ops).level = .confidentiality := by
  induction ops with
  | nil => intro s h; exact h
  | cons o t ih => intro s h; exact ih _ (lk _ _ h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidLockdown, initLockdown, levelRank, requiredLevel, reasonBlocked]; done) | grind [ValidLockdown, initLockdown, levelRank, requiredLevel, reasonBlocked] | (simp [ValidLockdown, initLockdown, levelRank, requiredLevel, reasonBlocked]; omega))
  · ((try simp only [stepLockdown]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidLockdown, stepLockdown, levelRank, requiredLevel, reasonBlocked])
  · apply az2 <;> first | assumption | trivial | (simp_all; done) | grind
  · grind [ValidLockdown, stepLockdown, levelRank, requiredLevel, reasonBlocked]
  · grind [ValidLockdown, stepLockdown, levelRank, requiredLevel, reasonBlocked]
  · exact lr _ _ ‹_›
  · rw [lr _ _ ‹_›]; rename_i r _ _; cases r <;> rfl
  · grind (splits := 25) (ematch := 12) (gen := 12) [ValidLockdown, stepLockdown, Option.isSome, levelRank, requiredLevel, reasonBlocked, initLockdown, stepLockdown, runLockdown, ValidLockdown, lockdownWitnessTrace, cases LockdownLevel, cases LockdownReason]
  · (simp_all [levelRank, requiredLevel, reasonBlocked, initLockdown, stepLockdown, runLockdown, ValidLockdown, lockdownWitnessTrace]; done)
  · (simp_all [levelRank, requiredLevel, reasonBlocked, initLockdown, stepLockdown, runLockdown, ValidLockdown, lockdownWitnessTrace]; done)
  · (simp_all [levelRank, requiredLevel, reasonBlocked, initLockdown, stepLockdown, runLockdown, ValidLockdown, lockdownWitnessTrace]; done)
  · (simp_all [levelRank, requiredLevel, reasonBlocked, initLockdown, stepLockdown, runLockdown, ValidLockdown, lockdownWitnessTrace]; done)
  · grind (splits := 25) (ematch := 12) (gen := 12) [ValidLockdown, stepLockdown, Option.isSome, levelRank, requiredLevel, reasonBlocked, initLockdown, stepLockdown, runLockdown, ValidLockdown, lockdownWitnessTrace, cases LockdownLevel, cases LockdownReason]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
