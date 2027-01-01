/-
  AutoPrize (autoprize.org), problem linux-drivers-tty-ntty-canon-erase-ring-fsm
  Accepted 2026-12-31, proof id 59828, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
--w140
theorem gs (v : Option TtyChar) (l : List (Option TtyChar)) : ∀ p, (setSlot l p v).length = l.length ∧ ∀ q, getSlot (setSlot l p v) q = if q = p ∧ p < l.length then v else getSlot l q := by
  induction l with
  | nil => intro p; simp [setSlot, getSlot]
  | cons a t ih => intro p; cases p with
    | zero => refine ⟨rfl, fun q => ?_⟩; cases q <;> simp [setSlot, getSlot]
    | succ p => refine ⟨by simp [setSlot, (ih p).1], fun q => ?_⟩; cases q <;> simp [setSlot, getSlot, (ih p).2]
theorem mi (c i j : Nat) (h : i < j) (h2 : j - i < c) : i % c ≠ j % c := by
  intro e; have := Nat.sub_mod_eq_zero_of_mod_eq e.symm; rw [Nat.mod_eq_of_lt h2] at this; omega
theorem rr (l : List (Option TtyChar)) (c : Nat) : ∀ n b, (∀ i, b ≤ i → i < b + n → getSlot l (i % c) ≠ none) → (readRingRange l c b n).length = n := by
  intro n; induction n with
  | zero => intro b _; rfl
  | succ n ih => intro b h; have q := ih (b + 1) (fun i a b => h i (by omega) (by omega)); simp only [readRingRange]; split
                 · simp [q]
                 · rename_i e; exact absurd e (h b (Nat.le_refl _) (by omega))
theorem v1 (s : NttyState) (ch : TtyChar) (h : ValidNtty s) (c : s.readHead - s.readTail < s.bufCap) : ValidNtty { s with ring := setSlot s.ring (s.readHead % s.bufCap) (some ch), readHead := s.readHead + 1, canonHead := (if (!s.icanon || isLineBreak ch) = true then s.readHead + 1 else s.canonHead), charsReceived := s.charsReceived + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h; have q := gs (some ch) s.ring (s.readHead % s.bufCap)
  refine ⟨b1, q.1.trans b2, by dsimp only; split <;> omega, by dsimp only; split <;> omega, by dsimp only; omega, fun g => ?_, fun i h1 h2 => ?_, by dsimp only; omega⟩
  · dsimp only at g ⊢; simp [g]
  · dsimp only at h1 h2 ⊢; rw [q.2]; split
    · simp
    · rename_i d; refine b7 i h1 ?_; by_cases e : i = s.readHead
      · exact absurd ⟨by rw [e], by rw [b2]; exact Nat.mod_lt _ b1⟩ d
      · omega
theorem v2 (s : NttyState) (h : ValidNtty s) (c : (s.icanon && decide (s.canonHead < s.readHead)) = true) : ValidNtty { s with ring := setSlot s.ring ((s.readHead - 1) % s.bufCap) none, readHead := s.readHead - 1, charsErased := s.charsErased + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h; simp at c; have q := gs none s.ring ((s.readHead - 1) % s.bufCap)
  refine ⟨b1, q.1.trans b2, b3, by dsimp only; omega, by dsimp only; omega, fun g => ?_, fun i h1 h2 => ?_, by dsimp only; omega⟩
  · dsimp only at g; rw [c.1] at g; cases g
  · dsimp only at h1 h2 ⊢; rw [q.2, if_neg (fun e => mi s.bufCap i (s.readHead - 1) h2 (by omega) e.1)]; exact b7 i h1 (by omega)
theorem v3 (s : NttyState) (m : Nat) (h : ValidNtty s) (c : 0 < min m (s.canonHead - s.readTail)) : ValidNtty { s with readTail := s.readTail + min m (s.canonHead - s.readTail), delivered := s.delivered ++ readRingRange s.ring s.bufCap s.readTail (min m (s.canonHead - s.readTail)), linesDelivered := s.linesDelivered + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h; have q := rr s.ring s.bufCap (min m (s.canonHead - s.readTail)) s.readTail (fun i a b => b7 i a (by omega))
  exact ⟨b1, b2, by dsimp only; omega, b4, by dsimp only; omega, b6, fun i h1 h2 => b7 i (by dsimp only at h1; omega) h2, by simp only [List.length_append]; omega⟩
theorem v4 (s : NttyState) (e : Bool) (h : ValidNtty s) : ValidNtty { s with icanon := e, canonHead := (if e = true then s.canonHead else s.readHead) } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h; exact ⟨b1, b2, by dsimp only; split <;> omega, by dsimp only; split <;> omega, b5, fun g => by dsimp only at g ⊢; rw [g]; simp, b7, b8⟩
theorem step_ok (s : NttyState) (op : NttyOp) (h : ValidNtty s) : ValidNtty (stepNtty s op) := by
  cases op with
  | receiveChar c => simp only [stepNtty]; split
                     · exact v1 s _ h (by assumption)
                     · exact h
  | receiveErase => simp only [stepNtty]; split
                    · exact v2 s h (by assumption)
                    · exact h
  | readAvailable m => simp only [stepNtty]; split
                       · exact v3 s _ h (by assumption)
                       · exact h
  | setIcanon e => exact v4 s e h


theorem run_ok (ops : List NttyOp) : ∀ s, ValidNtty s → ValidNtty (runNtty s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) : ValidNtty (initNtty cap) := by
  first | (simp [ValidNtty, initNtty, isLineBreak, getSlot, setSlot, readRingRange, gs, mi, rr, v1, v2, v3, v4]; done) | grind [ValidNtty, initNtty, isLineBreak, getSlot, setSlot, readRingRange, gs, mi, rr, v1, v2, v3, v4] | (simp [ValidNtty, initNtty, isLineBreak, getSlot, setSlot, readRingRange, gs, mi, rr, v1, v2, v3, v4]; omega)
theorem reach_ok (cap : Nat) (ops : List NttyOp) : ValidNtty (runNtty (initNtty cap) ops) := run_ok ops _ (init_ok cap)
grind_pattern reach_ok => runNtty (initNtty cap) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · grind [ValidNtty, stepNtty, isLineBreak, getSlot, setSlot, readRingRange, gs, mi, rr, v1, v2, v3, v4]
  · (simp_all [isLineBreak, getSlot, setSlot, readRingRange, initNtty, stepNtty, runNtty, ValidNtty, nttyWitnessTrace, gs, mi, rr, v1, v2, v3, v4]; done)
  · (simp_all [isLineBreak, getSlot, setSlot, readRingRange, initNtty, stepNtty, runNtty, ValidNtty, nttyWitnessTrace, gs, mi, rr, v1, v2, v3, v4]; done)
  · (simp_all [isLineBreak, getSlot, setSlot, readRingRange, initNtty, stepNtty, runNtty, ValidNtty, nttyWitnessTrace, gs, mi, rr, v1, v2, v3, v4]; done)
  · (simp_all [isLineBreak, getSlot, setSlot, readRingRange, initNtty, stepNtty, runNtty, ValidNtty, nttyWitnessTrace, gs, mi, rr, v1, v2, v3, v4]; done)
  · (simp_all [isLineBreak, getSlot, setSlot, readRingRange, initNtty, stepNtty, runNtty, ValidNtty, nttyWitnessTrace, gs, mi, rr, v1, v2, v3, v4]; done)
  · (simp_all [isLineBreak, getSlot, setSlot, readRingRange, initNtty, stepNtty, runNtty, ValidNtty, nttyWitnessTrace, gs, mi, rr, v1, v2, v3, v4]; done)
  · grind [ValidNtty, stepNtty, isLineBreak, getSlot, setSlot, readRingRange, gs, mi, rr, v1, v2, v3, v4]
  · (simp_all [isLineBreak, getSlot, setSlot, readRingRange, initNtty, stepNtty, runNtty, ValidNtty, nttyWitnessTrace, gs, mi, rr, v1, v2, v3, v4]; done)
  · (simp_all [isLineBreak, getSlot, setSlot, readRingRange, initNtty, stepNtty, runNtty, ValidNtty, nttyWitnessTrace, gs, mi, rr, v1, v2, v3, v4]; done)
  · (simp_all [isLineBreak, getSlot, setSlot, readRingRange, initNtty, stepNtty, runNtty, ValidNtty, nttyWitnessTrace, gs, mi, rr, v1, v2, v3, v4]; done)
  · (simp_all [isLineBreak, getSlot, setSlot, readRingRange, initNtty, stepNtty, runNtty, ValidNtty, nttyWitnessTrace, gs, mi, rr, v1, v2, v3, v4]; done)
  · grind [ValidNtty, stepNtty, isLineBreak, getSlot, setSlot, readRingRange, gs, mi, rr, v1, v2, v3, v4]
  · grind [ValidNtty, stepNtty, isLineBreak, getSlot, setSlot, readRingRange, gs, mi, rr, v1, v2, v3, v4]
  · grind [ValidNtty, stepNtty, isLineBreak, getSlot, setSlot, readRingRange, gs, mi, rr, v1, v2, v3, v4]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
