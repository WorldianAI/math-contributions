/-
  AutoPrize (autoprize.org), problem linux-signal-pending-mask-sigkill-unblockable
  Accepted 2026-12-31, proof id 59857, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
--w143
theorem hb (m s : Nat) : hasBit m s = m.testBit (s - 1) := by
  unfold hasBit; rw [Nat.testBit, Nat.and_comm]; have : 1 &&& m >>> (s - 1) = (m >>> (s - 1)) % 2 := by rw [Nat.and_comm]; exact Nat.and_one_is_mod _
  rw [this]; have := Nat.mod_two_eq_zero_or_one (m >>> (s - 1)); rcases this with g | g <;> rw [g] <;> rfl
theorem cb : ∀ k m j : Nat, m.testBit k = true → (m - 2 ^ k).testBit j = (m.testBit j && j != k) := by
  intro k; induction k with
  | zero => intro m j h; simp at h; cases j with
    | zero => simp; omega
    | succ j => rw [Nat.testBit_succ, Nat.testBit_succ, show (m - 2 ^ 0) / 2 = m / 2 by simp; omega]; simp
  | succ k ih => intro m j h; rw [Nat.testBit_succ] at h; have g : 2 ^ k ≤ m / 2 := Nat.le_of_not_lt (fun z => by rw [Nat.testBit_lt_two_pow z] at h; cases h); have p : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
                 cases j with
                 | zero => simp only [Nat.testBit_zero]; rw [p, show (m - 2 * 2 ^ k) % 2 = m % 2 by omega]; simp
                 | succ j => rw [Nat.testBit_succ, Nat.testBit_succ, p, show (m - 2 * 2 ^ k) / 2 = m / 2 - 2 ^ k by omega, ih _ _ h]; simp
theorem cl (m a b : Nat) : hasBit (clearBit m a) b = (hasBit m b && b - 1 != a - 1) := by
  unfold clearBit; split
  · rename_i c; rw [hb] at c; rw [hb, hb, Nat.one_shiftLeft]; exact cb _ _ _ c
  · rename_i c; by_cases e : b - 1 = a - 1
    · rw [hb] at c ⊢; rw [e]; simpa using c
    · simp [e]
theorem sb (m a b : Nat) : hasBit (setBit m a) b = (hasBit m b || a - 1 == b - 1) := by
  rw [hb, hb]; unfold setBit; rw [Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_two_pow]; rfl
theorem pc (m n k : Nat) (hd : ∀ j, 1 ≤ j → j ≠ k → hasBit n j = hasBit m j) (a : hasBit m k = false) (b : hasBit n k = true) : ∀ r c, 1 ≤ c → popcountAux n c r = popcountAux m c r + (if c ≤ k ∧ k < c + r then 1 else 0) := by
  intro r; induction r with
  | zero => intro c _; simp only [popcountAux]; rw [if_neg (by omega)]
  | succ r ih => intro c hc; simp only [popcountAux]; rw [ih (c + 1) (by omega)]; by_cases e : c = k
                 · subst e; rw [a, b]; rw [if_neg (by omega : ¬ (c + 1 ≤ c ∧ c < c + 1 + r)), if_pos (by omega : c ≤ c ∧ c < c + (r + 1))]; simp; omega
                 · rw [hd c hc e]; by_cases z : c + 1 ≤ k ∧ k < c + 1 + r
                   · rw [if_pos z, if_pos (by omega : c ≤ k ∧ k < c + (r + 1))]; omega
                   · rw [if_neg z, if_neg (by omega : ¬ (c ≤ k ∧ k < c + (r + 1)))]; rfl
theorem ps (m k : Nat) (h1 : 1 ≤ k) (h2 : k ≤ 64) (h : hasBit m k = false) : popcount64 (setBit m k) = popcount64 m + 1 := by
  have := pc m (setBit m k) k (fun j a b => by rw [sb]; have : ¬ k - 1 = j - 1 := by omega
                                               simp [this]) h (by rw [sb]; simp) 64 1 (Nat.le_refl _)
  rw [if_pos (by omega)] at this; exact this
theorem pk (m k : Nat) (h1 : 1 ≤ k) (h2 : k ≤ 64) (h : hasBit m k = true) : popcount64 (clearBit m k) + 1 = popcount64 m := by
  have := pc (clearBit m k) m k (fun j a b => by rw [cl]; have : ¬ j - 1 = k - 1 := by omega
                                                 simp [this]) (by rw [cl]; simp) h 64 1 (Nat.le_refl _)
  rw [if_pos (by omega)] at this; exact this.symm
theorem nx (p b : Nat) : ∀ r c, (∀ k, nextDeliverableAux p b c r = some k → c ≤ k ∧ k < c + r ∧ hasBit p k = true ∧ hasBit b k = false ∧ ∀ j, c ≤ j → j < k → hasBit p j = false ∨ hasBit b j = true) ∧ ∀ k, c ≤ k → k < c + r → hasBit p k = true → hasBit b k = false → (nextDeliverableAux p b c r).isSome = true := by
  intro r; induction r with
  | zero => intro c; exact ⟨by simp [nextDeliverableAux], fun k _ _ => by omega⟩
  | succ r ih => intro c; obtain ⟨p1, p2⟩ := ih (c + 1); simp only [nextDeliverableAux]; split
                 · rename_i d; simp at d; exact ⟨fun k e => by cases e; exact ⟨Nat.le_refl _, by omega, d.1, d.2, fun j _ _ => by omega⟩, fun _ _ _ _ _ => rfl⟩
                 · rename_i d; refine ⟨fun k e => ?_, fun k h1 h2 h3 h4 => ?_⟩
                   · obtain ⟨q1, q2, q3, q4, q5⟩ := p1 k e; refine ⟨by omega, by omega, q3, q4, fun j a b' => ?_⟩
                     by_cases z : j = c
                     · rw [z]; simp only [Bool.and_eq_true, Bool.not_eq_true', not_and] at d; cases w : hasBit p c with
                       | false => exact Or.inl rfl
                       | true => exact Or.inr (by simpa using d w)
                     · exact q5 j (by omega) b'
                   · by_cases z : k = c
                     · rw [z] at h3 h4; simp [h3, h4] at d
                     · exact p2 k (by omega) (by omega) h3 h4
theorem step_ok (s : SigState) (op : SigOp) (h : ValidSig s) : ValidSig (stepSig s op) := by
  have hh := h; obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h
  cases op with
  | sendSignal k => simp only [stepSig]; split
                    · exact hh
                    · rename_i c; simp [validSigNum] at c; split
                      · exact hh
                      · rename_i d; split
                        · exact hh
                        · rename_i e; simp at d e; refine ⟨b1, b2, b3, b4, rfl, fun j h1 h2 h3 => ?_, by dsimp only; rw [ps _ _ (by omega) c.2 e]; omega⟩
                          dsimp only at h3 ⊢; rw [sb, b6 j h1 h2 h3]; have : ¬ k - 1 = j - 1 := fun z => by have : k = j := by omega
                                                                                                            subst this; rw [d] at h3; cases h3
                          simp [this]
  | setBlocked m => exact ⟨by simp [stepSig, sanitizeBlocked, cl], by simp [stepSig, sanitizeBlocked, cl], b3, b4, rfl, b6, b7⟩
  | setIgnore k i => simp only [stepSig]; split
                     · exact hh
                     · rename_i c; simp [validSigNum] at c; split
                       · refine ⟨b1, b2, by dsimp only; rw [sb, b3]; simp; omega, by dsimp only; rw [sb, b4]; simp; omega, rfl, fun j h1 h2 h3 => ?_, ?_⟩
                         · dsimp only at h3 ⊢; rw [cl]; by_cases z : j - 1 = k - 1
                           · simp [z]
                           · rw [sb] at h3; have : ¬ k - 1 = j - 1 := by omega
                             simp [this] at h3; rw [b6 j h1 h2 h3]; rfl
                         · dsimp only; by_cases z : hasBit s.pending k = true
                           · have := pk _ _ (by omega) (by omega) z; rw [if_pos z]; omega
                           · rw [if_neg z]; unfold clearBit; rw [if_neg z]; omega
                       · refine ⟨b1, b2, by dsimp only; rw [cl, b3]; rfl, by dsimp only; rw [cl, b4]; rfl, b5, fun j h1 h2 h3 => ?_, b7⟩
                         dsimp only at h3; rw [cl] at h3; simp at h3; exact b6 j h1 h2 h3.1
  | dequeueSignal => simp only [stepSig]; split
                     · exact hh
                     · rename_i k e; obtain ⟨q1, q2, q3, q4, _⟩ := (nx _ _ _ _).1 k e; have := pk _ _ q1 (by omega) q3
                       refine ⟨b1, b2, b3, b4, rfl, fun j h1 h2 h3 => ?_, by dsimp only; omega⟩
                       dsimp only at h3 ⊢; rw [cl, b6 j h1 h2 h3]; rfl

--nohint hb
--nohint cb
--nohint cl
--nohint sb
--nohint pc
--nohint ps
--nohint pk
--nohint nx
--nohint step_ok


theorem run_ok (ops : List SigOp) : ∀ s, ValidSig s → ValidSig (runSig s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidSig (initSig ) := by
  first | (simp [ValidSig, initSig, validSigNum, hasBit, setBit, clearBit, sanitizeBlocked, nextDeliverableAux, nextDeliverable, popcountAux, popcount64]; done) | grind [ValidSig, initSig, validSigNum, hasBit, setBit, clearBit, sanitizeBlocked, nextDeliverableAux, nextDeliverable, popcountAux, popcount64] | (simp [ValidSig, initSig, validSigNum, hasBit, setBit, clearBit, sanitizeBlocked, nextDeliverableAux, nextDeliverable, popcountAux, popcount64]; omega)
theorem reach_ok  (ops : List SigOp) : ValidSig (runSig (initSig ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runSig (initSig ) ops

theorem s9 (s : SigState) (h : ValidSig s) : (stepSig s (SigOp.sendSignal 9)).tifSigpending = true ∧ hasBit (stepSig s (SigOp.sendSignal 9)).pending 9 = true := by
  have v : validSigNum 9 = true := by decide
  simp only [stepSig, v, h.2.2.1, Bool.not_true, Bool.false_eq_true, if_false]; split
  · rename_i c; exact ⟨h.2.2.2.2.1.trans ((nx _ _ 64 1).2 9 (by omega) (by omega) c h.1), c⟩
  · have z : hasBit (setBit s.pending 9) 9 = true := by rw [sb]; simp
    exact ⟨(nx _ _ 64 1).2 9 (by omega) (by omega) z h.1, z⟩

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSig, initSig, validSigNum, hasBit, setBit, clearBit, sanitizeBlocked, nextDeliverableAux, nextDeliverable, popcountAux, popcount64]; done) | grind [ValidSig, initSig, validSigNum, hasBit, setBit, clearBit, sanitizeBlocked, nextDeliverableAux, nextDeliverable, popcountAux, popcount64] | (simp [ValidSig, initSig, validSigNum, hasBit, setBit, clearBit, sanitizeBlocked, nextDeliverableAux, nextDeliverable, popcountAux, popcount64]; omega))
  · rename_i s h
    exact (s9 s h).1
  · rename_i s h
    exact (s9 s h).2
  · rename_i p b k h
    exact ((nx p b 64 1).1 k h).1
  · rename_i p b k h
    have := ((nx p b 64 1).1 k h).2.1; omega
  · rename_i p b k h
    exact ((nx p b 64 1).1 k h).2.2.1
  · rename_i p b k h
    exact ((nx p b 64 1).1 k h).2.2.2.1
  · rename_i p b k h j h1 h2
    exact ((nx p b 64 1).1 k h).2.2.2.2 j h1 h2
  · grind [ValidSig, stepSig, validSigNum, hasBit, setBit, clearBit, sanitizeBlocked, nextDeliverableAux, nextDeliverable, popcountAux, popcount64]
  · grind [ValidSig, stepSig, validSigNum, hasBit, setBit, clearBit, sanitizeBlocked, nextDeliverableAux, nextDeliverable, popcountAux, popcount64]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validSigNum, hasBit, setBit, clearBit, sanitizeBlocked, nextDeliverableAux, nextDeliverable, popcountAux, popcount64])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [validSigNum, hasBit, setBit, clearBit, sanitizeBlocked, nextDeliverableAux, nextDeliverable, popcountAux, popcount64]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validSigNum, hasBit, setBit, clearBit, sanitizeBlocked, nextDeliverableAux, nextDeliverable, popcountAux, popcount64])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [validSigNum, hasBit, setBit, clearBit, sanitizeBlocked, nextDeliverableAux, nextDeliverable, popcountAux, popcount64]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validSigNum, hasBit, setBit, clearBit, sanitizeBlocked, nextDeliverableAux, nextDeliverable, popcountAux, popcount64])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [validSigNum, hasBit, setBit, clearBit, sanitizeBlocked, nextDeliverableAux, nextDeliverable, popcountAux, popcount64]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validSigNum, hasBit, setBit, clearBit, sanitizeBlocked, nextDeliverableAux, nextDeliverable, popcountAux, popcount64])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [validSigNum, hasBit, setBit, clearBit, sanitizeBlocked, nextDeliverableAux, nextDeliverable, popcountAux, popcount64]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
