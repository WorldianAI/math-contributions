/-
  AutoPrize (autoprize.org), problem linux-bpf-bloom-filter-khash-bit-fsm
  Accepted 2026-12-30, proof id 59605, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem set_mono (n x : Nat) (b : Nat → Bool) (i : Nat) (h : b i = true) : ∀ k, setHashBits n x k b i = true := by
  intro k; induction k <;> simp_all [setHashBits]
theorem peek_mono (n x : Nat) (b b' : Nat → Bool) (h : ∀ i, b i = true → b' i = true) : ∀ k, peekHashBits n x k b = true → peekHashBits n x k b' = true := by
  intro k; induction k <;> simp_all [peekHashBits]
theorem peek_set (n x : Nat) (b : Nat → Bool) : ∀ k, peekHashBits n x k (setHashBits n x k b) = true := by
  intro k
  induction k with
  | zero => rfl
  | succ j ih =>
    simp only [peekHashBits, Bool.and_eq_true]
    refine ⟨by simp [setHashBits], ?_⟩
    refine peek_mono _ _ _ _ ?_ j ih
    intro i hi; simp [setHashBits, hi]
theorem peek_set2 (n x y : Nat) (b : Nat → Bool) (k : Nat) (h : peekHashBits n y k b = true) : peekHashBits n y k (setHashBits n x k b) = true :=
  peek_mono _ _ _ _ (fun i hi => set_mono n x b i hi k) k h
--nohint peek_mono
theorem step_bits (s : BloomState) (op : BloomOp) (i : Nat) (h : s.bits i = true) : (stepBloom s op).bits i = true := by
  cases op <;> simp only [stepBloom] <;> first | exact h | exact set_mono _ _ _ _ h _
theorem run_bits (ops : List BloomOp) : ∀ s i, s.bits i = true → (runBloom s ops).bits i = true := by
  induction ops with
  | nil => intro s i h; exact h
  | cons a t ih => intro s i h; exact ih _ _ (step_bits s a i h)
theorem set_idem (n x : Nat) (b : Nat → Bool) (i : Nat) : ∀ k j, k ≤ j → setHashBits n x k (setHashBits n x j b) i = setHashBits n x j b i := by
  intro k
  induction k with
  | zero => intro j _; rfl
  | succ k ih =>
    intro j hj
    simp only [setHashBits]
    split
    · rename_i hi
      have hi : i = bloomHash n x k := by simpa using hi
      subst hi
      clear ih
      induction j with
      | zero => omega
      | succ j ihj =>
        simp only [setHashBits]
        split
        · rfl
        · rename_i hne
          have : k ≠ j := by intro e; subst e; simp at hne
          exact ihj (by omega)
    · exact ih j (by omega)
--nohint step_bits
--nohint run_bits
--nohint set_idem

theorem step_ok (s : BloomState) (op : BloomOp) (h : ValidBloom s) : ValidBloom (stepBloom s op) := by
  simp only [ValidBloom] at h
  cases op <;> (try simp only [stepBloom]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidBloom]); (repeat' apply And.intro) <;> first | omega | grind [ValidBloom, bloomHash, setHashBits, peekHashBits, set_mono, peek_set, peek_set2] | grind (splits := 20) [ValidBloom, Option.isSome, bloomHash, setHashBits, peekHashBits, set_mono, peek_set, peek_set2] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidBloom, bloomHash, setHashBits, peekHashBits, set_mono, peek_set, peek_set2]) | ((skip) <;> grind [ValidBloom, Option.isSome, bloomHash, setHashBits, peekHashBits, set_mono, peek_set, peek_set2]) | (simp_all [Option.isSome]; grind [bloomHash, setHashBits, peekHashBits, set_mono, peek_set, peek_set2]) | grind (splits := 25) (ematch := 10) [ValidBloom, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, bloomHash, setHashBits, peekHashBits, set_mono, peek_set, peek_set2]))
theorem run_ok (ops : List BloomOp) : ∀ s, ValidBloom s → ValidBloom (runBloom s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (k sz : Nat) : ValidBloom (initBloom k sz) := by
  first | (simp [ValidBloom, initBloom, bloomHash, setHashBits, peekHashBits, set_mono, peek_set, peek_set2]; done) | grind [ValidBloom, initBloom, bloomHash, setHashBits, peekHashBits, set_mono, peek_set, peek_set2] | (simp [ValidBloom, initBloom, bloomHash, setHashBits, peekHashBits, set_mono, peek_set, peek_set2]; omega)
theorem reach_ok (k sz : Nat) (ops : List BloomOp) : ValidBloom (runBloom (initBloom k sz) ops) := run_ok ops _ (init_ok k sz)
grind_pattern reach_ok => runBloom (initBloom k sz) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidBloom, initBloom, bloomHash, setHashBits, peekHashBits, set_mono, peek_set, peek_set2]; done) | grind [ValidBloom, initBloom, bloomHash, setHashBits, peekHashBits, set_mono, peek_set, peek_set2] | (simp [ValidBloom, initBloom, bloomHash, setHashBits, peekHashBits, set_mono, peek_set, peek_set2]; omega))
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runBloom, bloomHash, setHashBits, peekHashBits, set_mono, peek_set, peek_set2]
       | cons op t ih =>
         simp only [runBloom] at *
         have h1 := ih (stepBloom s op)
         cases op <;> simp only [stepBloom] at * <;> (repeat' split at *) <;> first | omega | grind [ValidBloom, bloomHash, setHashBits, peekHashBits, set_mono, peek_set, peek_set2])
  · (simp_all [bloomHash, setHashBits, peekHashBits, initBloom, stepBloom, runBloom, ValidBloom, bloomWitnessOps, set_mono, peek_set, peek_set2]; done)
  · rename_i s x ops
    exact peek_mono _ _ _ _ (fun i hi => run_bits ops _ i hi) _ (peek_set _ _ _ _)
  · exact Nat.mod_lt _ ‹_›
  · exact set_idem _ _ _ _ _ _ (Nat.le_refl _)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBloom]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [bloomHash, setHashBits, peekHashBits, set_mono, peek_set, peek_set2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBloom]) <;> (repeat' split) <;> first | rfl | grind [bloomHash, setHashBits, peekHashBits, set_mono, peek_set, peek_set2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBloom]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [bloomHash, setHashBits, peekHashBits, set_mono, peek_set, peek_set2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBloom]) <;> (repeat' split) <;> first | rfl | grind [bloomHash, setHashBits, peekHashBits, set_mono, peek_set, peek_set2]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
