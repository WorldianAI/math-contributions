/-
  AutoPrize (autoprize.org), problem linux-bpf-verifier-coerce-reg-size-law
  Accepted 2026-12-31, proof id 61276, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
--auto
theorem tb (x w i : Nat) : (x % 2 ^ w / 2 ^ i) % 2 = if i < w then (x / 2 ^ i) % 2 else 0 := by
  have h := Nat.testBit_mod_two_pow x w i
  have e : ∀ y : Nat, (y / 2 ^ i) % 2 = (y.testBit i).toNat := fun y => by rw [Nat.toNat_testBit]
  rw [e, e, h]; by_cases k : i < w
  · simp [k]
  · simp [k]
theorem v0 (v m w : Nat) (h : ValidTnum v m) : ValidTnum (v % 2 ^ w) (m % 2 ^ w) := by
  intro i; rw [tb, tb]; split
  · exact h i
  · exact fun _ => rfl
theorem i0 (x v m w : Nat) (h : InTnum x v m) : InTnum (x % 2 ^ w) (v % 2 ^ w) (m % 2 ^ w) := by
  intro i; rw [tb, tb, tb]; split
  · exact h i
  · exact fun _ => rfl
theorem s0 (a b c d w : Nat) (h : SubTnum a b c d) : SubTnum (a % 2 ^ w) (b % 2 ^ w) (c % 2 ^ w) (d % 2 ^ w) := by
  intro i; rw [tb, tb, tb, tb]; split
  · exact h i
  · exact fun _ => ⟨rfl, rfl⟩
theorem lp (z : Nat) : 0 < sizeLim z := Nat.two_pow_pos _
theorem ll (z : Nat) (h : ValidSize z) : sizeLim z < u64Lim := by rcases h with h | h | h <;> subst h <;> decide
theorem k5 (r : RegBounds) (z x : Nat) (h : ValidSize z) (k : InReg x r) : InReg (x % sizeLim z) (coerceRegToSize r z) := by
  have a := ll z h; have p := lp z; have q := Nat.mod_lt x p; obtain ⟨k1, k2, k3, k4⟩ := k
  unfold coerceRegToSize; (try dsimp only); split
  · rename_i l; have w : x % sizeLim z = x := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt k3 l)
    have i := i0 _ _ _ (8 * z) k4
    exact ⟨by omega, w.symm ▸ k2, w.symm ▸ k3, i⟩
  · exact ⟨by omega, Nat.zero_le _, by (try dsimp only); omega, i0 _ _ _ _ k4⟩
theorem k6 (r : RegBounds) (z : Nat) (v : ValidReg r) (h : ValidSize z) : ValidReg (coerceRegToSize r z) := by
  have a := ll z h; have p := lp z; obtain ⟨k1, k2, k3, k4, k5⟩ := v; have q1 := Nat.mod_lt r.tval p; have q2 := Nat.mod_lt r.tmask p
  unfold coerceRegToSize; (try dsimp only); split
  · exact ⟨k1, k2, by (try dsimp only); omega, by (try dsimp only); omega, v0 _ _ _ k5⟩
  · exact ⟨Nat.zero_le _, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, v0 _ _ _ k5⟩
theorem k7 (r1 r2 : RegBounds) (z : Nat) (h : SubReg r1 r2) : SubReg (coerceRegToSize r1 z) (coerceRegToSize r2 z) := by
  obtain ⟨a, b, c⟩ := h; have t := s0 _ _ _ _ (8 * z) c; have p := lp z
  unfold coerceRegToSize; (try dsimp only); split <;> split
  · exact ⟨a, b, t⟩
  · exact ⟨Nat.zero_le _, by (try dsimp only); omega, t⟩
  · omega
  · exact ⟨Nat.le_refl _, Nat.le_refl _, t⟩
theorem k8 (r : RegBounds) (z : Nat) (a : r.umax < sizeLim z) (b : r.tval < sizeLim z) (c : r.tmask < sizeLim z) : coerceRegToSize r z = r := by
  unfold coerceRegToSize; (try dsimp only); rw [if_pos a, Nat.mod_eq_of_lt b, Nat.mod_eq_of_lt c]

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | apply And.intro | intro _)
  · grind [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8]
  · (simp_all [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8]; done)
  · grind [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8]
  · grind [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8]
  · grind [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8]
  · grind [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8]
  · grind [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8]
  · grind [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8]
  · grind [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8]
  · grind [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8]
  · grind [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8]
  · grind [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8]
  · grind [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8]
  · grind [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8]
  · (simp_all [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8]; done)
  · (simp_all [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8]; done)
  · grind [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8]
  · grind [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8]
  · ((try simp only [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize]); (repeat' split) <;> first | done | assumption | omega | grind [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8] | (simp_all [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8]; done) | (simp_all [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8]; omega) | grind (splits := 20) [Option.isSome, u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8])
  · omega
  · omega
  · assumption
  · rfl
  · (simp_all [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8]; omega)
  · (simp_all [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8]; omega)
  · (simp_all [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8]; done)
  · (simp_all [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8]; done)
  · (simp_all [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8]; done)
  · (simp_all [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8]; omega)
  · (simp_all [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8]; omega)
  · (simp_all [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8]; done)
  · grind [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8]
  · grind [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8]
  · grind [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8]
  · grind [u64Lim, sizeLim, ValidSize, ValidTnum, InTnum, ValidReg, InReg, SubTnum, SubReg, coerceRegToSize, tb, v0, i0, s0, lp, ll, k5, k6, k7, k8]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
