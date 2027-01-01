/-
  AutoPrize (autoprize.org), problem linux-bpf-ringbuf-pos-busy-commit-fsm
  Accepted 2026-12-31, proof id 60235, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem updateHdr_len_le (pos : Nat) (asDiscard : Bool) (l : List RingRec) : (updateHdr pos asDiscard l).length ≤ l.length := by
  induction l <;> first | grind [updateHdr] | grind (splits := 20) [updateHdr, Option.isSome]
theorem updateHdr_len_eq (pos : Nat) (asDiscard : Bool) (l : List RingRec) : (updateHdr pos asDiscard l).length = l.length := by
  induction l <;> first | grind [updateHdr] | grind (splits := 20) [updateHdr, Option.isSome]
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
theorem nz (a : UInt32) : (a != 0) = (a.toNat != 0) := by
  by_cases h : a = 0
  · subst h; rfl
  · exact (bne_iff_ne.2 h).trans (bne_iff_ne.2 (fun e => h (UInt32.toNat_inj.1 e))).symm
theorem tn (l : Nat) (h : l < MAX_REC_LEN) : (UInt32.ofNat l).toNat = l := by
  have h : l < 1073741824 := h
  rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
theorem az (l n : Nat) (h : l < 2 ^ n) : l &&& 2 ^ n = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
  by_cases e : n = i
  · subst e; rw [Nat.testBit_lt_two_pow h]; rfl
  · rw [decide_eq_false e, Bool.and_false]
theorem b0 (l : Nat) (h : l < MAX_REC_LEN) : l &&& 2147483648 = 0 ∧ l &&& 1073741824 = 0 ∧ l &&& 1073741823 = l := by
  have h : l < 2 ^ 30 := h
  have c := Nat.and_two_pow_sub_one_eq_mod l 30; rw [Nat.mod_eq_of_lt h] at c
  exact ⟨az l 31 (Nat.lt_trans h (by decide)), az l 30 h, c⟩
theorem hx (l : Nat) (h : l < MAX_REC_LEN) (Y Z : UInt32) : ((UInt32.ofNat l ||| Y) &&& Z).toNat = (l &&& Z.toNat) ||| (Y.toNat &&& Z.toNat) := by
  rw [UInt32.toNat_and, UInt32.toNat_or, tn l h, Nat.and_or_distrib_right]
theorem hy (l : Nat) (h : l < MAX_REC_LEN) (Z : UInt32) : (UInt32.ofNat l &&& Z).toNat = l &&& Z.toNat := by
  rw [UInt32.toNat_and, tn l h]
theorem hs (l : Nat) (h : l < MAX_REC_LEN) : (isBusy (mkBusyHdr l) = true ∧ isDiscard (mkBusyHdr l) = false ∧ hdrLen (mkBusyHdr l) = l) ∧ (isBusy (mkCommitHdr l) = false ∧ isDiscard (mkCommitHdr l) = false ∧ hdrLen (mkCommitHdr l) = l) ∧ (isBusy (mkDiscardHdr l) = false ∧ isDiscard (mkDiscardHdr l) = true ∧ hdrLen (mkDiscardHdr l) = l) := by
  obtain ⟨a, b, c⟩ := b0 l h
  have B : BUSY_BIT.toNat = 2147483648 := rfl
  have E : DISCARD_BIT.toNat = 1073741824 := rfl
  have F : LEN_MASK.toNat = 1073741823 := rfl
  simp only [isBusy, isDiscard, hdrLen, mkBusyHdr, mkCommitHdr, mkDiscardHdr, nz, hx l h, hy l h, B, E, F, a, b, c]
  refine ⟨⟨by decide, by decide, ?_⟩, ⟨by decide, by decide, trivial⟩, ⟨by decide, by decide, ?_⟩⟩
  · rw [show 2147483648 &&& 1073741823 = 0 by decide]; exact Nat.or_zero _
  · rw [show 1073741824 &&& 1073741823 = 0 by decide]; exact Nat.or_zero _
theorem uc (p t : Nat) (d : Bool) (l : List RingRec) : ∀ c, chainValid c t l → chainValid c t (updateHdr p d l) := by
  induction l with
  | nil => exact fun _ h => h
  | cons r rs ih =>
    intro c h; have q := hs r.payloadLen h.2.2.1; simp only [updateHdr]; split
    · refine ⟨h.1, h.2.1, h.2.2.1, ?_, ?_, h.2.2.2.2.2⟩
      · cases d
        · exact q.2.1.2.2
        · exact q.2.2.2.2
      · cases d
        · show (!(isBusy (mkCommitHdr r.payloadLen) && isDiscard (mkCommitHdr r.payloadLen))) = true; rw [q.2.1.1]; rfl
        · show (!(isBusy (mkDiscardHdr r.payloadLen) && isDiscard (mkDiscardHdr r.payloadLen))) = true; rw [q.2.2.1]; rfl
    · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ih _ h.2.2.2.2.2⟩
theorem ca (n t : Nat) (a : 1 ≤ n) (b : n < MAX_REC_LEN) (l : List RingRec) : ∀ c, chainValid c t l → chainValid c (t + recStride n) (l ++ [{ pos := t, payloadLen := n, hdr := mkBusyHdr n }]) := by
  induction l with
  | nil => intro c h; have h : c = t := h; subst h; have q := (hs n b).1; exact ⟨rfl, a, b, q.2.2, by show (!(isBusy (mkBusyHdr n) && isDiscard (mkBusyHdr n))) = true; rw [q.2.1, Bool.and_false]; rfl, rfl⟩
  | cons r rs ih => intro c h; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ih _ h.2.2.2.2.2⟩
theorem cl (t : Nat) (l : List RingRec) : ∀ c, chainValid c t l → c ≤ t := by
  induction l with
  | nil => exact fun c h => Nat.le_of_eq h
  | cons r rs ih => exact fun c h => Nat.le_trans (Nat.le_add_right _ _) (ih _ h.2.2.2.2.2)
theorem cm (s : RingBufState) (r : RingRec) (rs : List RingRec) (h : ValidRingBuf s) (e : s.records = r :: rs) (x : r.hdr = mkBusyHdr r.payloadLen) : stepRing (stepRing s (.commit r.pos)) .consume = { s with consPos := s.consPos + recStride r.payloadLen, records := rs, committed := s.committed + 1 } ∧ stepRing (stepRing s (.discard r.pos)) .consume = { s with consPos := s.consPos + recStride r.payloadLen, records := rs, discarded := s.discarded + 1 } := by
  have c := h.2.2.2.2; rw [e] at c; have q := hs r.payloadLen c.2.2.1
  have z : ∀ d, updateHdr r.pos d (r :: rs) = { r with hdr := if d then mkDiscardHdr r.payloadLen else mkCommitHdr r.payloadLen } :: rs := by
    intro d; simp only [updateHdr, x, q.1.1, beq_self_eq_true, Bool.and_self, if_true]
  constructor
  · simp only [stepRing, e, z, Bool.false_eq_true, if_false, q.2.1.1, q.2.1.2.1]
  · simp only [stepRing, e, z, if_true, q.2.2.1, q.2.2.2.1, Bool.false_eq_true, if_false]
--nohint nz
--nohint tn
--nohint b0
--nohint hx
--nohint hy
--nohint hs
--nohint uc
--nohint ca
--nohint cl
--nohint cm

set_option maxHeartbeats 0 in
theorem step_ok (s : RingBufState) (op : RingOp) (h : ValidRingBuf s) : ValidRingBuf (stepRing s op) := by
  have hv0 := h
  simp only [ValidRingBuf] at h
  cases op <;> (try simp only [stepRing]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRingBuf]); (repeat' apply And.intro)))
  · omega
  · grind [HDR_SZ, MAX_REC_LEN, align8, recStride]
  · omega
  · grind [HDR_SZ, MAX_REC_LEN, align8, recStride]
  · rename_i z; simp only [Bool.and_eq_true, decide_eq_true_eq] at z; exact ca _ _ z.1.1 z.1.2 _ _ h.2.2.2.2
  · omega
  · omega
  · omega
  · omega
  · exact uc _ _ _ _ _ h.2.2.2.2
  · omega
  · omega
  · omega
  · omega
  · exact uc _ _ _ _ _ h.2.2.2.2
  · rename_i e _ _; have c := h.2.2.2.2; rw [e] at c; exact cl _ _ _ c.2.2.2.2.2
  · omega
  · grind [HDR_SZ, BUSY_BIT, DISCARD_BIT, align8, recStride, isBusy, isDiscard]
  · omega
  · grind [HDR_SZ, BUSY_BIT, DISCARD_BIT, align8, recStride, isBusy, isDiscard, chainValid]
  · rename_i e _ _; have c := h.2.2.2.2; rw [e] at c; exact cl _ _ _ c.2.2.2.2.2
  · omega
  · grind [HDR_SZ, BUSY_BIT, DISCARD_BIT, align8, recStride, isBusy, isDiscard]
  · omega
  · grind [HDR_SZ, BUSY_BIT, DISCARD_BIT, align8, recStride, isBusy, isDiscard, chainValid]
theorem run_ok (ops : List RingOp) : ∀ s, ValidRingBuf s → ValidRingBuf (runRing s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) : ValidRingBuf (initRing cap) := by
  first | (simp [ValidRingBuf, initRing, HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, updateHdr_len_le, updateHdr_len_eq, az]; done) | grind [ValidRingBuf, initRing, HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, updateHdr_len_le, updateHdr_len_eq, az] | (simp [ValidRingBuf, initRing, HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, updateHdr_len_le, updateHdr_len_eq, az]; omega)
theorem reach_ok (cap : Nat) (ops : List RingOp) : ValidRingBuf (runRing (initRing cap) ops) := run_ok ops _ (init_ok cap)
grind_pattern reach_ok => runRing (initRing cap) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · grind [ValidRingBuf, stepRing, HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, updateHdr_len_le, updateHdr_len_eq, az]
  · exact (hs _ (by assumption)).1.2.1
  · (rename_i s h; (skip) <;> simp_all [ValidRingBuf, stepRing, Option.isSome, HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, updateHdr_len_le, updateHdr_len_eq, az] <;> grind [HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, updateHdr_len_le, updateHdr_len_eq, az])
  · (rename_i s h; (skip) <;> simp_all [ValidRingBuf, stepRing, Option.isSome, HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, updateHdr_len_le, updateHdr_len_eq, az] <;> grind [HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, updateHdr_len_le, updateHdr_len_eq, az])
  · (rename_i s h; (skip) <;> simp_all [ValidRingBuf, stepRing, Option.isSome, HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, updateHdr_len_le, updateHdr_len_eq, az] <;> grind [HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, updateHdr_len_le, updateHdr_len_eq, az])
  · (rename_i s h; (skip) <;> simp_all [ValidRingBuf, stepRing, Option.isSome, HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, updateHdr_len_le, updateHdr_len_eq, az] <;> grind [HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, updateHdr_len_le, updateHdr_len_eq, az])
  · exact (hs _ (by assumption)).2.2.1
  · grind [ValidRingBuf, stepRing, HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, updateHdr_len_le, updateHdr_len_eq, az]
  · (rename_i s h; (skip) <;> simp_all [ValidRingBuf, stepRing, Option.isSome, HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, updateHdr_len_le, updateHdr_len_eq, az] <;> grind [HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, updateHdr_len_le, updateHdr_len_eq, az])
  · (with_reducible apply run_ok; first | (simp [ValidRingBuf, initRing, HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, updateHdr_len_le, updateHdr_len_eq, az]; done) | grind [ValidRingBuf, initRing, HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, updateHdr_len_le, updateHdr_len_eq, az] | (simp [ValidRingBuf, initRing, HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, updateHdr_len_le, updateHdr_len_eq, az]; omega))
  · (simp_all [HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, initRing, stepRing, runRing, ValidRingBuf, ringWitnessOps, updateHdr_len_le, updateHdr_len_eq, az]; done)
  · (rename_i s h; (skip) <;> simp_all [ValidRingBuf, stepRing, Option.isSome, HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, updateHdr_len_le, updateHdr_len_eq, az] <;> grind [HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, updateHdr_len_le, updateHdr_len_eq, az])
  · exact congrArg RingBufState.records (cm _ _ _ (by assumption) (by assumption) (by assumption)).1
  · exact congrArg RingBufState.committed (cm _ _ _ (by assumption) (by assumption) (by assumption)).1
  · rename_i s r rs a b c; exact (congrArg RingBufState.discarded (cm s r rs a b c).1).trans rfl
  · exact congrArg RingBufState.consPos (cm _ _ _ (by assumption) (by assumption) (by assumption)).2
  · exact congrArg RingBufState.records (cm _ _ _ (by assumption) (by assumption) (by assumption)).2
  · grind [ValidRingBuf, stepRing, HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, updateHdr_len_le, updateHdr_len_eq, az]
  · exact congrArg RingBufState.discarded (cm _ _ _ (by assumption) (by assumption) (by assumption)).2
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRing]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, updateHdr_len_le, updateHdr_len_eq, az])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRing]) <;> (repeat' split) <;> first | rfl | grind [HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, updateHdr_len_le, updateHdr_len_eq, az]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRing]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, updateHdr_len_le, updateHdr_len_eq, az])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRing]) <;> (repeat' split) <;> first | rfl | grind [HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, updateHdr_len_le, updateHdr_len_eq, az]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRing]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, updateHdr_len_le, updateHdr_len_eq, az])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRing]) <;> (repeat' split) <;> first | rfl | grind [HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, updateHdr_len_le, updateHdr_len_eq, az]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRing]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, updateHdr_len_le, updateHdr_len_eq, az])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRing]) <;> (repeat' split) <;> first | rfl | grind [HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, updateHdr_len_le, updateHdr_len_eq, az]))
  · (with_reducible apply run_ok; first | (simp [ValidRingBuf, initRing, HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, updateHdr_len_le, updateHdr_len_eq, az]; done) | grind [ValidRingBuf, initRing, HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, updateHdr_len_le, updateHdr_len_eq, az] | (simp [ValidRingBuf, initRing, HDR_SZ, BUSY_BIT, DISCARD_BIT, LEN_MASK, MAX_REC_LEN, align8, recStride, mkBusyHdr, mkCommitHdr, mkDiscardHdr, isBusy, isDiscard, hdrLen, updateHdr, chainValid, updateHdr_len_le, updateHdr_len_eq, az]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
