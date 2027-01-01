/-
  AutoPrize (autoprize.org), problem linux-bpf-user-ringbuf-busy-wrap-law
  Accepted 2026-12-31, proof id 60187, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem pendingBytes_append (l m : List RingSample) : pendingBytes (l ++ m) = pendingBytes l + pendingBytes m := by
  induction l <;> first | grind [pendingBytes] | grind (splits := 20) [pendingBytes, Option.isSome]
theorem pendingBytes_app_add  (l m : List RingSample) : pendingBytes  (l ++ m) = pendingBytes  l + pendingBytes  m := by
  induction l <;> first | grind [pendingBytes] | grind (splits := 20) [pendingBytes, Option.isSome]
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
theorem pendingBytes_ml_hh  (l : List RingSample) (e : RingSample) (h : e ∈ l) : pendingBytes  [e] ≤ pendingBytes  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [pendingBytes]; omega
                    · have := ih g; simp only [pendingBytes] at *; omega
grind_pattern pendingBytes_ml_hh => pendingBytes  l, e ∈ l
--auto
theorem ri (x p : Nat) : ringIdx x (2 ^ p - 1) < 2 ^ p := by
  unfold ringIdx; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos p)
def WW (s : UserRingState) : Prop := 4 ≤ s.pow ∧ s.prodPos = s.consPos + pendingBytes s.pending ∧ s.prodPos - s.consPos ≤ 2 ^ s.pow
theorem wv (s : UserRingState) (h : WW s) : ValidUserRing s := ⟨h.1, by have := h.2.1; omega, h.2.1, h.2.2, ri _ _, ri _ _⟩
theorem dr (b : Nat) : ∀ s, WW s → WW (drainUpTo b s) ∧ s.consPos ≤ (drainUpTo b s).consPos ∧ s.prodPos ≤ (drainUpTo b s).prodPos := by
  induction b with
  | zero => exact fun s h => ⟨h, Nat.le_refl _, Nat.le_refl _⟩
  | succ b ih =>
    intro s h; simp only [drainUpTo]; split
    · exact ⟨h, Nat.le_refl _, Nat.le_refl _⟩
    · rename_i x r e
      have w : ∀ c d t, WW { s with consPos := s.consPos + sampleRecordSize x.hdr, pending := r, consumed := c, discarded := d, stoppedOnBusy := t } := by
        intro c d t; obtain ⟨h1, h2, h3⟩ := h; rw [e, pendingBytes] at h2; exact ⟨h1, by dsimp only; omega, by dsimp only; omega⟩
      split
      · exact ⟨h, Nat.le_refl _, Nat.le_refl _⟩
      · split
        · have q := ih _ (w s.consumed (s.discarded + 1) false); exact ⟨q.1, Nat.le_trans (Nat.le_add_right _ _) q.2.1, q.2.2⟩
        · have q := ih _ (w (s.consumed ++ [x.payloadId]) s.discarded false); exact ⟨q.1, Nat.le_trans (Nat.le_add_right _ _) q.2.1, q.2.2⟩
theorem dd (b : Nat) (s : UserRingState) (h : ValidUserRing s) : ValidUserRing (drainUpTo b s) := wv _ (dr b s ⟨h.1, h.2.2.1, h.2.2.2.1⟩).1
theorem cb (h : Nat) : sampleRecordSize (clearBusyBit h) = sampleRecordSize h := by
  unfold sampleRecordSize sampleLen clearBusyBit; rw [Nat.and_assoc, show (BPF_RINGBUF_DISCARD_BIT ||| BPF_RINGBUF_LEN_MASK) &&& BPF_RINGBUF_LEN_MASK = BPF_RINGBUF_LEN_MASK from by decide]
theorem bz (s : UserRingState) (x : RingSample) (r : List RingSample) (b : Nat) (h : 1 ≤ b) (e : s.pending = x :: r) (q : isBusy x.hdr = true) : drainUpTo b s = { s with stoppedOnBusy := true } := by
  cases b with
  | zero => omega
  | succ b => simp only [drainUpTo, e, q, if_true]
theorem mo (s : UserRingState) (op : UserRingOp) (h : ValidUserRing s) : s.consPos ≤ (stepUserRing s op).consPos ∧ s.prodPos ≤ (stepUserRing s op).prodPos := by
  cases op with
  | userReserve x => simp only [stepUserRing]; split
                     · exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩
                     · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | userCommitHead => simp only [stepUserRing]; split <;> exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | kernelDrain b => exact (dr b s ⟨h.1, h.2.2.1, h.2.2.2.1⟩).2
--nohint ri
--nohint WW
--nohint wv
--nohint dr
--nohint dd
--nohint cb
--nohint bz
--nohint mo

set_option maxHeartbeats 0 in
theorem step_ok (s : UserRingState) (op : UserRingOp) (h : ValidUserRing s) : ValidUserRing (stepUserRing s op) := by
  have hv0 := h
  simp only [ValidUserRing] at h
  cases op <;> (try simp only [stepUserRing]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidUserRing]); (repeat' apply And.intro)))
  · omega
  · omega
  · grind [BPF_RINGBUF_HDR_SZ, BPF_RINGBUF_LEN_MASK, sampleLen, sampleRecordSize, pendingBytes, pendingBytes_append, pendingBytes_app_add]
  · omega
  · omega
  · exact ri _ _
  · omega
  · omega
  · rename_i x r e; have q := h.2.2.1; rw [e] at q; simp only [pendingBytes] at q ⊢; rw [cb]; exact q
  · omega
  · omega
  · omega
  · exact (dd _ _ h).1
  · exact (dd _ _ h).2.1
  · exact (dd _ _ h).2.2.1
  · exact (dd _ _ h).2.2.2.1
  · exact ri _ _
  · exact ri _ _
theorem run_ok (ops : List UserRingOp) : ∀ s, ValidUserRing s → ValidUserRing (runUserRing s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (pow : Nat) : ValidUserRing (initUserRing pow) := by
  first | (simp [ValidUserRing, initUserRing, BPF_RINGBUF_HDR_SZ, BPF_RINGBUF_BUSY_BIT, BPF_RINGBUF_DISCARD_BIT, BPF_RINGBUF_LEN_MASK, isBusy, isDiscard, sampleLen, sampleRecordSize, clearBusyBit, ringIdx, pendingBytes, drainUpTo, pendingBytes_append, pendingBytes_app_add]; done) | grind [ValidUserRing, initUserRing, BPF_RINGBUF_HDR_SZ, BPF_RINGBUF_BUSY_BIT, BPF_RINGBUF_DISCARD_BIT, BPF_RINGBUF_LEN_MASK, isBusy, isDiscard, sampleLen, sampleRecordSize, clearBusyBit, ringIdx, pendingBytes, drainUpTo, pendingBytes_append, pendingBytes_app_add] | (simp [ValidUserRing, initUserRing, BPF_RINGBUF_HDR_SZ, BPF_RINGBUF_BUSY_BIT, BPF_RINGBUF_DISCARD_BIT, BPF_RINGBUF_LEN_MASK, isBusy, isDiscard, sampleLen, sampleRecordSize, clearBusyBit, ringIdx, pendingBytes, drainUpTo, pendingBytes_append, pendingBytes_app_add]; omega)
theorem reach_ok (pow : Nat) (ops : List UserRingOp) : ValidUserRing (runUserRing (initUserRing pow) ops) := run_ok ops _ (init_ok pow)
grind_pattern reach_ok => runUserRing (initUserRing pow) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidUserRing, initUserRing, BPF_RINGBUF_HDR_SZ, BPF_RINGBUF_BUSY_BIT, BPF_RINGBUF_DISCARD_BIT, BPF_RINGBUF_LEN_MASK, isBusy, isDiscard, sampleLen, sampleRecordSize, clearBusyBit, ringIdx, pendingBytes, drainUpTo, pendingBytes_append, pendingBytes_app_add]; done) | grind [ValidUserRing, initUserRing, BPF_RINGBUF_HDR_SZ, BPF_RINGBUF_BUSY_BIT, BPF_RINGBUF_DISCARD_BIT, BPF_RINGBUF_LEN_MASK, isBusy, isDiscard, sampleLen, sampleRecordSize, clearBusyBit, ringIdx, pendingBytes, drainUpTo, pendingBytes_append, pendingBytes_app_add] | (simp [ValidUserRing, initUserRing, BPF_RINGBUF_HDR_SZ, BPF_RINGBUF_BUSY_BIT, BPF_RINGBUF_DISCARD_BIT, BPF_RINGBUF_LEN_MASK, isBusy, isDiscard, sampleLen, sampleRecordSize, clearBusyBit, ringIdx, pendingBytes, drainUpTo, pendingBytes_append, pendingBytes_app_add]; omega))
  · (simp_all [BPF_RINGBUF_HDR_SZ, BPF_RINGBUF_BUSY_BIT, BPF_RINGBUF_DISCARD_BIT, BPF_RINGBUF_LEN_MASK, isBusy, isDiscard, sampleLen, sampleRecordSize, clearBusyBit, ringIdx, pendingBytes, initUserRing, drainUpTo, stepUserRing, runUserRing, ValidUserRing, wRingOps, pendingBytes_append, pendingBytes_app_add]; done)
  · exact ri _ _
  · (simp_all [BPF_RINGBUF_HDR_SZ, BPF_RINGBUF_BUSY_BIT, BPF_RINGBUF_DISCARD_BIT, BPF_RINGBUF_LEN_MASK, isBusy, isDiscard, sampleLen, sampleRecordSize, clearBusyBit, ringIdx, pendingBytes, initUserRing, drainUpTo, stepUserRing, runUserRing, ValidUserRing, wRingOps, pendingBytes_append, pendingBytes_app_add]; done)
  · rename_i s x r b h g e q; show (drainUpTo b s).consPos = _; rw [bz s x r b g e q]
  · rename_i s x r b h g e q; show (drainUpTo b s).pending = _; rw [bz s x r b g e q]; exact e
  · rename_i s x r b h g e q; show (drainUpTo b s).consumed = _; rw [bz s x r b g e q]
  · rename_i s x r b h g e q; show (drainUpTo b s).stoppedOnBusy = _; rw [bz s x r b g e q]
  · (simp_all [BPF_RINGBUF_HDR_SZ, BPF_RINGBUF_BUSY_BIT, BPF_RINGBUF_DISCARD_BIT, BPF_RINGBUF_LEN_MASK, isBusy, isDiscard, sampleLen, sampleRecordSize, clearBusyBit, ringIdx, pendingBytes, initUserRing, drainUpTo, stepUserRing, runUserRing, ValidUserRing, wRingOps, pendingBytes_append, pendingBytes_app_add]; done)
  · (simp_all [BPF_RINGBUF_HDR_SZ, BPF_RINGBUF_BUSY_BIT, BPF_RINGBUF_DISCARD_BIT, BPF_RINGBUF_LEN_MASK, isBusy, isDiscard, sampleLen, sampleRecordSize, clearBusyBit, ringIdx, pendingBytes, initUserRing, drainUpTo, stepUserRing, runUserRing, ValidUserRing, wRingOps, pendingBytes_append, pendingBytes_app_add]; done)
  · (simp_all [BPF_RINGBUF_HDR_SZ, BPF_RINGBUF_BUSY_BIT, BPF_RINGBUF_DISCARD_BIT, BPF_RINGBUF_LEN_MASK, isBusy, isDiscard, sampleLen, sampleRecordSize, clearBusyBit, ringIdx, pendingBytes, initUserRing, drainUpTo, stepUserRing, runUserRing, ValidUserRing, wRingOps, pendingBytes_append, pendingBytes_app_add]; done)
  · (simp_all [BPF_RINGBUF_HDR_SZ, BPF_RINGBUF_BUSY_BIT, BPF_RINGBUF_DISCARD_BIT, BPF_RINGBUF_LEN_MASK, isBusy, isDiscard, sampleLen, sampleRecordSize, clearBusyBit, ringIdx, pendingBytes, initUserRing, drainUpTo, stepUserRing, runUserRing, ValidUserRing, wRingOps, pendingBytes_append, pendingBytes_app_add]; done)
  · exact (mo _ _ (by assumption)).1
  · exact (mo _ _ (by assumption)).2
  · (with_reducible apply run_ok; first | (simp [ValidUserRing, initUserRing, BPF_RINGBUF_HDR_SZ, BPF_RINGBUF_BUSY_BIT, BPF_RINGBUF_DISCARD_BIT, BPF_RINGBUF_LEN_MASK, isBusy, isDiscard, sampleLen, sampleRecordSize, clearBusyBit, ringIdx, pendingBytes, drainUpTo, pendingBytes_append, pendingBytes_app_add]; done) | grind [ValidUserRing, initUserRing, BPF_RINGBUF_HDR_SZ, BPF_RINGBUF_BUSY_BIT, BPF_RINGBUF_DISCARD_BIT, BPF_RINGBUF_LEN_MASK, isBusy, isDiscard, sampleLen, sampleRecordSize, clearBusyBit, ringIdx, pendingBytes, drainUpTo, pendingBytes_append, pendingBytes_app_add] | (simp [ValidUserRing, initUserRing, BPF_RINGBUF_HDR_SZ, BPF_RINGBUF_BUSY_BIT, BPF_RINGBUF_DISCARD_BIT, BPF_RINGBUF_LEN_MASK, isBusy, isDiscard, sampleLen, sampleRecordSize, clearBusyBit, ringIdx, pendingBytes, drainUpTo, pendingBytes_append, pendingBytes_app_add]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidUserRing, initUserRing, BPF_RINGBUF_HDR_SZ, BPF_RINGBUF_BUSY_BIT, BPF_RINGBUF_DISCARD_BIT, BPF_RINGBUF_LEN_MASK, isBusy, isDiscard, sampleLen, sampleRecordSize, clearBusyBit, ringIdx, pendingBytes, drainUpTo, pendingBytes_append, pendingBytes_app_add]; done) | grind [ValidUserRing, initUserRing, BPF_RINGBUF_HDR_SZ, BPF_RINGBUF_BUSY_BIT, BPF_RINGBUF_DISCARD_BIT, BPF_RINGBUF_LEN_MASK, isBusy, isDiscard, sampleLen, sampleRecordSize, clearBusyBit, ringIdx, pendingBytes, drainUpTo, pendingBytes_append, pendingBytes_app_add] | (simp [ValidUserRing, initUserRing, BPF_RINGBUF_HDR_SZ, BPF_RINGBUF_BUSY_BIT, BPF_RINGBUF_DISCARD_BIT, BPF_RINGBUF_LEN_MASK, isBusy, isDiscard, sampleLen, sampleRecordSize, clearBusyBit, ringIdx, pendingBytes, drainUpTo, pendingBytes_append, pendingBytes_app_add]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
