/-
  AutoPrize (autoprize.org), problem linux-net-ipv4-tcp-tso-split-seq-sndwnd-clamp
  Accepted 2026-12-31, proof id 61256, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem segSumLen_append (l m : List TcpSeg) : segSumLen (l ++ m) = segSumLen l + segSumLen m := by
  induction l <;> first | grind [segSumLen] | grind (splits := 20) [segSumLen, Option.isSome]
theorem skbSumLen_append (l m : List TcpSkb) : skbSumLen (l ++ m) = skbSumLen l + skbSumLen m := by
  induction l <;> first | grind [skbSumLen] | grind (splits := 20) [skbSumLen, Option.isSome]
theorem segSumLen_app_add  (l m : List TcpSeg) : segSumLen  (l ++ m) = segSumLen  l + segSumLen  m := by
  induction l <;> first | grind [segSumLen] | grind (splits := 20) [segSumLen, Option.isSome]
theorem skbSumLen_app_add  (l m : List TcpSkb) : skbSumLen  (l ++ m) = skbSumLen  l + skbSumLen  m := by
  induction l <;> first | grind [skbSumLen] | grind (splits := 20) [skbSumLen, Option.isSome]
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
theorem segSumLen_ml_hh  (l : List TcpSeg) (e : TcpSeg) (h : e ∈ l) : segSumLen  [e] ≤ segSumLen  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [segSumLen]; omega
                    · have := ih g; simp only [segSumLen] at *; omega
grind_pattern segSumLen_ml_hh => segSumLen  l, e ∈ l
theorem skbSumLen_ml_hh  (l : List TcpSkb) (e : TcpSkb) (h : e ∈ l) : skbSumLen  [e] ≤ skbSumLen  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [skbSumLen]; omega
                    · have := ih g; simp only [skbSumLen] at *; omega
grind_pattern skbSumLen_ml_hh => skbSumLen  l, e ∈ l
--auto
theorem sp (m : Nat) (hm : m ≥ 1) (f : Nat) : ∀ q r, r ≤ f * m → segSumLen (splitChunks f q r m) = r ∧ segsContiguous q (splitChunks f q r m) ∧ ∀ x ∈ splitChunks f q r m, 1 ≤ x.len ∧ x.len ≤ m := by
  induction f with
  | zero => intro q r h; rw [Nat.zero_mul] at h; exact ⟨(Nat.le_zero.1 h).symm, trivial, fun x m => (by cases m)⟩
  | succ f ih =>
    intro q r h; simp only [splitChunks]; split
    · rename_i z; have z : r = 0 := by simpa using z
      exact ⟨z.symm, trivial, fun x m => (by cases m)⟩
    · rename_i z; have z : r ≠ 0 := by simpa using z
      have a : Nat.min r m ≤ r := Nat.min_le_left r m
      have b : Nat.min r m ≤ m := Nat.min_le_right r m
      have c : 1 ≤ Nat.min r m := Nat.le_min.2 ⟨Nat.pos_of_ne_zero z, hm⟩
      have d : r - Nat.min r m ≤ f * m := by
        rw [Nat.add_mul, Nat.one_mul] at h; rcases Nat.le_total r m with l | l
        · rw [show Nat.min r m = r from Nat.min_eq_left l]; omega
        · rw [show Nat.min r m = m from Nat.min_eq_right l]; omega
      obtain ⟨i1, i2, i3⟩ := ih (q + Nat.min r m) _ d
      refine ⟨by simp only [segSumLen]; omega, ⟨rfl, rfl, i2⟩, fun x mx => ?_⟩
      rcases List.mem_cons.1 mx with e | e
      · rw [e]; exact ⟨c, b⟩
      · exact i3 x e
theorem ts (q l m : Nat) (hm : m ≥ 1) : segSumLen (tsoSplit q l m) = l ∧ segsContiguous q (tsoSplit q l m) ∧ ∀ x ∈ tsoSplit q l m, 1 ≤ x.len ∧ x.len ≤ m := by
  unfold tsoSplit; rw [if_neg (by simp; omega)]; refine sp m hm _ q l ?_
  have a := Nat.div_add_mod l m; have b := Nat.mod_lt l hm; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
theorem sa (a b : List TcpSeg) : segSumLen (a ++ b) = segSumLen a + segSumLen b := by
  induction a with
  | nil => simp [segSumLen]
  | cons x t ih => simp only [List.cons_append, segSumLen, ih]; omega
theorem sc (a b : List TcpSeg) (q : Nat) (h : segsContiguous q a) (g : segsContiguous (q + segSumLen a) b) : segsContiguous q (a ++ b) := by
  induction a generalizing q with
  | nil => exact g
  | cons x t ih => obtain ⟨h1, h2, h3⟩ := h; refine ⟨h1, h2, ih _ h3 ?_⟩
                   simp only [segSumLen] at g; rw [show x.endSeq + segSumLen t = q + (x.len + segSumLen t) from by omega]; exact g
theorem ka (a : List TcpSkb) (k : TcpSkb) : skbSumLen (a ++ [k]) = skbSumLen a + k.len := by
  induction a with
  | nil => simp [skbSumLen]
  | cons x t ih => simp only [List.cons_append, skbSumLen, ih]; omega
theorem kc (a : List TcpSkb) (k : TcpSkb) (q : Nat) (h : skbsContiguous q a) (g : k.seq = q + skbSumLen a) (l : k.len ≥ 1) : skbsContiguous q (a ++ [k]) := by
  induction a generalizing q with
  | nil => exact ⟨g, l, trivial⟩
  | cons x t ih => obtain ⟨h1, h2, h3⟩ := h; refine ⟨h1, h2, ih _ h3 ?_⟩; simp only [skbSumLen] at g; omega
theorem xm (s : TcpTsoState) (h : ValidTcpTso s) (q n : Nat) (e : q = s.sndNxt) (Q : List TcpSkb) (b : Nat) (f : Nat) (h2 : s.sndNxt + n ≤ s.sndUna + s.sndWnd) (h3 : s.sndNxt + n ≤ s.writeSeq) (h4 : skbSumLen Q = s.writeSeq - (s.sndNxt + n)) (h5 : skbsContiguous (s.sndNxt + n) Q) :
    ValidTcpTso { s with writeQueue := Q, xmitLog := s.xmitLog ++ tsoSplit q n s.mssNow, sndNxt := s.sndNxt + n, fragSplits := f, wndBlocked := b } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h; obtain ⟨t1, t2, t3⟩ := ts q n s.mssNow a1
  refine ⟨a1, a2, Nat.le_trans a3 (Nat.le_add_right _ _), h3, h2, by (try dsimp only); rw [sa, t1, a6], h4, sc _ _ _ a8 (by rw [a6, Nat.zero_add, ← e]; exact t2), h5, fun x m => ?_⟩
  rcases List.mem_append.1 m with m | m
  · exact a10 x m
  · exact t3 x m
theorem ini (m g i : Nat) : ValidTcpTso (initTcpTso m g i) := ⟨Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_refl _, Nat.le_refl _, Nat.zero_le _, rfl, rfl, trivial, trivial, fun x m => (by cases m)⟩
theorem step_ok (s : TcpTsoState) (o : TcpTsoOp) (h : ValidTcpTso s) : ValidTcpTso (stepTcpTso s o) := by
  have ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h
  cases o with
  | enqueueData l =>
    simp only [stepTcpTso]; split
    · exact h
    · rename_i z; have z : l ≠ 0 := by simpa using z
      exact ⟨a1, a2, a3, by (try dsimp only); omega, a5, a6, by (try dsimp only); rw [ka]; (try dsimp only); omega, a8, kc _ _ _ a9 (by (try dsimp only); omega) (Nat.pos_of_ne_zero z), a10⟩
  | xmitNext =>
    simp only [stepTcpTso]; split
    · exact h
    · rename_i k r e; rw [e] at a7 a9; simp only [skbSumLen] at a7; obtain ⟨b1, b2, b3⟩ := a9; split
      · exact h
      · have c1 : Nat.min (s.sndUna + s.sndWnd - s.sndNxt) (s.mssNow * s.tsoMaxSegs) ≤ s.sndUna + s.sndWnd - s.sndNxt := Nat.min_le_left _ _
        generalize Nat.min (s.sndUna + s.sndWnd - s.sndNxt) (s.mssNow * s.tsoMaxSegs) = L at *
        have c2 : Nat.min k.len L ≤ k.len := Nat.min_le_left _ _
        have c3 : Nat.min k.len L ≤ L := Nat.min_le_right _ _
        generalize Nat.min k.len L = n at *; split
        · refine xm s h _ n b1 _ _ _ (by omega) (by omega) (by simp only [skbSumLen]; omega) ⟨by (try dsimp only); omega, by (try dsimp only); omega, ?_⟩
          (try dsimp only); rw [show k.seq + n + (k.len - n) = k.seq + k.len from by omega]; exact b3
        · have : n = k.len := by omega
          refine xm s h _ n b1 _ _ _ (by omega) (by omega) (by omega) ?_; rw [this, ← b1]; exact b3
  | recvAck a w =>
    simp only [stepTcpTso]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at z
      have k : s.sndNxt - a ≤ Nat.max w (s.sndNxt - a) := Nat.le_max_right _ _
      exact ⟨a1, a2, by (try dsimp only); omega, a4, by (try dsimp only); omega, a6, a7, a8, a9, a10⟩
--nohint sp
--nohint ts
--nohint sa
--nohint sc
--nohint ka
--nohint kc
--nohint xm
--nohint ini



theorem run_ok (ops : List TcpTsoOp) : ∀ s, ValidTcpTso s → ValidTcpTso (runTcpTso s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (mss maxSegs initWnd : Nat) : ValidTcpTso (initTcpTso mss maxSegs initWnd) := by
  first | (simp [ValidTcpTso, initTcpTso, splitChunks, tsoSplit, segSumLen, skbSumLen, segsContiguous, skbsContiguous, segSumLen_append, skbSumLen_append, segSumLen_app_add, skbSumLen_app_add]; done) | grind [ValidTcpTso, initTcpTso, splitChunks, tsoSplit, segSumLen, skbSumLen, segsContiguous, skbsContiguous, segSumLen_append, skbSumLen_append, segSumLen_app_add, skbSumLen_app_add] | (simp [ValidTcpTso, initTcpTso, splitChunks, tsoSplit, segSumLen, skbSumLen, segsContiguous, skbsContiguous, segSumLen_append, skbSumLen_append, segSumLen_app_add, skbSumLen_app_add]; omega)
theorem reach_ok (mss maxSegs initWnd : Nat) (ops : List TcpTsoOp) : ValidTcpTso (runTcpTso (initTcpTso mss maxSegs initWnd) ops) := run_ok ops _ (init_ok mss maxSegs initWnd)
grind_pattern reach_ok => runTcpTso (initTcpTso mss maxSegs initWnd) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i h; exact (ts _ _ _ h).1
  · rename_i h; exact (ts _ _ _ h).2.1
  · rename_i h x m; exact ((ts _ _ _ h).2.2 x m).1
  · rename_i h x m; exact ((ts _ _ _ h).2.2 x m).2
  · exact run_ok _ _ (ini _ _ _)
  · (simp_all [splitChunks, tsoSplit, segSumLen, skbSumLen, segsContiguous, skbsContiguous, initTcpTso, stepTcpTso, runTcpTso, ValidTcpTso, tcpTsoWitness, segSumLen_append, skbSumLen_append, segSumLen_app_add, skbSumLen_app_add]; done)
  · (simp_all [splitChunks, tsoSplit, segSumLen, skbSumLen, segsContiguous, skbsContiguous, initTcpTso, stepTcpTso, runTcpTso, ValidTcpTso, tcpTsoWitness, segSumLen_append, skbSumLen_append, segSumLen_app_add, skbSumLen_app_add]; done)
  · (simp_all [splitChunks, tsoSplit, segSumLen, skbSumLen, segsContiguous, skbsContiguous, initTcpTso, stepTcpTso, runTcpTso, ValidTcpTso, tcpTsoWitness, segSumLen_append, skbSumLen_append, segSumLen_app_add, skbSumLen_app_add]; done)
  · (simp_all [splitChunks, tsoSplit, segSumLen, skbSumLen, segsContiguous, skbsContiguous, initTcpTso, stepTcpTso, runTcpTso, ValidTcpTso, tcpTsoWitness, segSumLen_append, skbSumLen_append, segSumLen_app_add, skbSumLen_app_add]; done)
  · grind [ValidTcpTso, stepTcpTso, splitChunks, tsoSplit, segSumLen, skbSumLen, segsContiguous, skbsContiguous, segSumLen_append, skbSumLen_append, segSumLen_app_add, skbSumLen_app_add]
  · grind [ValidTcpTso, stepTcpTso, splitChunks, tsoSplit, segSumLen, skbSumLen, segsContiguous, skbsContiguous, segSumLen_append, skbSumLen_append, segSumLen_app_add, skbSumLen_app_add]
  · grind [ValidTcpTso, stepTcpTso, splitChunks, tsoSplit, segSumLen, skbSumLen, segsContiguous, skbsContiguous, segSumLen_append, skbSumLen_append, segSumLen_app_add, skbSumLen_app_add]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
