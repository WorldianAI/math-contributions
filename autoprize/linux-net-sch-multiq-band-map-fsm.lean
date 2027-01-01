/-
  AutoPrize (autoprize.org), problem linux-net-sch-multiq-band-map-fsm
  Accepted 2026-12-31, proof id 60207, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumBandBytes_append (l m : List MqPkt) : sumBandBytes (l ++ m) = sumBandBytes l + sumBandBytes m := by
  induction l <;> first | grind [sumBandBytes] | grind (splits := 20) [sumBandBytes, Option.isSome]
theorem allValidBandPkts_cat (k : Nat) (l m : List MqPkt) : allValidBandPkts k (l ++ m) ↔ allValidBandPkts k l ∧ allValidBandPkts k m := by
  induction l <;> first | grind [allValidBandPkts] | grind (splits := 20) [allValidBandPkts, Option.isSome]
theorem allValidBandPkts_ge_band (k : Nat) (l : List MqPkt) (e : MqPkt) (h : allValidBandPkts k l) (hm : e ∈ l) : k ≤ e.band := by
  induction l <;> first | grind [allValidBandPkts] | grind (splits := 20) [allValidBandPkts, Option.isSome]
theorem allValidBandPkts_gp (b : Nat) (l : List MqPkt) : allValidBandPkts b l ↔ ∀ x ∈ l, (1 ≤ x.bytes ∧ x.band = b) := by
  induction l <;> first | grind [allValidBandPkts] | grind (splits := 20) [allValidBandPkts, Option.isSome]
theorem sumBandBytes_app_add  (l m : List MqPkt) : sumBandBytes  (l ++ m) = sumBandBytes  l + sumBandBytes  m := by
  induction l <;> first | grind [sumBandBytes] | grind (splits := 20) [sumBandBytes, Option.isSome]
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
theorem sumBandBytes_ml_hh  (l : List MqPkt) (e : MqPkt) (h : e ∈ l) : sumBandBytes  [e] ≤ sumBandBytes  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumBandBytes]; omega
                    · have := ih g; simp only [sumBandBytes] at *; omega
grind_pattern sumBandBytes_ml_hh => sumBandBytes  l, e ∈ l
--auto
theorem u0 (p : MqPkt) (b : List MqPkt) (t : List (List MqPkt)) : pushBandAt 0 p (b :: t) = (b ++ [p]) :: t := rfl
theorem u1 (n : Nat) (p : MqPkt) (b : List MqPkt) (t : List (List MqPkt)) : pushBandAt (n + 1) p (b :: t) = b :: pushBandAt n p t := rfl
theorem g0 (b : List MqPkt) (t : List (List MqPkt)) : getBandAt 0 (b :: t) = b := rfl
theorem g1 (n : Nat) (b : List MqPkt) (t : List (List MqPkt)) : getBandAt (n + 1) (b :: t) = getBandAt n t := rfl
theorem sb (l : List MqPkt) (p : MqPkt) : sumBandBytes (l ++ [p]) = sumBandBytes l + p.bytes := by
  induction l with
  | nil => simp [sumBandBytes]
  | cons a t ih => simp only [List.cons_append, sumBandBytes, ih]; omega
theorem va (l : List MqPkt) (p : MqPkt) (b : Nat) (h : allValidBandPkts b l) (a : 1 ≤ p.bytes) (c : p.band = b) : allValidBandPkts b (l ++ [p]) := by
  induction l with
  | nil => exact ⟨a, c, trivial⟩
  | cons x t ih => exact ⟨h.1, h.2.1, ih h.2.2⟩
theorem pl (p : MqPkt) (l : List (List MqPkt)) : ∀ i, (pushBandAt i p l).length = l.length ∧ (i < l.length → sumAllBytes (pushBandAt i p l) = sumAllBytes l + p.bytes ∧ sumAllLens (pushBandAt i p l) = sumAllLens l + 1) := by
  induction l with
  | nil => intro i; exact ⟨rfl, fun h => by cases h⟩
  | cons b t ih => intro i; cases i with
    | zero => rw [u0]; refine ⟨rfl, fun _ => ?_⟩; simp only [sumAllBytes, sumAllLens, sb, List.length_append, List.length_singleton]; omega
    | succ n => rw [u1]; refine ⟨by simp only [List.length_cons, (ih n).1], fun h => ?_⟩
                have := (ih n).2 (Nat.lt_of_succ_lt_succ h); simp only [sumAllBytes, sumAllLens, this]; omega
theorem pv (p : MqPkt) (B L : Nat) (l : List (List MqPkt)) : ∀ i k, allValidMqBuckets k B L l → (getBandAt i l).length < L → k + i < B → 1 ≤ p.bytes → p.band = k + i → allValidMqBuckets k B L (pushBandAt i p l) := by
  induction l with
  | nil => intro i k h _ _ _ _; exact h
  | cons b t ih => intro i k h a c d e; cases i with
    | zero =>
      rw [u0]; rw [g0] at a; have q := h.1; rw [if_pos (by omega)] at q
      refine ⟨?_, h.2⟩; rw [if_pos (by omega)]; exact ⟨by rw [List.length_append, List.length_singleton]; omega, va _ _ _ q.2 d e⟩
    | succ n => rw [u1]; rw [g1] at a; exact ⟨h.1, ih n (k + 1) h.2 a (by omega) d (by omega)⟩
theorem pp (B L : Nat) (p : MqPkt) (l : List (List MqPkt)) : ∀ i m, popHeadAt i l = some (p, m) → m.length = l.length ∧ sumAllBytes m + p.bytes = sumAllBytes l ∧ sumAllLens m + 1 = sumAllLens l ∧ ∀ k, allValidMqBuckets k B L l → allValidMqBuckets k B L m := by
  induction l with
  | nil => intro i m h; cases h
  | cons b t ih => intro i m h; cases i with
    | zero => cases b with
      | nil => cases h
      | cons x r =>
        cases h; refine ⟨rfl, by simp only [sumAllBytes, sumBandBytes]; omega, by simp only [sumAllLens, List.length_cons]; omega, fun k v => ⟨?_, v.2⟩⟩
        have q := v.1; split at q
        · rename_i c; rw [if_pos c]; exact ⟨Nat.le_of_succ_le q.1, q.2.2.2⟩
        · cases q
    | succ n =>
      have h : (match popHeadAt n t with | none => none | some (p, bs') => some (p, b :: bs')) = some (p, m) := h
      split at h
      · cases h
      · rename_i e; cases h; obtain ⟨a1, a2, a3, a4⟩ := ih _ _ e
        exact ⟨by simp only [List.length_cons, a1], by simp only [sumAllBytes]; omega, by simp only [sumAllLens]; omega, fun k v => ⟨v.1, a4 _ v.2⟩⟩
theorem pg (n B L : Nat) (l : List (List MqPkt)) : ∀ k, (purgeInactive k n l).length = l.length ∧ sumAllBytes (purgeInactive k n l) + countInactiveBytes k n l = sumAllBytes l ∧ sumAllLens (purgeInactive k n l) + countInactivePkts k n l = sumAllLens l ∧ (allValidMqBuckets k B L l → allValidMqBuckets k n L (purgeInactive k n l)) := by
  induction l with
  | nil => exact fun k => ⟨rfl, rfl, rfl, fun h => h⟩
  | cons b t ih =>
    intro k; obtain ⟨a1, a2, a3, a4⟩ := ih (k + 1); simp only [purgeInactive, countInactiveBytes, countInactivePkts, sumAllBytes, sumAllLens, List.length_cons]
    by_cases c : k < n
    · simp only [if_pos c]; refine ⟨by omega, by omega, by omega, fun v => ⟨?_, a4 v.2⟩⟩; rw [if_pos c]; have q := v.1; split at q
      · exact q
      · rw [q]; exact ⟨Nat.zero_le _, trivial⟩
    · simp only [if_neg c]; refine ⟨by omega, by simp only [sumBandBytes]; omega, by simp only [List.length_nil]; omega, fun v => ⟨?_, a4 v.2⟩⟩; rw [if_neg c]
theorem gp (n : Nat) (l : List (List MqPkt)) : ∀ i k, getBandAt i (purgeInactive k n l) = if k + i < n then getBandAt i l else [] := by
  induction l with
  | nil => intro i k; split <;> rfl
  | cons b t ih => intro i k; cases i with
    | zero => rfl
    | succ i => simp only [purgeInactive, g1]; rw [ih]; simp only [show k + 1 + i = k + (i + 1) by omega]
theorem mm (B L n : Nat) : (mkEmptyMq n).length = n ∧ sumAllBytes (mkEmptyMq n) = 0 ∧ sumAllLens (mkEmptyMq n) = 0 ∧ ∀ k, allValidMqBuckets k B L (mkEmptyMq n) := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, fun _ => trivial⟩
  | succ n ih => obtain ⟨a, b, c, d⟩ := ih
                 refine ⟨by simp only [mkEmptyMq, List.length_cons, a], by simp only [mkEmptyMq, sumAllBytes, b]; rfl, by simp only [mkEmptyMq, sumAllLens, c]; rfl, fun k => ⟨?_, d _⟩⟩
                 split
                 · exact ⟨Nat.zero_le _, trivial⟩
                 · rfl
theorem ii (a l : Nat) : ValidMultiq (initMultiq a l) := by
  obtain ⟨x, y, z, t⟩ := mm (max 1 a) (max 1 l) (max 1 a)
  exact ⟨Nat.le_max_left _ _, Nat.le_refl _, x, Nat.le_max_left _ _, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _), t 0, y.symm, by simp only [initMultiq, z], rfl, rfl⟩
--nohint u0
--nohint u1
--nohint g0
--nohint g1
--nohint sb
--nohint va
--nohint pl
--nohint pv
--nohint pp
--nohint pg
--nohint gp
--nohint mm
--nohint ii

set_option maxHeartbeats 0 in
theorem step_ok (s : MultiqState) (op : MultiqOp) (h : ValidMultiq s) : ValidMultiq (stepMultiq s op) := by
  simp only [ValidMultiq] at h
  cases op <;> (try simp only [stepMultiq]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMultiq]); (repeat' apply And.intro)))
  · omega
  · omega
  · exact (pl _ _ _).1.trans h.2.2.1
  · omega
  · omega
  · rename_i q y c l; have r : q % s.bands < s.bands := Nat.mod_lt _ h.1; have g := (pl { band := q % s.bands, bytes := y } s.queues (q % s.bands)).2 (by have := h.2.1; have := h.2.2.1; omega); have c : ¬ y = 0 := by simpa using c
    exact pv _ _ _ _ _ 0 h.2.2.2.2.2.1 l (by omega) (show 1 ≤ y by omega) (Nat.zero_add _).symm
  · rename_i q y c l; have r : q % s.bands < s.bands := Nat.mod_lt _ h.1; have g := (pl { band := q % s.bands, bytes := y } s.queues (q % s.bands)).2 (by have := h.2.1; have := h.2.2.1; omega); have := h.2.2.2.2.2.2.1; rw [g.1]; dsimp only; omega
  · rename_i q y c l; have r : q % s.bands < s.bands := Nat.mod_lt _ h.1; have g := (pl { band := q % s.bands, bytes := y } s.queues (q % s.bands)).2 (by have := h.2.1; have := h.2.2.1; omega); have := h.2.2.2.2.2.2.2.1; rw [g.2]; omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind [getBandAt, allValidMqBuckets]
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rename_i e; have q := pp s.bands s.bandLimit _ _ _ _ e; exact q.1.trans h.2.2.1
  · omega
  · (refine Nat.mod_lt _ ?_; first | omega | grind)
  · rename_i e; have q := pp s.bands s.bandLimit _ _ _ _ e; exact q.2.2.2 0 h.2.2.2.2.2.1
  · rename_i e; have q := pp s.bands s.bandLimit _ _ _ _ e; have := q.2.1; have := h.2.2.2.2.2.2.1; omega
  · rename_i e; have q := pp s.bands s.bandLimit _ _ _ _ e; have := q.2.2.1; have := h.2.2.2.2.2.2.2.1; omega
  · rename_i e; have q := pp s.bands s.bandLimit _ _ _ _ e; have := q.2.1; have := h.2.2.2.2.2.2.1; have := h.2.2.2.2.2.2.2.2.1; omega
  · omega
  · omega
  · omega
  · rename_i n; have q := pg (min s.maxBands (max 1 n)) s.bands s.bandLimit s.queues 0; exact q.1.trans h.2.2.1
  · omega
  · (refine Nat.mod_lt _ ?_; first | omega | grind)
  · rename_i n; have q := pg (min s.maxBands (max 1 n)) s.bands s.bandLimit s.queues 0; exact q.2.2.2 h.2.2.2.2.2.1
  · rename_i n; have q := pg (min s.maxBands (max 1 n)) s.bands s.bandLimit s.queues 0; have := q.2.1; have := h.2.2.2.2.2.2.1; omega
  · rename_i n; have q := pg (min s.maxBands (max 1 n)) s.bands s.bandLimit s.queues 0; have := q.2.2.1; have := h.2.2.2.2.2.2.2.1; omega
  · rename_i n; have q := pg (min s.maxBands (max 1 n)) s.bands s.bandLimit s.queues 0; have := q.2.1; have := h.2.2.2.2.2.2.1; have := h.2.2.2.2.2.2.2.2.1; omega
  · omega
theorem run_ok (ops : List MultiqOp) : ∀ s, ValidMultiq s → ValidMultiq (runMultiq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ (ii _ _)
  · grind [ValidMultiq, stepMultiq, mkEmptyMq, sumBandBytes, sumAllBytes, sumAllLens, getBandAt, pushBandAt, popHeadAt, findNextNonEmptyAux, findNextNonEmpty, purgeInactive, countInactivePkts, countInactiveBytes, allValidBandPkts, allValidMqBuckets, sumBandBytes_append, allValidBandPkts_cat, allValidBandPkts_ge_band, allValidBandPkts_gp, sumBandBytes_app_add]
  · rename_i s q y h c l; have r : q % s.bands < s.bands := Nat.mod_lt _ h.1
    have g := (pl { band := q % s.bands, bytes := y } s.queues (q % s.bands)).2 (by have := h.2.1; have := h.2.2.1; omega)
    have e : (stepMultiq s (.enqueue q y)).queues = pushBandAt (q % s.bands) { band := q % s.bands, bytes := y } s.queues := by
      simp only [stepMultiq]; rw [if_neg (by simp only [beq_iff_eq]; omega), if_pos l]
    rw [e]; exact g.2
  · grind [ValidMultiq, stepMultiq, mkEmptyMq, sumBandBytes, sumAllBytes, sumAllLens, getBandAt, pushBandAt, popHeadAt, findNextNonEmptyAux, findNextNonEmpty, purgeInactive, countInactivePkts, countInactiveBytes, allValidBandPkts, allValidMqBuckets, sumBandBytes_append, allValidBandPkts_cat, allValidBandPkts_ge_band, allValidBandPkts_gp, sumBandBytes_app_add]
  · (simp_all [mkEmptyMq, sumBandBytes, sumAllBytes, sumAllLens, getBandAt, pushBandAt, popHeadAt, findNextNonEmptyAux, findNextNonEmpty, purgeInactive, countInactivePkts, countInactiveBytes, allValidBandPkts, allValidMqBuckets, initMultiq, stepMultiq, runMultiq, ValidMultiq, multiqWitnessOps, sumBandBytes_append, allValidBandPkts_cat, allValidBandPkts_ge_band, allValidBandPkts_gp, sumBandBytes_app_add]; done)
  · (simp_all [mkEmptyMq, sumBandBytes, sumAllBytes, sumAllLens, getBandAt, pushBandAt, popHeadAt, findNextNonEmptyAux, findNextNonEmpty, purgeInactive, countInactivePkts, countInactiveBytes, allValidBandPkts, allValidMqBuckets, initMultiq, stepMultiq, runMultiq, ValidMultiq, multiqWitnessOps, sumBandBytes_append, allValidBandPkts_cat, allValidBandPkts_ge_band, allValidBandPkts_gp, sumBandBytes_app_add]; done)
  · (simp_all [mkEmptyMq, sumBandBytes, sumAllBytes, sumAllLens, getBandAt, pushBandAt, popHeadAt, findNextNonEmptyAux, findNextNonEmpty, purgeInactive, countInactivePkts, countInactiveBytes, allValidBandPkts, allValidMqBuckets, initMultiq, stepMultiq, runMultiq, ValidMultiq, multiqWitnessOps, sumBandBytes_append, allValidBandPkts_cat, allValidBandPkts_ge_band, allValidBandPkts_gp, sumBandBytes_app_add]; done)
  · (simp_all [mkEmptyMq, sumBandBytes, sumAllBytes, sumAllLens, getBandAt, pushBandAt, popHeadAt, findNextNonEmptyAux, findNextNonEmpty, purgeInactive, countInactivePkts, countInactiveBytes, allValidBandPkts, allValidMqBuckets, initMultiq, stepMultiq, runMultiq, ValidMultiq, multiqWitnessOps, sumBandBytes_append, allValidBandPkts_cat, allValidBandPkts_ge_band, allValidBandPkts_gp, sumBandBytes_app_add]; done)
  · rename_i s i p m h e f; have g : (stepMultiq s .dequeue).queues = m := by simp only [stepMultiq, e, f]
    rw [g]; exact (pp 0 0 _ _ _ _ f).2.2.1
  · rfl
  · rename_i s n i h a l; have l : i < min s.maxBands (max 1 n) := l
    exact (gp _ _ _ _).trans (if_pos (by omega))
  · rename_i s n i h a l; have l : min s.maxBands (max 1 n) ≤ i := l
    exact (gp _ _ _ _).trans (if_neg (by omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMultiq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkEmptyMq, sumBandBytes, sumAllBytes, sumAllLens, getBandAt, pushBandAt, popHeadAt, findNextNonEmptyAux, findNextNonEmpty, purgeInactive, countInactivePkts, countInactiveBytes, allValidBandPkts, allValidMqBuckets, sumBandBytes_append, allValidBandPkts_cat, allValidBandPkts_ge_band, allValidBandPkts_gp, sumBandBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMultiq]) <;> (repeat' split) <;> first | rfl | grind [mkEmptyMq, sumBandBytes, sumAllBytes, sumAllLens, getBandAt, pushBandAt, popHeadAt, findNextNonEmptyAux, findNextNonEmpty, purgeInactive, countInactivePkts, countInactiveBytes, allValidBandPkts, allValidMqBuckets, sumBandBytes_append, allValidBandPkts_cat, allValidBandPkts_ge_band, allValidBandPkts_gp, sumBandBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMultiq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkEmptyMq, sumBandBytes, sumAllBytes, sumAllLens, getBandAt, pushBandAt, popHeadAt, findNextNonEmptyAux, findNextNonEmpty, purgeInactive, countInactivePkts, countInactiveBytes, allValidBandPkts, allValidMqBuckets, sumBandBytes_append, allValidBandPkts_cat, allValidBandPkts_ge_band, allValidBandPkts_gp, sumBandBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMultiq]) <;> (repeat' split) <;> first | rfl | grind [mkEmptyMq, sumBandBytes, sumAllBytes, sumAllLens, getBandAt, pushBandAt, popHeadAt, findNextNonEmptyAux, findNextNonEmpty, purgeInactive, countInactivePkts, countInactiveBytes, allValidBandPkts, allValidMqBuckets, sumBandBytes_append, allValidBandPkts_cat, allValidBandPkts_ge_band, allValidBandPkts_gp, sumBandBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMultiq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkEmptyMq, sumBandBytes, sumAllBytes, sumAllLens, getBandAt, pushBandAt, popHeadAt, findNextNonEmptyAux, findNextNonEmpty, purgeInactive, countInactivePkts, countInactiveBytes, allValidBandPkts, allValidMqBuckets, sumBandBytes_append, allValidBandPkts_cat, allValidBandPkts_ge_band, allValidBandPkts_gp, sumBandBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMultiq]) <;> (repeat' split) <;> first | rfl | grind [mkEmptyMq, sumBandBytes, sumAllBytes, sumAllLens, getBandAt, pushBandAt, popHeadAt, findNextNonEmptyAux, findNextNonEmpty, purgeInactive, countInactivePkts, countInactiveBytes, allValidBandPkts, allValidMqBuckets, sumBandBytes_append, allValidBandPkts_cat, allValidBandPkts_ge_band, allValidBandPkts_gp, sumBandBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMultiq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkEmptyMq, sumBandBytes, sumAllBytes, sumAllLens, getBandAt, pushBandAt, popHeadAt, findNextNonEmptyAux, findNextNonEmpty, purgeInactive, countInactivePkts, countInactiveBytes, allValidBandPkts, allValidMqBuckets, sumBandBytes_append, allValidBandPkts_cat, allValidBandPkts_ge_band, allValidBandPkts_gp, sumBandBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMultiq]) <;> (repeat' split) <;> first | rfl | grind [mkEmptyMq, sumBandBytes, sumAllBytes, sumAllLens, getBandAt, pushBandAt, popHeadAt, findNextNonEmptyAux, findNextNonEmpty, purgeInactive, countInactivePkts, countInactiveBytes, allValidBandPkts, allValidMqBuckets, sumBandBytes_append, allValidBandPkts_cat, allValidBandPkts_ge_band, allValidBandPkts_gp, sumBandBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMultiq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkEmptyMq, sumBandBytes, sumAllBytes, sumAllLens, getBandAt, pushBandAt, popHeadAt, findNextNonEmptyAux, findNextNonEmpty, purgeInactive, countInactivePkts, countInactiveBytes, allValidBandPkts, allValidMqBuckets, sumBandBytes_append, allValidBandPkts_cat, allValidBandPkts_ge_band, allValidBandPkts_gp, sumBandBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMultiq]) <;> (repeat' split) <;> first | rfl | grind [mkEmptyMq, sumBandBytes, sumAllBytes, sumAllLens, getBandAt, pushBandAt, popHeadAt, findNextNonEmptyAux, findNextNonEmpty, purgeInactive, countInactivePkts, countInactiveBytes, allValidBandPkts, allValidMqBuckets, sumBandBytes_append, allValidBandPkts_cat, allValidBandPkts_ge_band, allValidBandPkts_gp, sumBandBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMultiq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkEmptyMq, sumBandBytes, sumAllBytes, sumAllLens, getBandAt, pushBandAt, popHeadAt, findNextNonEmptyAux, findNextNonEmpty, purgeInactive, countInactivePkts, countInactiveBytes, allValidBandPkts, allValidMqBuckets, sumBandBytes_append, allValidBandPkts_cat, allValidBandPkts_ge_band, allValidBandPkts_gp, sumBandBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMultiq]) <;> (repeat' split) <;> first | rfl | grind [mkEmptyMq, sumBandBytes, sumAllBytes, sumAllLens, getBandAt, pushBandAt, popHeadAt, findNextNonEmptyAux, findNextNonEmpty, purgeInactive, countInactivePkts, countInactiveBytes, allValidBandPkts, allValidMqBuckets, sumBandBytes_append, allValidBandPkts_cat, allValidBandPkts_ge_band, allValidBandPkts_gp, sumBandBytes_app_add]))
  · (with_reducible apply run_ok; first | (simp [ValidMultiq, initMultiq, mkEmptyMq, sumBandBytes, sumAllBytes, sumAllLens, getBandAt, pushBandAt, popHeadAt, findNextNonEmptyAux, findNextNonEmpty, purgeInactive, countInactivePkts, countInactiveBytes, allValidBandPkts, allValidMqBuckets, sumBandBytes_append, allValidBandPkts_cat, allValidBandPkts_ge_band, allValidBandPkts_gp, sumBandBytes_app_add]; done) | grind [ValidMultiq, initMultiq, mkEmptyMq, sumBandBytes, sumAllBytes, sumAllLens, getBandAt, pushBandAt, popHeadAt, findNextNonEmptyAux, findNextNonEmpty, purgeInactive, countInactivePkts, countInactiveBytes, allValidBandPkts, allValidMqBuckets, sumBandBytes_append, allValidBandPkts_cat, allValidBandPkts_ge_band, allValidBandPkts_gp, sumBandBytes_app_add] | (simp [ValidMultiq, initMultiq, mkEmptyMq, sumBandBytes, sumAllBytes, sumAllLens, getBandAt, pushBandAt, popHeadAt, findNextNonEmptyAux, findNextNonEmpty, purgeInactive, countInactivePkts, countInactiveBytes, allValidBandPkts, allValidMqBuckets, sumBandBytes_append, allValidBandPkts_cat, allValidBandPkts_ge_band, allValidBandPkts_gp, sumBandBytes_app_add]; omega))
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
