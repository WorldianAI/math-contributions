/-
  AutoPrize (autoprize.org), problem linux-net-sch-skbprio-evict-fsm
  Accepted 2026-12-31, proof id 60966, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumBucketBytes_append (l m : List SkbPkt) : sumBucketBytes (l ++ m) = sumBucketBytes l + sumBucketBytes m := by
  induction l <;> first | grind [sumBucketBytes] | grind (splits := 20) [sumBucketBytes, Option.isSome]
theorem allValidBucket_cat (k : Nat) (l m : List SkbPkt) : allValidBucket k (l ++ m) ↔ allValidBucket k l ∧ allValidBucket k m := by
  induction l <;> first | grind [allValidBucket] | grind (splits := 20) [allValidBucket, Option.isSome]
theorem allValidBucket_ge_prio (k : Nat) (l : List SkbPkt) (e : SkbPkt) (h : allValidBucket k l) (hm : e ∈ l) : k ≤ e.prio := by
  induction l <;> first | grind [allValidBucket] | grind (splits := 20) [allValidBucket, Option.isSome]
theorem allValidBucket_gp (pr : Nat) (l : List SkbPkt) : allValidBucket pr l ↔ ∀ x ∈ l, (1 ≤ x.bytes ∧ x.prio = pr) := by
  induction l <;> first | grind [allValidBucket] | grind (splits := 20) [allValidBucket, Option.isSome]
theorem sumBucketBytes_app_add  (l m : List SkbPkt) : sumBucketBytes  (l ++ m) = sumBucketBytes  l + sumBucketBytes  m := by
  induction l <;> first | grind [sumBucketBytes] | grind (splits := 20) [sumBucketBytes, Option.isSome]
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
theorem sumBucketBytes_xa_hh  (l m : List SkbPkt) : sumBucketBytes  (l ++ m) = sumBucketBytes  l + sumBucketBytes  m := by
  induction l with
  | nil => simp [sumBucketBytes]
  | cons a0 t ih => simp only [List.cons_append, sumBucketBytes, ih]; omega
theorem sumBucketBytes_ml_hh  (l : List SkbPkt) (e : SkbPkt) (h : e ∈ l) : sumBucketBytes  [e] ≤ sumBucketBytes  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumBucketBytes]; omega
                    · have := ih g; simp only [sumBucketBytes] at *; omega
grind_pattern sumBucketBytes_ml_hh => sumBucketBytes  l, e ∈ l
--auto
theorem sb (b : List SkbPkt) (p : SkbPkt) : sumBucketBytes (b ++ [p]) = sumBucketBytes b + p.bytes := by
  induction b with
  | nil => simp [sumBucketBytes]
  | cons a r ih => simp only [List.cons_append, sumBucketBytes, ih]; omega
theorem vb (pr : Nat) (b : List SkbPkt) (p : SkbPkt) (h : allValidBucket pr b) (h1 : 1 ≤ p.bytes) (h2 : p.prio = pr) : allValidBucket pr (b ++ [p]) := by
  induction b with
  | nil => exact ⟨h1, h2, trivial⟩
  | cons a r ih => exact ⟨h.1, h.2.1, ih h.2.2⟩
theorem pu (i : Nat) (p : SkbPkt) (l : List (List SkbPkt)) (h : i < l.length) : sumAllLens (pushBucketAt i p l) = sumAllLens l + 1 ∧ sumAllBytes (pushBucketAt i p l) = sumAllBytes l + p.bytes ∧ (pushBucketAt i p l).length = l.length := by
  induction l generalizing i with
  | nil => cases h
  | cons b bs ih => cases i with
    | zero => have e : pushBucketAt 0 p (b :: bs) = (b ++ [p]) :: bs := rfl
              rw [e]; exact ⟨by simp only [sumAllLens, List.length_append, List.length_cons, List.length_nil]; omega, by simp only [sumAllBytes, sb]; omega, rfl⟩
    | succ k => have e : pushBucketAt (k + 1) p (b :: bs) = b :: pushBucketAt k p bs := rfl
                have := ih k (Nat.lt_of_succ_lt_succ h); rw [e]; simp only [sumAllLens, sumAllBytes, List.length_cons]; omega
theorem pv (i j : Nat) (p : SkbPkt) (l : List (List SkbPkt)) (h : allValidBuckets j l) (h1 : 1 ≤ p.bytes) (h2 : p.prio = j + i) : allValidBuckets j (pushBucketAt i p l) := by
  induction l generalizing i j with
  | nil => trivial
  | cons b bs ih => cases i with
    | zero => exact ⟨vb _ _ _ h.1 h1 h2, h.2⟩
    | succ k => exact ⟨h.1, ih k (j + 1) h.2 (by omega)⟩
theorem hd (i : Nat) (l q : List (List SkbPkt)) (p : SkbPkt) (h : popHeadAt i l = some (p, q)) : sumAllLens l = sumAllLens q + 1 ∧ sumAllBytes l = sumAllBytes q + p.bytes ∧ q.length = l.length ∧ ∀ j, allValidBuckets j l → allValidBuckets j q ∧ p.prio = j + i := by
  induction l generalizing i q with
  | nil => cases h
  | cons b bs ih => cases i with
    | zero => cases b with
      | nil => have h : none = some (p, q) := h; cases h
      | cons a r => have h : some (a, r :: bs) = some (p, q) := h; cases h
                    refine ⟨by simp only [sumAllLens, List.length_cons]; omega, by simp only [sumAllBytes, sumBucketBytes]; omega, rfl, fun j v => ⟨⟨v.1.2.2, v.2⟩, v.1.2.1⟩⟩
    | succ k =>
      have h : (match popHeadAt k bs with | none => none | some (p, bs') => some (p, b :: bs')) = some (p, q) := h
      rcases c : popHeadAt k bs with _ | ⟨p', q'⟩
      · rw [c] at h; cases h
      · rw [c] at h; cases h; obtain ⟨a1, a2, a3, a4⟩ := ih k q' c
        refine ⟨by simp only [sumAllLens]; omega, by simp only [sumAllBytes]; omega, by simp only [List.length_cons, a3], fun j v => ⟨⟨v.1, (a4 _ v.2).1⟩, by have := (a4 _ v.2).2; omega⟩⟩
theorem pl (l r : List SkbPkt) (p : SkbPkt) (h : popLast l = some (p, r)) : l.length = r.length + 1 ∧ sumBucketBytes l = sumBucketBytes r + p.bytes ∧ ∀ j, allValidBucket j l → allValidBucket j r := by
  induction l generalizing r with
  | nil => cases h
  | cons a t ih => cases t with
    | nil => cases h; exact ⟨rfl, by simp only [sumBucketBytes]; omega, fun _ _ => trivial⟩
    | cons b t =>
      have h : (match popLast (b :: t) with | none => none | some (l, r') => some (l, a :: r')) = some (p, r) := h
      rcases c : popLast (b :: t) with _ | ⟨p', q'⟩
      · rw [c] at h; cases h
      · rw [c] at h; cases h; obtain ⟨a1, a2, a3⟩ := ih q' c
        exact ⟨by rw [List.length_cons, a1]; rfl, by rw [sumBucketBytes, a2, sumBucketBytes]; omega, fun j v => ⟨v.1, v.2.1, a3 j v.2.2⟩⟩
theorem tl (i : Nat) (l q : List (List SkbPkt)) (p : SkbPkt) (h : popTailAt i l = some (p, q)) : sumAllLens l = sumAllLens q + 1 ∧ sumAllBytes l = sumAllBytes q + p.bytes ∧ q.length = l.length ∧ ∀ j, allValidBuckets j l → allValidBuckets j q := by
  induction l generalizing i q with
  | nil => cases h
  | cons b bs ih => cases i with
    | zero =>
      have h : (match popLast b with | none => none | some (p, b') => some (p, b' :: bs)) = some (p, q) := h
      rcases c : popLast b with _ | ⟨p', q'⟩
      · rw [c] at h; cases h
      · rw [c] at h; cases h; obtain ⟨a1, a2, a3⟩ := pl _ _ _ c
        exact ⟨by simp only [sumAllLens]; omega, by simp only [sumAllBytes]; omega, rfl, fun j v => ⟨a3 _ v.1, v.2⟩⟩
    | succ k =>
      have h : (match popTailAt k bs with | none => none | some (p, bs') => some (p, b :: bs')) = some (p, q) := h
      rcases c : popTailAt k bs with _ | ⟨p', q'⟩
      · rw [c] at h; cases h
      · rw [c] at h; cases h; obtain ⟨a1, a2, a3, a4⟩ := ih k q' c
        exact ⟨by simp only [sumAllLens]; omega, by simp only [sumAllBytes]; omega, by simp only [List.length_cons, a3], fun j v => ⟨v.1, a4 _ v.2⟩⟩
theorem mk (n : Nat) : sumAllLens (mkEmptyBuckets n) = 0 ∧ sumAllBytes (mkEmptyBuckets n) = 0 ∧ (mkEmptyBuckets n).length = n ∧ ∀ j, allValidBuckets j (mkEmptyBuckets n) := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, fun _ => trivial⟩
  | succ n ih => obtain ⟨a1, a2, a3, a4⟩ := ih
                 exact ⟨by simp [mkEmptyBuckets, sumAllLens, a1], by simp [mkEmptyBuckets, sumAllBytes, sumBucketBytes, a2], by simp [mkEmptyBuckets, a3], fun j => ⟨trivial, a4 _⟩⟩
theorem dr (s : SkbprioState) (b : Nat) (h : ValidSkbprio s) : ValidSkbprio (dropIncoming s b) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, by simp only [dropIncoming]; omega, by simp only [dropIncoming]; omega, by simp only [dropIncoming]; omega⟩
theorem step_ok (s : SkbprioState) (o : SkbprioOp) (h0 : ValidSkbprio s) : ValidSkbprio (stepSkbprio s o) := by
  have h := h0; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  cases o with
  | enqueue pr b =>
    simp only [stepSkbprio]; split
    · exact h0
    · rename_i z; have z : b ≠ 0 := fun e => z (by rw [e]; rfl)
      split
      · exact h0
      · rename_i y; split
        · obtain ⟨a1, a2, a3⟩ := pu pr ⟨pr, b⟩ s.queues (by omega); simp only [] at a2
          exact ⟨by simp only []; omega, h2, by simp only []; omega, pv _ _ _ _ h4 (by simp only []; omega) (by simp only []; omega), by simp only []; omega, by simp only []; omega, by simp only []; omega, h8⟩
        · split
          · exact dr _ _ h0
          · rename_i lp _; split
            · exact dr _ _ h0
            · rcases c : popTailAt lp s.queues with _ | ⟨ev, q1⟩
              · exact dr _ _ h0
              · obtain ⟨t1, t2, t3, t4⟩ := tl _ _ _ _ c; obtain ⟨a1, a2, a3⟩ := pu pr ⟨pr, b⟩ q1 (by omega); simp only [] at a2
                exact ⟨by dsimp only; omega, h2, by dsimp only; omega, pv _ _ _ _ (t4 _ h4) (by simp only []; omega) (by simp only []; omega), by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  | dequeue =>
    simp only [stepSkbprio]; split
    · exact h0
    · rename_i hp _; rcases c : popHeadAt hp s.queues with _ | ⟨p, q⟩
      · exact h0
      · obtain ⟨t1, t2, t3, t4⟩ := hd _ _ _ _ c
        exact ⟨by dsimp only; omega, h2, by dsimp only; omega, (t4 _ h4).1, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, h8⟩
  | resetQdisc =>
    obtain ⟨a1, a2, a3, a4⟩ := mk s.queues.length
    exact ⟨by simp only [stepSkbprio]; omega, h2, by simp only [stepSkbprio]; omega, a4 _, by simp only [stepSkbprio]; omega, by simp only [stepSkbprio]; omega, by simp only [stepSkbprio]; omega, by simp only [stepSkbprio]; omega⟩
theorem ini (n l : Nat) : ValidSkbprio (initSkbprio n l) := by
  obtain ⟨a1, a2, a3, a4⟩ := mk (max 1 n)
  exact ⟨by simp only [initSkbprio]; omega, Nat.le_max_left _ _, by simp only [initSkbprio]; omega, a4 _, a2.symm, by simp only [initSkbprio]; omega, rfl, rfl⟩
--nohint sb
--nohint vb
--nohint pu
--nohint pv
--nohint hd
--nohint pl
--nohint tl
--nohint mk
--nohint dr
--nohint ini



theorem run_ok (ops : List SkbprioOp) : ∀ s, ValidSkbprio s → ValidSkbprio (runSkbprio s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ (ini _ _)
  · (simp_all [mkEmptyBuckets, sumBucketBytes, sumAllBytes, sumAllLens, allValidBucket, allValidBuckets, pushBucketAt, popHeadAt, popLast, popTailAt, lowestNonEmptyAux, highestNonEmptyAux, initSkbprio, dropIncoming, stepSkbprio, runSkbprio, ValidSkbprio, skbprioWitnessOps, sumBucketBytes_append, allValidBucket_cat, allValidBucket_ge_prio, allValidBucket_gp, sumBucketBytes_app_add]; done)
  · rename_i s hp pkt q h e1 e2; have := ((hd _ _ _ _ e2).2.2.2 0 h.2.2.2.1).2; simp only [stepSkbprio, e1, e2]; rw [this, Nat.zero_add]
  · (simp_all [mkEmptyBuckets, sumBucketBytes, sumAllBytes, sumAllLens, allValidBucket, allValidBuckets, pushBucketAt, popHeadAt, popLast, popTailAt, lowestNonEmptyAux, highestNonEmptyAux, initSkbprio, dropIncoming, stepSkbprio, runSkbprio, ValidSkbprio, skbprioWitnessOps, sumBucketBytes_append, allValidBucket_cat, allValidBucket_ge_prio, allValidBucket_gp, sumBucketBytes_app_add]; done)
  · (simp_all [mkEmptyBuckets, sumBucketBytes, sumAllBytes, sumAllLens, allValidBucket, allValidBuckets, pushBucketAt, popHeadAt, popLast, popTailAt, lowestNonEmptyAux, highestNonEmptyAux, initSkbprio, dropIncoming, stepSkbprio, runSkbprio, ValidSkbprio, skbprioWitnessOps, sumBucketBytes_append, allValidBucket_cat, allValidBucket_ge_prio, allValidBucket_gp, sumBucketBytes_app_add]; done)
  · rename_i s hp pkt q h e1 e2; have := (hd _ _ _ _ e2).1; simp only [stepSkbprio, e1, e2]; omega
  · grind [ValidSkbprio, stepSkbprio, mkEmptyBuckets, sumBucketBytes, sumAllBytes, sumAllLens, allValidBucket, allValidBuckets, pushBucketAt, popHeadAt, popLast, popTailAt, lowestNonEmptyAux, highestNonEmptyAux, dropIncoming, sumBucketBytes_append, allValidBucket_cat, allValidBucket_ge_prio, allValidBucket_gp, sumBucketBytes_app_add]
  · grind [ValidSkbprio, stepSkbprio, mkEmptyBuckets, sumBucketBytes, sumAllBytes, sumAllLens, allValidBucket, allValidBuckets, pushBucketAt, popHeadAt, popLast, popTailAt, lowestNonEmptyAux, highestNonEmptyAux, dropIncoming, sumBucketBytes_append, allValidBucket_cat, allValidBucket_ge_prio, allValidBucket_gp, sumBucketBytes_app_add]
  · grind [ValidSkbprio, stepSkbprio, mkEmptyBuckets, sumBucketBytes, sumAllBytes, sumAllLens, allValidBucket, allValidBuckets, pushBucketAt, popHeadAt, popLast, popTailAt, lowestNonEmptyAux, highestNonEmptyAux, dropIncoming, sumBucketBytes_append, allValidBucket_cat, allValidBucket_ge_prio, allValidBucket_gp, sumBucketBytes_app_add]
  · grind [ValidSkbprio, stepSkbprio, mkEmptyBuckets, sumBucketBytes, sumAllBytes, sumAllLens, allValidBucket, allValidBuckets, pushBucketAt, popHeadAt, popLast, popTailAt, lowestNonEmptyAux, highestNonEmptyAux, dropIncoming, sumBucketBytes_append, allValidBucket_cat, allValidBucket_ge_prio, allValidBucket_gp, sumBucketBytes_app_add]
  · grind [ValidSkbprio, stepSkbprio, mkEmptyBuckets, sumBucketBytes, sumAllBytes, sumAllLens, allValidBucket, allValidBuckets, pushBucketAt, popHeadAt, popLast, popTailAt, lowestNonEmptyAux, highestNonEmptyAux, dropIncoming, sumBucketBytes_append, allValidBucket_cat, allValidBucket_ge_prio, allValidBucket_gp, sumBucketBytes_app_add]
  · rename_i s pr b lp ev q1 h hb hp hl e1 hlt e2; obtain ⟨t1, t2, t3, t4⟩ := tl _ _ _ _ e2; have := (pu pr ⟨pr, b⟩ q1 (by omega)).1
    simp only [stepSkbprio, e1, e2]; rw [if_neg (by simp only [beq_iff_eq]; omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp only []; omega
  · grind [ValidSkbprio, stepSkbprio, mkEmptyBuckets, sumBucketBytes, sumAllBytes, sumAllLens, allValidBucket, allValidBuckets, pushBucketAt, popHeadAt, popLast, popTailAt, lowestNonEmptyAux, highestNonEmptyAux, dropIncoming, sumBucketBytes_append, allValidBucket_cat, allValidBucket_ge_prio, allValidBucket_gp, sumBucketBytes_app_add]
  · grind [ValidSkbprio, stepSkbprio, mkEmptyBuckets, sumBucketBytes, sumAllBytes, sumAllLens, allValidBucket, allValidBuckets, pushBucketAt, popHeadAt, popLast, popTailAt, lowestNonEmptyAux, highestNonEmptyAux, dropIncoming, sumBucketBytes_append, allValidBucket_cat, allValidBucket_ge_prio, allValidBucket_gp, sumBucketBytes_app_add]
  · grind [ValidSkbprio, stepSkbprio, mkEmptyBuckets, sumBucketBytes, sumAllBytes, sumAllLens, allValidBucket, allValidBuckets, pushBucketAt, popHeadAt, popLast, popTailAt, lowestNonEmptyAux, highestNonEmptyAux, dropIncoming, sumBucketBytes_append, allValidBucket_cat, allValidBucket_ge_prio, allValidBucket_gp, sumBucketBytes_app_add]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSkbprio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkEmptyBuckets, sumBucketBytes, sumAllBytes, sumAllLens, allValidBucket, allValidBuckets, pushBucketAt, popHeadAt, popLast, popTailAt, lowestNonEmptyAux, highestNonEmptyAux, dropIncoming, sumBucketBytes_append, allValidBucket_cat, allValidBucket_ge_prio, allValidBucket_gp, sumBucketBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSkbprio]) <;> (repeat' split) <;> first | rfl | grind [mkEmptyBuckets, sumBucketBytes, sumAllBytes, sumAllLens, allValidBucket, allValidBuckets, pushBucketAt, popHeadAt, popLast, popTailAt, lowestNonEmptyAux, highestNonEmptyAux, dropIncoming, sumBucketBytes_append, allValidBucket_cat, allValidBucket_ge_prio, allValidBucket_gp, sumBucketBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSkbprio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkEmptyBuckets, sumBucketBytes, sumAllBytes, sumAllLens, allValidBucket, allValidBuckets, pushBucketAt, popHeadAt, popLast, popTailAt, lowestNonEmptyAux, highestNonEmptyAux, dropIncoming, sumBucketBytes_append, allValidBucket_cat, allValidBucket_ge_prio, allValidBucket_gp, sumBucketBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSkbprio]) <;> (repeat' split) <;> first | rfl | grind [mkEmptyBuckets, sumBucketBytes, sumAllBytes, sumAllLens, allValidBucket, allValidBuckets, pushBucketAt, popHeadAt, popLast, popTailAt, lowestNonEmptyAux, highestNonEmptyAux, dropIncoming, sumBucketBytes_append, allValidBucket_cat, allValidBucket_ge_prio, allValidBucket_gp, sumBucketBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSkbprio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkEmptyBuckets, sumBucketBytes, sumAllBytes, sumAllLens, allValidBucket, allValidBuckets, pushBucketAt, popHeadAt, popLast, popTailAt, lowestNonEmptyAux, highestNonEmptyAux, dropIncoming, sumBucketBytes_append, allValidBucket_cat, allValidBucket_ge_prio, allValidBucket_gp, sumBucketBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSkbprio]) <;> (repeat' split) <;> first | rfl | grind [mkEmptyBuckets, sumBucketBytes, sumAllBytes, sumAllLens, allValidBucket, allValidBuckets, pushBucketAt, popHeadAt, popLast, popTailAt, lowestNonEmptyAux, highestNonEmptyAux, dropIncoming, sumBucketBytes_append, allValidBucket_cat, allValidBucket_ge_prio, allValidBucket_gp, sumBucketBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSkbprio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkEmptyBuckets, sumBucketBytes, sumAllBytes, sumAllLens, allValidBucket, allValidBuckets, pushBucketAt, popHeadAt, popLast, popTailAt, lowestNonEmptyAux, highestNonEmptyAux, dropIncoming, sumBucketBytes_append, allValidBucket_cat, allValidBucket_ge_prio, allValidBucket_gp, sumBucketBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSkbprio]) <;> (repeat' split) <;> first | rfl | grind [mkEmptyBuckets, sumBucketBytes, sumAllBytes, sumAllLens, allValidBucket, allValidBuckets, pushBucketAt, popHeadAt, popLast, popTailAt, lowestNonEmptyAux, highestNonEmptyAux, dropIncoming, sumBucketBytes_append, allValidBucket_cat, allValidBucket_ge_prio, allValidBucket_gp, sumBucketBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSkbprio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkEmptyBuckets, sumBucketBytes, sumAllBytes, sumAllLens, allValidBucket, allValidBuckets, pushBucketAt, popHeadAt, popLast, popTailAt, lowestNonEmptyAux, highestNonEmptyAux, dropIncoming, sumBucketBytes_append, allValidBucket_cat, allValidBucket_ge_prio, allValidBucket_gp, sumBucketBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSkbprio]) <;> (repeat' split) <;> first | rfl | grind [mkEmptyBuckets, sumBucketBytes, sumAllBytes, sumAllLens, allValidBucket, allValidBuckets, pushBucketAt, popHeadAt, popLast, popTailAt, lowestNonEmptyAux, highestNonEmptyAux, dropIncoming, sumBucketBytes_append, allValidBucket_cat, allValidBucket_ge_prio, allValidBucket_gp, sumBucketBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSkbprio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkEmptyBuckets, sumBucketBytes, sumAllBytes, sumAllLens, allValidBucket, allValidBuckets, pushBucketAt, popHeadAt, popLast, popTailAt, lowestNonEmptyAux, highestNonEmptyAux, dropIncoming, sumBucketBytes_append, allValidBucket_cat, allValidBucket_ge_prio, allValidBucket_gp, sumBucketBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSkbprio]) <;> (repeat' split) <;> first | rfl | grind [mkEmptyBuckets, sumBucketBytes, sumAllBytes, sumAllLens, allValidBucket, allValidBuckets, pushBucketAt, popHeadAt, popLast, popTailAt, lowestNonEmptyAux, highestNonEmptyAux, dropIncoming, sumBucketBytes_append, allValidBucket_cat, allValidBucket_ge_prio, allValidBucket_gp, sumBucketBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSkbprio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkEmptyBuckets, sumBucketBytes, sumAllBytes, sumAllLens, allValidBucket, allValidBuckets, pushBucketAt, popHeadAt, popLast, popTailAt, lowestNonEmptyAux, highestNonEmptyAux, dropIncoming, sumBucketBytes_append, allValidBucket_cat, allValidBucket_ge_prio, allValidBucket_gp, sumBucketBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSkbprio]) <;> (repeat' split) <;> first | rfl | grind [mkEmptyBuckets, sumBucketBytes, sumAllBytes, sumAllLens, allValidBucket, allValidBuckets, pushBucketAt, popHeadAt, popLast, popTailAt, lowestNonEmptyAux, highestNonEmptyAux, dropIncoming, sumBucketBytes_append, allValidBucket_cat, allValidBucket_ge_prio, allValidBucket_gp, sumBucketBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSkbprio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkEmptyBuckets, sumBucketBytes, sumAllBytes, sumAllLens, allValidBucket, allValidBuckets, pushBucketAt, popHeadAt, popLast, popTailAt, lowestNonEmptyAux, highestNonEmptyAux, dropIncoming, sumBucketBytes_append, allValidBucket_cat, allValidBucket_ge_prio, allValidBucket_gp, sumBucketBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSkbprio]) <;> (repeat' split) <;> first | rfl | grind [mkEmptyBuckets, sumBucketBytes, sumAllBytes, sumAllLens, allValidBucket, allValidBuckets, pushBucketAt, popHeadAt, popLast, popTailAt, lowestNonEmptyAux, highestNonEmptyAux, dropIncoming, sumBucketBytes_append, allValidBucket_cat, allValidBucket_ge_prio, allValidBucket_gp, sumBucketBytes_app_add]))
  · (with_reducible apply run_ok; first | (simp [ValidSkbprio, initSkbprio, mkEmptyBuckets, sumBucketBytes, sumAllBytes, sumAllLens, allValidBucket, allValidBuckets, pushBucketAt, popHeadAt, popLast, popTailAt, lowestNonEmptyAux, highestNonEmptyAux, dropIncoming, sumBucketBytes_append, allValidBucket_cat, allValidBucket_ge_prio, allValidBucket_gp, sumBucketBytes_app_add]; done) | grind [ValidSkbprio, initSkbprio, mkEmptyBuckets, sumBucketBytes, sumAllBytes, sumAllLens, allValidBucket, allValidBuckets, pushBucketAt, popHeadAt, popLast, popTailAt, lowestNonEmptyAux, highestNonEmptyAux, dropIncoming, sumBucketBytes_append, allValidBucket_cat, allValidBucket_ge_prio, allValidBucket_gp, sumBucketBytes_app_add] | (simp [ValidSkbprio, initSkbprio, mkEmptyBuckets, sumBucketBytes, sumAllBytes, sumAllLens, allValidBucket, allValidBuckets, pushBucketAt, popHeadAt, popLast, popTailAt, lowestNonEmptyAux, highestNonEmptyAux, dropIncoming, sumBucketBytes_append, allValidBucket_cat, allValidBucket_ge_prio, allValidBucket_gp, sumBucketBytes_app_add]; omega))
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
