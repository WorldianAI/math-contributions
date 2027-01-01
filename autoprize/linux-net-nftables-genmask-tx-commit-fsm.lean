/-
  AutoPrize (autoprize.org), problem linux-net-nftables-genmask-tx-commit-fsm
  Accepted 2026-12-31, proof id 60789, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasNat_iff (k : Nat) (l : List Nat) : hasNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_f (k : Nat) (l : List Nat) (h : hasNat k l = false) : k ∉ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_app (k : Nat) (l m : List Nat) : hasNat k (l ++ m) = (hasNat k l || hasNat k m) := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem markDeleted_len_le (nextBit rid : Nat) (l : List NftRule) : (markDeleted nextBit rid l).length ≤ l.length := by
  induction l <;> first | grind [markDeleted] | grind (splits := 20) [markDeleted, Option.isSome]
theorem markDeleted_len_eq (nextBit rid : Nat) (l : List NftRule) : (markDeleted nextBit rid l).length = l.length := by
  induction l <;> first | grind [markDeleted] | grind (splits := 20) [markDeleted, Option.isSome]
theorem abortRules_len_le (g : Bool) (l : List NftRule) : (abortRules g l).length ≤ l.length := by
  induction l <;> first | grind [abortRules] | grind (splits := 20) [abortRules, Option.isSome]
theorem clearGenmasks_len_le  (l : List NftRule) : (clearGenmasks  l).length ≤ l.length := by
  induction l <;> first | grind [clearGenmasks] | grind (splits := 20) [clearGenmasks, Option.isSome]
theorem clearGenmasks_len_eq  (l : List NftRule) : (clearGenmasks  l).length = l.length := by
  induction l <;> first | grind [clearGenmasks] | grind (splits := 20) [clearGenmasks, Option.isSome]
theorem allLt_cat (k : Nat) (l m : List Nat) : allLt k (l ++ m) ↔ allLt k l ∧ allLt k m := by
  induction l <;> first | grind [allLt] | grind (splits := 20) [allLt, Option.isSome]
theorem allLt_mono (k j : Nat) (l : List Nat) (h : allLt k l) (hj : k ≤ j) : allLt j l := by
  induction l <;> first | grind [allLt] | grind (splits := 20) [allLt, Option.isSome]
theorem allLt_lt (k : Nat) (l : List Nat) (e : Nat) (h : allLt k l) (hm : e ∈ l) : e < k := by
  induction l <;> first | grind [allLt] | grind (splits := 20) [allLt, Option.isSome]
theorem allDeferredFor_gp (curGen : Bool) (l : List NftRule) : allDeferredFor curGen l ↔ ∀ x ∈ l, (isActiveIn curGen x = false ∧ isActiveIn (!curGen) x = true) := by
  induction l <;> first | grind [allDeferredFor] | grind (splits := 20) [allDeferredFor, Option.isSome]
theorem allLt_gp (bound : Nat) (l : List Nat) : allLt bound l ↔ ∀ x ∈ l, (x < bound) := by
  induction l <;> first | grind [allLt] | grind (splits := 20) [allLt, Option.isSome]
theorem hasNat_app_or (x : Nat) (l m : List Nat) : hasNat x (l ++ m) = (hasNat x l || hasNat x m) := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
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
theorem clearGenmasks_mp_hh  (l : List NftRule) : clearGenmasks l = l.map (fun y => { y with genmask := 0 }) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [clearGenmasks, List.map_cons, ih]
theorem clearGenmasks_mp_e_hh  (l : List NftRule) (x : NftRule) (h : x ∈ clearGenmasks l) : ∃ y ∈ l, x = { y with genmask := 0 } := by
  rw [clearGenmasks_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern clearGenmasks_mp_e_hh => x ∈ clearGenmasks l
--auto
--inv V2
def V2 (s : NftState) : Prop := ValidNft s ∧ ∀ r ∈ s.rules, r.genmask < 3
theorem v2 (s : NftState) (h : V2 s) : ValidNft s := h.1
theorem hm (x : Nat) (l : List Nat) : hasNat x l = false ↔ x ∉ l := by
  induction l with
  | nil => simp [hasNat]
  | cons a t ih => simp only [hasNat]; split
                   · rename_i z; simp only [beq_iff_eq] at z; simp [z]
                   · rename_i z; simp only [beq_iff_eq] at z; rw [ih, List.mem_cons, not_or]; exact ⟨fun h => ⟨fun e => z e.symm, h⟩, fun h => h.2⟩
theorem dj (a b : List Nat) : disjointIds a b ↔ ∀ x ∈ a, x ∉ b := by
  induction a with
  | nil => exact ⟨fun _ _ m => (by cases m), fun _ => trivial⟩
  | cons c t ih => simp only [disjointIds, hm, ih, List.mem_cons, forall_eq_or_imp]
theorem al (n : Nat) (l : List Nat) : allLt n l ↔ ∀ x ∈ l, x < n := by
  induction l with
  | nil => exact ⟨fun _ _ m => (by cases m), fun _ => trivial⟩
  | cons c t ih => simp only [allLt, ih, List.mem_cons, forall_eq_or_imp]
theorem ad (g : Bool) (l : List NftRule) : allDeferredFor g l ↔ ∀ r ∈ l, isActiveIn g r = false ∧ isActiveIn (!g) r = true := by
  induction l with
  | nil => exact ⟨fun _ _ m => (by cases m), fun _ => trivial⟩
  | cons c t ih => simp only [allDeferredFor, ih, List.mem_cons, forall_eq_or_imp, and_assoc]
theorem rv (n : Nat) (l : List NftRule) : rulesValid n l ↔ (ruleIds l).Pairwise (· < ·) ∧ (∀ x ∈ ruleIds l, x < n) ∧ ∀ r ∈ l, r.genmask < 4 := by
  induction l with
  | nil => exact ⟨fun _ => ⟨List.Pairwise.nil, fun _ m => (by cases m), fun _ m => (by cases m)⟩, fun _ => trivial⟩
  | cons a t ih =>
    cases t with
    | nil => simp [rulesValid, ruleIds]
    | cons b r =>
      constructor
      · intro ⟨h1, h2, h3⟩; obtain ⟨p, q, w⟩ := ih.1 h3
        have pc := List.pairwise_cons.1 p
        have lt : ∀ x ∈ ruleIds (b :: r), a.rid < x := by
          intro x m; rcases List.mem_cons.1 m with m | m
          · rw [m]; exact h1
          · exact Nat.lt_trans h1 (pc.1 x m)
        refine ⟨List.pairwise_cons.2 ⟨lt, p⟩, fun x m => ?_, fun x m => ?_⟩
        · rcases List.mem_cons.1 m with m | m
          · rw [m]; exact Nat.lt_trans h1 (q _ List.mem_cons_self)
          · exact q x m
        · rcases List.mem_cons.1 m with m | m
          · rw [m]; exact h2
          · exact w x m
      · intro ⟨p, q, w⟩; have pc := List.pairwise_cons.1 p
        exact ⟨pc.1 _ List.mem_cons_self, w a (by simp), ih.2 ⟨pc.2, fun x m => q x (List.mem_cons_of_mem _ m), fun x m => w x (List.mem_cons_of_mem _ m)⟩⟩
theorem ci (l : List NftRule) : ruleIds (clearGenmasks l) = ruleIds l ∧ ∀ r ∈ clearGenmasks l, r.genmask = 0 := by
  induction l with
  | nil => exact ⟨rfl, fun _ m => (by cases m)⟩
  | cons a t ih => refine ⟨congrArg (a.rid :: ·) ih.1, fun r m => ?_⟩; rcases List.mem_cons.1 m with m | m
                   · rw [m]
                   · exact ih.2 r m
theorem mi (n i : Nat) (l : List NftRule) : ruleIds (markDeleted n i l) = ruleIds l ∧ ∀ r ∈ markDeleted n i l, r.genmask = n ∨ r ∈ l := by
  induction l with
  | nil => exact ⟨rfl, fun _ m => Or.inr m⟩
  | cons a t ih => simp only [markDeleted]; split
                   · refine ⟨rfl, fun r m => ?_⟩; rcases List.mem_cons.1 m with m | m
                     · exact Or.inl (by rw [m])
                     · exact Or.inr (List.mem_cons_of_mem _ m)
                   · refine ⟨congrArg (a.rid :: ·) ih.1, fun r m => ?_⟩; rcases List.mem_cons.1 m with m | m
                     · exact Or.inr (by rw [m]; simp)
                     · exact (ih.2 r m).imp id (List.mem_cons_of_mem _)
theorem abi (g : Bool) (l : List NftRule) : (ruleIds (abortRules g l)).Sublist (ruleIds l) ∧ ∀ r ∈ abortRules g l, r.genmask = 0 := by
  induction l with
  | nil => exact ⟨List.Sublist.refl _, fun _ m => (by cases m)⟩
  | cons a t ih => simp only [abortRules]; split
                   · refine ⟨ih.1.cons₂ _, fun r m => ?_⟩; rcases List.mem_cons.1 m with m | m
                     · rw [m]
                     · exact ih.2 r m
                   · exact ⟨ih.1.cons _, ih.2⟩
theorem fi (p : NftRule → Bool) (l : List NftRule) : (ruleIds (l.filter p)).Sublist (ruleIds l) := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a t ih => rw [List.filter_cons]; split
                   · exact ih.cons₂ _
                   · exact ih.cons _
theorem fd (p : NftRule → Bool) (l : List NftRule) (h : (ruleIds l).Pairwise (· < ·)) : ∀ x ∈ ruleIds (l.filter p), x ∉ ruleIds (l.filter (fun r => !p r)) := by
  induction l with
  | nil => intro x m; cases m
  | cons a t ih =>
    have h := List.pairwise_cons.1 h; have ih := ih h.2; intro x m k
    cases z : p a
    · rw [List.filter_cons_of_neg (by simp [z])] at m; rw [List.filter_cons_of_pos (by simp [z])] at k
      rcases List.mem_cons.1 k with k | k
      · have := h.1 x ((fi _ _).subset m); omega
      · exact ih x m k
    · rw [List.filter_cons_of_pos (by simp [z])] at m; rw [List.filter_cons_of_neg (by simp [z])] at k
      rcases List.mem_cons.1 m with m | m
      · have := h.1 x ((fi _ _).subset k); omega
      · exact ih x m k
theorem ia (l : List NftRule) (r : NftRule) : ruleIds (l ++ [r]) = ruleIds l ++ [r.rid] := by
  induction l with
  | nil => rfl
  | cons a t ih => exact congrArg (a.rid :: ·) ih
theorem gb (g : Bool) : genBit g < 3 := by cases g <;> decide
theorem ga : ∀ g : Bool, ∀ m : Nat, m < 3 → ((m &&& genBit (!g)) == 0) = false → ((m &&& genBit g) == 0) = true := by decide
theorem sb (s s' : NftState) (h : V2 s) (e : (ruleIds s'.rules).Sublist (ruleIds s.rules)) (g : ∀ r ∈ s'.rules, r.genmask < 3)
    (e1 : s'.nextRid = s.nextRid) (e2 : s'.deferredDestroy = s.deferredDestroy) (e3 : s'.freedIds = s.freedIds) (e4 : s'.gencursor = s.gencursor) : V2 s' := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩ := h; rw [rv] at h1; rw [dj] at h5 h6
  refine ⟨⟨(rv _ _).2 ⟨h1.1.sublist e, fun x m => by rw [e1]; exact h1.2.1 x (e.subset m), fun r m => Nat.lt_succ_of_lt (g r m)⟩, by rw [e1, e2]; exact h2, by rw [e4, e2]; exact h3, by rw [e1, e3]; exact h4, (dj _ _).2 (fun x m => by rw [e2]; exact h5 x (e.subset m)), (dj _ _).2 (fun x m => by rw [e3]; exact h6 x (e.subset m)), by rw [e2, e3]; exact h7⟩, g⟩
theorem step_ok (s : NftState) (o : NftOp) (h : V2 s) : V2 (stepNft s o) := by
  have h0 := h
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩ := h
  cases o with
  | beginTx =>
    simp only [stepNft]; split
    · exact sb s _ h0 (by show (ruleIds (clearGenmasks s.rules)).Sublist _; rw [(ci _).1]; exact List.Sublist.refl _) (fun r m => by rw [(ci _).2 r m]; decide) rfl rfl rfl rfl
    · exact h0
  | addRule =>
    simp only [stepNft]; split
    · rw [rv] at h1 h2; rw [al] at h4; rw [dj] at h5 h6
      have mm : ∀ x, x ∈ ruleIds (s.rules ++ [{ rid := s.nextRid, genmask := genBit s.gencursor }]) → x ∈ ruleIds s.rules ∨ x = s.nextRid := by
        intro x m; rw [ia] at m; exact (List.mem_append.1 m).imp id (fun m => List.mem_singleton.1 m)
      have gm : ∀ r, r ∈ s.rules ++ [{ rid := s.nextRid, genmask := genBit s.gencursor }] → r.genmask < 3 := by
        intro r m; rcases List.mem_append.1 m with m | m
        · exact h8 r m
        · rw [List.mem_singleton.1 m]; exact gb _
      refine ⟨⟨(rv _ _).2 ⟨?_, fun x m => ?_, fun r m => Nat.lt_succ_of_lt (gm r m)⟩, (rv _ _).2 ⟨h2.1, fun x m => Nat.lt_succ_of_lt (h2.2.1 x m), h2.2.2⟩, h3, (al _ _).2 (fun x m => Nat.lt_succ_of_lt (h4 x m)), (dj _ _).2 (fun x m k => ?_), (dj _ _).2 (fun x m k => ?_), h7⟩, gm⟩
      · show (ruleIds (s.rules ++ [_])).Pairwise _; rw [ia, List.pairwise_append]
        exact ⟨h1.1, List.pairwise_singleton _ _, fun a m b k => by rw [List.mem_singleton.1 k]; exact h1.2.1 a m⟩
      · rcases mm x m with m | m
        · exact Nat.lt_succ_of_lt (h1.2.1 x m)
        · rw [m]; exact Nat.lt_succ_self _
      · rcases mm x m with m | m
        · exact h5 x m k
        · have := h2.2.1 x k; omega
      · rcases mm x m with m | m
        · exact h6 x m k
        · have := h4 x k; omega
    · exact h0
  | delRule i =>
    simp only [stepNft]; split
    · refine sb s _ h0 (by show (ruleIds (markDeleted _ _ s.rules)).Sublist _; rw [(mi _ _ _).1]; exact List.Sublist.refl _) (fun r m => ?_) rfl rfl rfl rfl
      rcases (mi _ _ _).2 r m with m | m
      · rw [m]; exact gb _
      · exact h8 r m
    · exact h0
  | commitTx =>
    simp only [stepNft]; split
    · rw [rv] at h1; rw [dj] at h6
      have k : ∀ p : NftRule → Bool, rulesValid s.nextRid (s.rules.filter p) := fun p => (rv _ _).2 ⟨h1.1.sublist (fi _ _), fun x m => h1.2.1 x ((fi _ _).subset m), fun r m => h1.2.2 r (List.mem_filter.1 m).1⟩
      refine ⟨⟨k _, k _, (ad _ _).2 (fun r m => ?_), h4, (dj _ _).2 (fd _ _ h1.1), (dj _ _).2 (fun x m => h6 x ((fi _ _).subset m)), (dj _ _).2 (fun x m => h6 x ((fi _ _).subset m))⟩, fun r m => h8 r (List.mem_filter.1 m).1⟩
      obtain ⟨m, z⟩ := List.mem_filter.1 m; have z : isActiveIn (!s.gencursor) r = false := by simpa using z
      refine ⟨z, ?_⟩; show isActiveIn (!(!s.gencursor)) r = true; rw [Bool.not_not]; exact ga _ _ (h8 r m) z
    · exact h0
  | abortTx =>
    simp only [stepNft]; split
    · exact sb s _ h0 (abi _ _).1 (fun r m => by rw [(abi _ _).2 r m]; decide) rfl rfl rfl rfl
    · exact h0
  | enterReader => exact h0
  | exitCurReader => exact h0
  | exitOldReader => exact h0
  | rcuSync =>
    simp only [stepNft]; split
    · have q := (ci s.rules).1; rw [rv] at h1 h2; rw [al] at h4; rw [dj] at h5 h6
      refine ⟨⟨(rv _ _).2 ⟨?_, fun x m => ?_, fun r m => by rw [(ci _).2 r m]; decide⟩, trivial, trivial, (al _ _).2 (fun x m => ?_), (dj _ _).2 (fun x _ m => (by cases m)), (dj _ _).2 (fun x m k => ?_), trivial⟩, fun r m => by rw [(ci _).2 r m]; decide⟩
      · show (ruleIds (clearGenmasks s.rules)).Pairwise _; rw [q]; exact h1.1
      · have m : x ∈ ruleIds (clearGenmasks s.rules) := m; rw [q] at m; exact h1.2.1 x m
      · rcases List.mem_append.1 m with m | m
        · exact h4 x m
        · exact h2.2.1 x m
      · have m : x ∈ ruleIds (clearGenmasks s.rules) := m; rw [q] at m; rcases List.mem_append.1 k with k | k
        · exact h6 x m k
        · exact h5 x m k
    · exact h0
theorem ii : V2 initNft := ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩, fun _ m => (by cases m)⟩
theorem a1 (g : Bool) (i : Nat) (l : List NftRule) : activeView g (l ++ [{ rid := i, genmask := genBit g }]) = activeView g l := by
  induction l with
  | nil => cases g <;> simp [activeView, isActiveIn, genBit]
  | cons a t ih => simp only [List.cons_append, activeView, ih]
theorem a2 (g : Bool) (i : Nat) (l : List NftRule) : activeView g (markDeleted (genBit (!g)) i l) = activeView g l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [markDeleted]; split
                   · rename_i z; simp only [Bool.and_eq_true, beq_iff_eq] at z; simp only [activeView, isActiveIn, z.2]; cases g <;> simp [genBit]
                   · simp only [activeView, ih]
theorem a3 (g : Bool) (l : List NftRule) : activeView g (abortRules g l) = activeView g l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [abortRules, activeView]; split
                   · simp [activeView, isActiveIn, ih]
                   · exact ih
theorem a4 (g : Bool) (l : List NftRule) : activeView g (l.filter (isActiveIn g)) = activeView g l := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.filter_cons]; split
                   · simp only [activeView, ih]
                   · rename_i z; simp only [activeView, ih]; rw [if_neg z]
--nohint V2
--nohint v2
--nohint hm
--nohint dj
--nohint al
--nohint ad
--nohint rv
--nohint ci
--nohint mi
--nohint abi
--nohint fi
--nohint fd
--nohint ia
--nohint gb
--nohint ga
--nohint sb
--nohint ii
--nohint a1
--nohint a2
--nohint a3
--nohint a4



theorem run_ok (ops : List NftOp) : ∀ s, V2 s → V2 (runNft s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : V2 (initNft ) := by
  first | (simp [V2, initNft, genBit, isActiveIn, activeView, hasNat, ruleIds, disjointIds, markDeleted, abortRules, clearGenmasks, rulesValid, allDeferredFor, allLt, ValidNft, hasNat_iff, hasNat_f, hasNat_app, markDeleted_len_le, markDeleted_len_eq, abortRules_len_le, clearGenmasks_len_le, clearGenmasks_len_eq, allLt_cat, allLt_mono, allLt_lt, allDeferredFor_gp, allLt_gp, hasNat_app_or]; done) | grind [V2, initNft, genBit, isActiveIn, activeView, hasNat, ruleIds, disjointIds, markDeleted, abortRules, clearGenmasks, rulesValid, allDeferredFor, allLt, ValidNft, hasNat_iff, hasNat_f, hasNat_app, markDeleted_len_le, markDeleted_len_eq, abortRules_len_le, clearGenmasks_len_le, clearGenmasks_len_eq, allLt_cat, allLt_mono, allLt_lt, allDeferredFor_gp, allLt_gp, hasNat_app_or] | (simp [V2, initNft, genBit, isActiveIn, activeView, hasNat, ruleIds, disjointIds, markDeleted, abortRules, clearGenmasks, rulesValid, allDeferredFor, allLt, ValidNft, hasNat_iff, hasNat_f, hasNat_app, markDeleted_len_le, markDeleted_len_eq, abortRules_len_le, clearGenmasks_len_le, clearGenmasks_len_eq, allLt_cat, allLt_mono, allLt_lt, allDeferredFor_gp, allLt_gp, hasNat_app_or]; omega)
theorem reach_ok  (ops : List NftOp) : V2 (runNft (initNft ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runNft (initNft ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i ops; have q := v2 _ (run_ok ops _ ii); exact q.1
  · rename_i ops; have q := v2 _ (run_ok ops _ ii); exact q.2.1
  · rename_i ops; have q := v2 _ (run_ok ops _ ii); exact q.2.2.1
  · rename_i ops; have q := v2 _ (run_ok ops _ ii); exact q.2.2.2.1
  · rename_i ops; have q := v2 _ (run_ok ops _ ii); exact q.2.2.2.2.1
  · rename_i ops; have q := v2 _ (run_ok ops _ ii); exact q.2.2.2.2.2.1
  · rename_i ops; have q := v2 _ (run_ok ops _ ii); exact q.2.2.2.2.2.2
  · rename_i s i h; simp only [stepNft]; rw [if_pos h]; exact a1 _ _ _
  · rename_i s i h; simp only [stepNft]; rw [if_pos h]; exact a2 _ _ _
  · (simp_all [genBit, isActiveIn, activeView, hasNat, ruleIds, disjointIds, markDeleted, abortRules, clearGenmasks, rulesValid, allDeferredFor, allLt, initNft, stepNft, runNft, ValidNft, nftWitnessOps, hasNat_iff, hasNat_f, hasNat_app, markDeleted_len_le, markDeleted_len_eq, abortRules_len_le, clearGenmasks_len_le, clearGenmasks_len_eq, allLt_cat, allLt_mono, allLt_lt, allDeferredFor_gp, allLt_gp, hasNat_app_or]; done)
  · (simp_all [genBit, isActiveIn, activeView, hasNat, ruleIds, disjointIds, markDeleted, abortRules, clearGenmasks, rulesValid, allDeferredFor, allLt, initNft, stepNft, runNft, ValidNft, nftWitnessOps, hasNat_iff, hasNat_f, hasNat_app, markDeleted_len_le, markDeleted_len_eq, abortRules_len_le, clearGenmasks_len_le, clearGenmasks_len_eq, allLt_cat, allLt_mono, allLt_lt, allDeferredFor_gp, allLt_gp, hasNat_app_or]; done)
  · rename_i s h; simp only [stepNft]; rw [if_pos h]; exact a3 _ _
  · (simp_all [genBit, isActiveIn, activeView, hasNat, ruleIds, disjointIds, markDeleted, abortRules, clearGenmasks, rulesValid, allDeferredFor, allLt, initNft, stepNft, runNft, ValidNft, nftWitnessOps, hasNat_iff, hasNat_f, hasNat_app, markDeleted_len_le, markDeleted_len_eq, abortRules_len_le, clearGenmasks_len_le, clearGenmasks_len_eq, allLt_cat, allLt_mono, allLt_lt, allDeferredFor_gp, allLt_gp, hasNat_app_or]; done)
  · (simp_all [genBit, isActiveIn, activeView, hasNat, ruleIds, disjointIds, markDeleted, abortRules, clearGenmasks, rulesValid, allDeferredFor, allLt, initNft, stepNft, runNft, ValidNft, nftWitnessOps, hasNat_iff, hasNat_f, hasNat_app, markDeleted_len_le, markDeleted_len_eq, abortRules_len_le, clearGenmasks_len_le, clearGenmasks_len_eq, allLt_cat, allLt_mono, allLt_lt, allDeferredFor_gp, allLt_gp, hasNat_app_or]; done)
  · rename_i s h g d; simp only [stepNft]; rw [if_pos (by simp [h, g, d])]; exact a4 _ _
  · grind [V2, stepNft, genBit, isActiveIn, activeView, hasNat, ruleIds, disjointIds, markDeleted, abortRules, clearGenmasks, rulesValid, allDeferredFor, allLt, ValidNft, hasNat_iff, hasNat_f, hasNat_app, markDeleted_len_le, markDeleted_len_eq, abortRules_len_le, clearGenmasks_len_le, clearGenmasks_len_eq, allLt_cat, allLt_mono, allLt_lt, allDeferredFor_gp, allLt_gp, hasNat_app_or]
  · (simp_all [genBit, isActiveIn, activeView, hasNat, ruleIds, disjointIds, markDeleted, abortRules, clearGenmasks, rulesValid, allDeferredFor, allLt, initNft, stepNft, runNft, ValidNft, nftWitnessOps, hasNat_iff, hasNat_f, hasNat_app, markDeleted_len_le, markDeleted_len_eq, abortRules_len_le, clearGenmasks_len_le, clearGenmasks_len_eq, allLt_cat, allLt_mono, allLt_lt, allDeferredFor_gp, allLt_gp, hasNat_app_or]; done)
  · (simp_all [genBit, isActiveIn, activeView, hasNat, ruleIds, disjointIds, markDeleted, abortRules, clearGenmasks, rulesValid, allDeferredFor, allLt, initNft, stepNft, runNft, ValidNft, nftWitnessOps, hasNat_iff, hasNat_f, hasNat_app, markDeleted_len_le, markDeleted_len_eq, abortRules_len_le, clearGenmasks_len_le, clearGenmasks_len_eq, allLt_cat, allLt_mono, allLt_lt, allDeferredFor_gp, allLt_gp, hasNat_app_or]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (simp_all [genBit, isActiveIn, activeView, hasNat, ruleIds, disjointIds, markDeleted, abortRules, clearGenmasks, rulesValid, allDeferredFor, allLt, initNft, stepNft, runNft, ValidNft, nftWitnessOps, hasNat_iff, hasNat_f, hasNat_app, markDeleted_len_le, markDeleted_len_eq, abortRules_len_le, clearGenmasks_len_le, clearGenmasks_len_eq, allLt_cat, allLt_mono, allLt_lt, allDeferredFor_gp, allLt_gp, hasNat_app_or]; done)
  · (simp_all [genBit, isActiveIn, activeView, hasNat, ruleIds, disjointIds, markDeleted, abortRules, clearGenmasks, rulesValid, allDeferredFor, allLt, initNft, stepNft, runNft, ValidNft, nftWitnessOps, hasNat_iff, hasNat_f, hasNat_app, markDeleted_len_le, markDeleted_len_eq, abortRules_len_le, clearGenmasks_len_le, clearGenmasks_len_eq, allLt_cat, allLt_mono, allLt_lt, allDeferredFor_gp, allLt_gp, hasNat_app_or]; done)
  · decide +kernel
  · (simp_all [genBit, isActiveIn, activeView, hasNat, ruleIds, disjointIds, markDeleted, abortRules, clearGenmasks, rulesValid, allDeferredFor, allLt, initNft, stepNft, runNft, ValidNft, nftWitnessOps, hasNat_iff, hasNat_f, hasNat_app, markDeleted_len_le, markDeleted_len_eq, abortRules_len_le, clearGenmasks_len_le, clearGenmasks_len_eq, allLt_cat, allLt_mono, allLt_lt, allDeferredFor_gp, allLt_gp, hasNat_app_or]; done)
  · decide +kernel
  · decide +kernel
  · (simp_all [genBit, isActiveIn, activeView, hasNat, ruleIds, disjointIds, markDeleted, abortRules, clearGenmasks, rulesValid, allDeferredFor, allLt, initNft, stepNft, runNft, ValidNft, nftWitnessOps, hasNat_iff, hasNat_f, hasNat_app, markDeleted_len_le, markDeleted_len_eq, abortRules_len_le, clearGenmasks_len_le, clearGenmasks_len_eq, allLt_cat, allLt_mono, allLt_lt, allDeferredFor_gp, allLt_gp, hasNat_app_or]; done)
  · decide +kernel
  · decide +kernel
  · (simp_all [genBit, isActiveIn, activeView, hasNat, ruleIds, disjointIds, markDeleted, abortRules, clearGenmasks, rulesValid, allDeferredFor, allLt, initNft, stepNft, runNft, ValidNft, nftWitnessOps, hasNat_iff, hasNat_f, hasNat_app, markDeleted_len_le, markDeleted_len_eq, abortRules_len_le, clearGenmasks_len_le, clearGenmasks_len_eq, allLt_cat, allLt_mono, allLt_lt, allDeferredFor_gp, allLt_gp, hasNat_app_or]; done)
  · (simp_all [genBit, isActiveIn, activeView, hasNat, ruleIds, disjointIds, markDeleted, abortRules, clearGenmasks, rulesValid, allDeferredFor, allLt, initNft, stepNft, runNft, ValidNft, nftWitnessOps, hasNat_iff, hasNat_f, hasNat_app, markDeleted_len_le, markDeleted_len_eq, abortRules_len_le, clearGenmasks_len_le, clearGenmasks_len_eq, allLt_cat, allLt_mono, allLt_lt, allDeferredFor_gp, allLt_gp, hasNat_app_or]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
