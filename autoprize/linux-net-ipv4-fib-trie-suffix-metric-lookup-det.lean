/-
  AutoPrize (autoprize.org), problem linux-net-ipv4-fib-trie-suffix-metric-lookup-det
  Accepted 2026-12-31, proof id 61156, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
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
theorem pickBest_pk  (l : List FibRoute) : ∀ (acc0 : Option FibRoute) (e : FibRoute) (h : pickBest acc0 l = some e), acc0 = some e ∨ e ∈ l := by
  induction l with
  | nil => intro o e h; simp [pickBest] at h; simp [h]
  | cons a0 t ih => intro o e h; first | grind [pickBest] | (cases o <;> simp only [pickBest] at h <;> grind)
--auto
def Le (a b : FibRoute) : Prop := a.slen < b.slen ∨ (a.slen = b.slen ∧ a.metric ≤ b.metric)
theorem lt (a b c : FibRoute) (h : Le a b) (g : Le b c) : Le a c := by unfold Le at *; omega
theorem pb (l : List FibRoute) (acc : Option FibRoute) : (pickBest acc l = none → acc = none ∧ l = []) ∧ ∀ b, pickBest acc l = some b → (acc = some b ∨ b ∈ l) ∧ (∀ c, acc = some c → Le b c) ∧ ∀ x ∈ l, Le b x := by
  induction l generalizing acc with
  | nil => exact ⟨fun e => ⟨e, rfl⟩, fun b e => ⟨Or.inl e, fun c q => by cases e.symm.trans q; exact Or.inr ⟨rfl, Nat.le_refl _⟩, fun x m => (by cases m)⟩⟩
  | cons a r ih =>
    simp only [pickBest]; cases acc with
    | none =>
      dsimp only; refine ⟨fun e => ?_, fun b e => ?_⟩
      · have := ((ih _).1 e).1; cases this
      · obtain ⟨h1, h2, h3⟩ := (ih _).2 b e; refine ⟨Or.inr ?_, fun c q => (by cases q), fun x m => ?_⟩
        · rcases h1 with q | q
          · cases q; simp
          · exact List.mem_cons_of_mem _ q
        · rcases List.mem_cons.1 m with m | m
          · rw [m]; exact h2 a rfl
          · exact h3 x m
    | some c =>
      dsimp only; by_cases z : routeBetter a c = true
      · rw [if_pos z]; simp only [routeBetter, decide_eq_true_eq] at z; refine ⟨fun e => ?_, fun b e => ?_⟩
        · have := ((ih _).1 e).1; cases this
        · obtain ⟨h1, h2, h3⟩ := (ih _).2 b e; have w := h2 a rfl; refine ⟨Or.inr ?_, fun c' q => ?_, fun x m => ?_⟩
          · rcases h1 with q | q
            · cases q; simp
            · exact List.mem_cons_of_mem _ q
          · cases q; exact lt _ _ _ w (by unfold Le; omega)
          · rcases List.mem_cons.1 m with m | m
            · rw [m]; exact w
            · exact h3 x m
      · rw [if_neg z]; simp only [routeBetter, decide_eq_true_eq] at z; refine ⟨fun e => ?_, fun b e => ?_⟩
        · have := ((ih _).1 e).1; cases this
        · obtain ⟨h1, h2, h3⟩ := (ih _).2 b e; have w := h2 c rfl; refine ⟨h1.imp id (List.mem_cons_of_mem _), h2, fun x m => ?_⟩
          rcases List.mem_cons.1 m with m | m
          · rw [m]; exact lt _ _ _ w (by unfold Le; omega)
          · exact h3 x m
theorem fl (l : List FibRoute) (d : Nat) (b : FibRoute) (e : fibLookup l d = some b) : b ∈ l ∧ matchesRoute b d = true ∧ ∀ r ∈ l, matchesRoute r d = true → Le b r := by
  obtain ⟨h1, _, h3⟩ := (pb _ _).2 b e; rcases h1 with q | q
  · cases q
  · have := List.mem_filter.1 q; exact ⟨this.1, this.2, fun r m g => h3 r (List.mem_filter.2 ⟨m, g⟩)⟩
theorem ln (l : List FibRoute) (d : Nat) (e : fibLookup l d = none) (r : FibRoute) (m : r ∈ l) : matchesRoute r d ≠ true := by
  have := ((pb _ _).1 e).2; intro g; have q := (List.mem_filter (p := fun r => matchesRoute r d)).2 ⟨m, g⟩; rw [this] at q; cases q
abbrev ky (r : FibRoute) : Nat × Nat × Nat := (r.prefixVal, r.slen, r.metric)
theorem ke (l : List FibRoute) (h : NoDup (l.map ky)) (a b : FibRoute) (ha : a ∈ l) (hb : b ∈ l) (e : ky a = ky b) : a = b := by
  induction l with
  | nil => cases ha
  | cons c r ih =>
    rcases List.mem_cons.1 ha with ha | ha <;> rcases List.mem_cons.1 hb with hb | hb
    · rw [ha, hb]
    · exact absurd (List.mem_map.2 ⟨b, hb, by rw [← e, ha]⟩) h.1
    · exact absurd (List.mem_map.2 ⟨a, ha, by rw [e, hb]⟩) h.1
    · exact ih h.2 ha hb
theorem px (a b : FibRoute) (d : Nat) (h : a.prefixVal % 2 ^ a.slen = 0) (g : b.prefixVal % 2 ^ b.slen = 0) (e : a.slen = b.slen) (m : matchesRoute a d = true) (n : matchesRoute b d = true) : a.prefixVal = b.prefixVal := by
  simp only [matchesRoute, decide_eq_true_eq] at m n; rw [e] at m h; have p := Nat.div_add_mod a.prefixVal (2 ^ b.slen); have q := Nat.div_add_mod b.prefixVal (2 ^ b.slen)
  rw [h, ← m] at p; rw [g, ← n] at q; exact p.symm.trans q
theorem cm (l : List FibRoute) (r : FibRoute) (m : r ∈ l) : r.slen ≤ computeMaxSlen l := by
  induction l with
  | nil => cases m
  | cons a t ih =>
    show _ ≤ max _ _; rcases List.mem_cons.1 m with m | m
    · rw [m]; omega
    · have := ih m; omega
theorem ce (l : List FibRoute) (h : l ≠ []) : ∃ r ∈ l, r.slen = computeMaxSlen l := by
  induction l with
  | nil => exact absurd rfl h
  | cons a t ih =>
    by_cases z : computeMaxSlen t ≤ a.slen
    · exact ⟨a, by simp, by show _ = max _ _; omega⟩
    · cases t with
      | nil => exact absurd (Nat.zero_le _) z
      | cons b u => obtain ⟨r, m, e⟩ := ih (by simp); exact ⟨r, List.mem_cons_of_mem _ m, by show _ = max _ _; omega⟩
theorem nf (p : FibRoute → Bool) (l : List FibRoute) (h : NoDup (l.map ky)) : NoDup ((l.filter p).map ky) := by
  induction l with
  | nil => trivial
  | cons a r ih => rw [List.filter_cons]; split
                   · refine ⟨fun m => h.1 ?_, ih h.2⟩; obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact List.mem_map.2 ⟨x, (List.mem_filter.1 m).1, q⟩
                   · exact ih h.2
theorem step_ok (s : FibState) (o : FibOp) (h : ValidFib s) : ValidFib (stepFib s o) := by
  have ⟨h1, h2, h3, h4, h5⟩ := h
  cases o with
  | insertRoute p l m n =>
    simp only [stepFib]; split
    · exact h
    · split
      · exact h
      · rename_i y z; have E : Nat.max s.maxSlen l = computeMaxSlen ({ prefixVal := canonicalPrefix p l, slen := l, metric := m, nhId := n } :: s.routes) := by
          show max _ _ = max _ _; dsimp only; omega
        refine ⟨⟨fun k => z ?_, h1⟩, by show max _ _ ≤ _; omega, E, fun r k => ?_, fun _ => by dsimp only; rw [E]; exact ce _ (by simp)⟩
        · obtain ⟨x, k, q⟩ := List.mem_map.1 k; simp only [Prod.mk.injEq] at q
          rw [List.any_eq_true]; exact ⟨x, k, by simp [q.1, q.2.1, q.2.2]⟩
        · show r.slen ≤ 32 ∧ r.slen ≤ max s.maxSlen l ∧ _; rcases List.mem_cons.1 k with k | k
          · rw [k]; exact ⟨by dsimp only; omega, by dsimp only; omega, Nat.mul_mod_left _ _⟩
          · have := h4 r k; exact ⟨this.1, by omega, this.2.2⟩
  | deleteRoute p l m =>
    simp only [stepFib]; split
    · exact h
    · refine ⟨nf _ _ h1, ?_, rfl, fun r k => ⟨(h4 r (List.mem_filter.1 k).1).1, cm _ r k, (h4 r (List.mem_filter.1 k).1).2.2⟩, ce _⟩
      dsimp only; by_cases z : s.routes.filter (fun r => !(r.prefixVal == canonicalPrefix p l && r.slen == l && r.metric == m)) = []
      · rw [z]; exact Nat.zero_le _
      · obtain ⟨r, k, e⟩ := ce _ z; rw [← e]; exact (h4 r (List.mem_filter.1 k).1).1
--nohint Le
--nohint lt
--nohint pb
--nohint fl
--nohint ln
--nohint ke
--nohint px
--nohint cm
--nohint ce
--nohint nf



theorem run_ok (ops : List FibOp) : ∀ s, ValidFib s → ValidFib (runFib s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidFib (initFib ) := by
  first | (simp [ValidFib, initFib, NoDup, canonicalPrefix, matchesRoute, routeBetter, pickBest, fibLookup, computeMaxSlen, pickBest_pk]; done) | grind [ValidFib, initFib, NoDup, canonicalPrefix, matchesRoute, routeBetter, pickBest, fibLookup, computeMaxSlen, pickBest_pk] | (simp [ValidFib, initFib, NoDup, canonicalPrefix, matchesRoute, routeBetter, pickBest, fibLookup, computeMaxSlen, pickBest_pk]; omega)
theorem reach_ok  (ops : List FibOp) : ValidFib (runFib (initFib ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runFib (initFib ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · ((try simp only [ValidFib, stepFib] at *); (repeat' split) <;> grind [Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, NoDup, canonicalPrefix, matchesRoute, routeBetter, pickBest, fibLookup, computeMaxSlen, pickBest_pk])
  · (with_reducible apply run_ok; first | (simp [ValidFib, initFib, NoDup, canonicalPrefix, matchesRoute, routeBetter, pickBest, fibLookup, computeMaxSlen, pickBest_pk]; done) | grind [ValidFib, initFib, NoDup, canonicalPrefix, matchesRoute, routeBetter, pickBest, fibLookup, computeMaxSlen, pickBest_pk] | (simp [ValidFib, initFib, NoDup, canonicalPrefix, matchesRoute, routeBetter, pickBest, fibLookup, computeMaxSlen, pickBest_pk]; omega))
  · rename_i s d h; cases a : fibLookup s.routes d with
    | none =>
      cases b : fibLookup s.routes.reverse d with
      | none => rfl
      | some y => have q := fl _ _ _ b; exact absurd q.2.1 (ln _ _ a y (List.mem_reverse.1 q.1))
    | some x =>
      have p := fl _ _ _ a; cases b : fibLookup s.routes.reverse d with
      | none => exact absurd p.2.1 (ln _ _ b x (List.mem_reverse.2 p.1))
      | some y =>
        have q := fl _ _ _ b; have qm := List.mem_reverse.1 q.1; have l1 := p.2.2 y qm q.2.1; have l2 := q.2.2 x (List.mem_reverse.2 p.1) p.2.1
        have e1 : x.slen = y.slen := by unfold Le at l1 l2; omega
        have e2 : x.metric = y.metric := by unfold Le at l1 l2; omega
        have e3 := px x y d (h.2.2.2.1 x p.1).2.2 (h.2.2.2.1 y qm).2.2 e1 p.2.1 q.2.1
        rw [ke _ h.1 x y p.1 qm (by simp only [ky, e1, e2, e3])]
  · rename_i h; exact (fl _ _ _ h).1
  · rename_i h; exact (fl _ _ _ h).2.1
  · rename_i b e r m g; exact (fl _ _ _ e).2.2 _ m g
  · grind [ValidFib, stepFib, NoDup, canonicalPrefix, matchesRoute, routeBetter, pickBest, fibLookup, computeMaxSlen, pickBest_pk]
  · grind [ValidFib, stepFib, NoDup, canonicalPrefix, matchesRoute, routeBetter, pickBest, fibLookup, computeMaxSlen, pickBest_pk]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
