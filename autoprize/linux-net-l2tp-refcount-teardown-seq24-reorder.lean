/-
  AutoPrize (autoprize.org), problem linux-net-l2tp-refcount-teardown-seq24-reorder
  Accepted 2026-12-31, proof id 61243, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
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
theorem nd (l : List Nat) : NoDupNat l ↔ l.Pairwise (· ≠ ·) := by
  induction l with
  | nil => exact ⟨fun _ => List.Pairwise.nil, fun _ => trivial⟩
  | cons a r ih => exact ⟨fun h => List.Pairwise.cons (fun x m e => h.1 (by rw [e]; exact m)) (ih.1 h.2), fun h => by cases h with | cons a b => exact ⟨fun m => a _ m rfl, ih.2 b⟩⟩
theorem na (l : List Nat) (k : Nat) (h : NoDupNat l) (g : k ∉ l) : NoDupNat (l ++ [k]) :=
  (nd _).2 (List.pairwise_append.2 ⟨(nd _).1 h, List.pairwise_singleton _ _, fun a m b n e => g (by rw [← List.mem_singleton.1 n, ← e]; exact m)⟩)
theorem ns (l r : List Nat) (h : NoDupNat l) (g : r.Sublist l) : NoDupNat r := (nd _).2 (((nd _).1 h).sublist g)
theorem oi {α : Type} (o : Option α) (h : o.isSome = false) : o = none := by
  cases o with
  | none => rfl
  | some x => cases h
theorem pn (l r : List Nat) (h : l.Perm r) (g : NoDupNat r) : NoDupNat l := (nd _).2 ((h.pairwise_iff (fun h => Ne.symm h)).2 ((nd _).1 g))
theorem fp (i : Nat) (l : List Nat) (h : NoDupNat l) (m : i ∈ l) : l.Perm (i :: l.filter (· != i)) := by
  induction l with
  | nil => cases m
  | cons a t ih =>
    by_cases e : a = i
    · rw [List.filter_cons, if_neg (by simp [e]), List.filter_eq_self.2 (fun x k => by simp; intro q; exact h.1 (by rw [e, ← q]; exact k)), e]
    · rw [List.filter_cons, if_pos (by simp [e])]; rcases List.mem_cons.1 m with m | m
      · exact absurd m.symm e
      · exact ((ih h.2 m).cons a).trans (List.Perm.swap _ _ _)
theorem ds (a q : Nat) (h : a < seq24Mod) (g : q < seq24Mod) : (seq24Dist a q = 0 ↔ q = a) ∧ (q ≠ a → seq24Dist ((a + 1) % seq24Mod) q + 1 = seq24Dist a q) := by
  simp only [seq24Dist, seq24Mod] at *; omega
theorem dr (w f n : Nat) (b d : List Nat) (hf : b.length ≤ f) (hn : n < seq24Mod) (nb : NoDupNat b) (hb : ∀ q ∈ b, q < seq24Mod ∧ seq24Dist n q < w) : (drainReorder f n b d).1 < seq24Mod ∧ NoDupNat (drainReorder f n b d).2.1 ∧ (∀ q ∈ (drainReorder f n b d).2.1, q < seq24Mod ∧ 0 < seq24Dist (drainReorder f n b d).1 q ∧ seq24Dist (drainReorder f n b d).1 q < w) ∧ (drainReorder f n b d).2.1.length + (drainReorder f n b d).2.2.length = b.length + d.length := by
  induction f generalizing n b d with
  | zero => have : b = [] := List.length_eq_zero_iff.1 (by omega)
            rw [this]; exact ⟨hn, trivial, fun q m => (by cases m), rfl⟩
  | succ f ih =>
    simp only [drainReorder]; split
    · rename_i z; have z : n ∈ b := by simpa using z
      have L := (fp n b nb z).length_eq; rw [List.length_cons] at L
      have := ih ((n + 1) % seq24Mod) (b.filter (fun q => q != n)) (d ++ [n]) (by omega) (Nat.mod_lt _ (by decide)) (ns _ _ nb List.filter_sublist) fun q m => by
        have m : q ∈ b ∧ q ≠ n := by simpa using m
        have := hb q m.1; have := (ds n q hn this.1).2 m.2; exact ⟨(hb q m.1).1, by omega⟩
      refine ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.trans ?_⟩; simp only [List.length_append, List.length_singleton]; omega
    · rename_i z; have z : n ∉ b := by simpa using z
      exact ⟨hn, nb, fun q m => ⟨(hb q m).1, Nat.pos_of_ne_zero fun k => z (by rw [← (ds n q hn (hb q m).1).1.1 k]; exact m), (hb q m).2⟩, rfl⟩
theorem step_ok (s : L2tpState) (o : L2tpOp) (h : ValidL2tp s) : ValidL2tp (stepL2tp s o) := by
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  cases o with
  | createSession i =>
    simp only [stepL2tp]; split
    · exact h
    · rename_i z; have z : s.tunnelAlive = true ∧ s.tunnelFreed = false := by simpa using z
      split
      · exact h
      · rename_i y; exact ⟨h1, h2, ⟨by simpa using y, h3⟩, by simp only [List.length_cons]; omega, by simp [z.1, z.2], h6, h7, h8, h9⟩
  | deleteSession i =>
    simp only [stepL2tp]; split
    · exact h
    · rename_i z; have z : i ∈ s.sessions := by simpa using z
      have L := (fp i _ h3 z).length_eq; rw [List.length_cons] at L
      refine ⟨h1, h2, ns _ _ h3 List.filter_sublist, by (try dsimp only); omega, ?_, h6, h7, h8, h9⟩
      (try dsimp only); generalize s.sessions.filter (fun x => x != i) = l; cases s.tunnelAlive <;> cases l <;> simp
  | beginTunnelClose =>
    simp only [stepL2tp]; split
    · exact h
    · rename_i z; have z : s.tunnelAlive = true := by simpa using z
      refine ⟨h1, h2, h3, by rw [z] at h4; simp at h4 ⊢; omega, ?_, h6, h7, h8, h9⟩
      (try dsimp only); cases s.sessions <;> simp
  | recvData r =>
    have rl : r % seq24Mod < seq24Mod := Nat.mod_lt _ (by decide)
    simp only [stepL2tp]; split
    · exact h
    · split
      · have D := dr s.windowSize s.reorderBuf.length ((s.nr + 1) % seq24Mod) s.reorderBuf (s.deliveredSeqs ++ [r % seq24Mod]) (Nat.le_refl _) (Nat.mod_lt _ (by decide)) h7 fun q m => by
          have a := h8 q m; have := ds s.nr q h6 a.1; have := this.2 fun k => by have := this.1.2 k; omega
          exact ⟨a.1, by omega⟩
        revert D; generalize drainReorder _ _ _ _ = t; intro D; obtain ⟨a, b, c⟩ := t
        refine ⟨h1, h2, h3, h4, h5, D.1, D.2.1, D.2.2.1, ?_⟩
        have := D.2.2.2; simp only [List.length_append, List.length_singleton] at this ⊢; omega
      · rename_i z; split
        · exact h
        · split
          · exact h
          · rename_i y; split
            · exact h
            · rename_i x; refine ⟨h1, h2, h3, h4, h5, h6, ⟨by simpa using x, h7⟩, fun q m => ?_, by simp only [List.length_cons]; omega⟩
              rcases List.mem_cons.1 m with m | m
              · rw [m]; exact ⟨rl, Nat.pos_of_ne_zero (by simpa using z), Nat.lt_of_not_le y⟩
              · exact h8 q m
theorem d0 (n m : Nat) (a : n < seq24Mod) (b : m < seq24Mod) : seq24Dist n m = 0 ↔ m = n := by
  unfold seq24Dist; rw [Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b]; generalize seq24Mod = M at *
  rcases Nat.lt_or_ge m n with c | c
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show m + M - n = (m - n) + M from by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
theorem ini (w n : Nat) : ValidL2tp (initL2tp w n) := ⟨Nat.le_max_left _ _, Nat.max_le.2 ⟨by decide, Nat.min_le_right _ _⟩, trivial, rfl, ⟨fun k => (by cases k), fun k => (by cases k.1)⟩, Nat.mod_lt _ (by decide), trivial, fun q m => (by cases m), rfl⟩
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint pn
--nohint fp
--nohint ds
--nohint dr



theorem run_ok (ops : List L2tpOp) : ∀ s, ValidL2tp s → ValidL2tp (runL2tp s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (windowSize initNr : Nat) : ValidL2tp (initL2tp windowSize initNr) := by
  first | (simp [ValidL2tp, initL2tp, seq24Mod, seq24Half, NoDupNat, seq24Dist, drainReorder, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, d0, ini]; done) | grind [ValidL2tp, initL2tp, seq24Mod, seq24Half, NoDupNat, seq24Dist, drainReorder, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, d0, ini] | (simp [ValidL2tp, initL2tp, seq24Mod, seq24Half, NoDupNat, seq24Dist, drainReorder, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, d0, ini]; omega)
theorem reach_ok (windowSize initNr : Nat) (ops : List L2tpOp) : ValidL2tp (runL2tp (initL2tp windowSize initNr) ops) := run_ok ops _ (init_ok windowSize initNr)
grind_pattern reach_ok => runL2tp (initL2tp windowSize initNr) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i a b; exact d0 _ _ a b
  · decide +kernel
  · decide +kernel
  · exact run_ok _ _ (ini _ _)
  · rename_i h n; have := List.length_pos_iff.2 n; have := h.2.2.2.1; omega
  · (simp_all [seq24Mod, seq24Half, NoDupNat, seq24Dist, drainReorder, initL2tp, stepL2tp, runL2tp, ValidL2tp, l2tpWitness, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, d0, ini]; done)
  · (simp_all [seq24Mod, seq24Half, NoDupNat, seq24Dist, drainReorder, initL2tp, stepL2tp, runL2tp, ValidL2tp, l2tpWitness, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, d0, ini]; done)
  · (simp_all [seq24Mod, seq24Half, NoDupNat, seq24Dist, drainReorder, initL2tp, stepL2tp, runL2tp, ValidL2tp, l2tpWitness, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, d0, ini]; done)
  · (simp_all [seq24Mod, seq24Half, NoDupNat, seq24Dist, drainReorder, initL2tp, stepL2tp, runL2tp, ValidL2tp, l2tpWitness, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, d0, ini]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
