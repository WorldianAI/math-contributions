/-
  AutoPrize (autoprize.org), problem linux-kexec-segment-range-align-bounds
  Accepted 2026-12-31, proof id 61185, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getSeg_mem (k : Nat) (l : List KexecSegment) (e : KexecSegment) (h : getSeg k l = some e) : e ∈ l ∧ e.segId = k := by
  induction l <;> first | grind [getSeg] | grind (splits := 20) [getSeg, Option.isSome]
theorem getSeg_none (k : Nat) (l : List KexecSegment) (h : getSeg k l = none) : ∀ e ∈ l, e.segId ≠ k := by
  induction l <;> first | grind [getSeg] | grind (splits := 20) [getSeg, Option.isSome]
theorem getSeg_isNone (k : Nat) (l : List KexecSegment) (h : (getSeg k l).isSome = false) : getSeg k l = none := by
  induction l <;> first | grind [getSeg, Option.isSome] | grind (splits := 20) [getSeg, Option.isSome, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getSeg_gs (sid : Nat) (l : List KexecSegment) (x : KexecSegment) (h : getSeg sid l = some x) : x ∈ l ∧ (x.segId == sid) := by
  induction l <;> first | grind [getSeg] | grind (splits := 20) [getSeg, Option.isSome]
theorem getSeg_gn (sid : Nat) (l : List KexecSegment) (h : getSeg sid l = none) : ∀ x ∈ l, ¬(x.segId == sid) := by
  induction l <;> first | grind [getSeg] | grind (splits := 20) [getSeg, Option.isSome]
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
theorem NoDupNat_segId_ap_id (a : KexecSegment) (l : List KexecSegment) (h : NoDupNat (l.map (·.segId))) (h2 : ∀ x ∈ l, x.segId ≠ a.segId) : NoDupNat ((l ++ [a]).map (·.segId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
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
theorem NoDupNat_KexecSegment_segId_uq_hh (l : List KexecSegment) (hn : NoDupNat (l.map (·.segId))) (x y : KexecSegment) (hx : x ∈ l) (hy : y ∈ l) (e : x.segId = y.segId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_KexecSegment_segId_ax_hh (l : List KexecSegment) (a : KexecSegment) (hn : NoDupNat (l.map (·.segId))) (h : ∀ y ∈ l, y.segId ≠ a.segId) : NoDupNat ((l ++ [a]).map (·.segId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem removeSeg_xs_hh (sid0 : Nat) (l : List KexecSegment) (x : KexecSegment) (r : List KexecSegment) (h : (removeSeg sid0 l) = some (x, r)) : ∃ a b, l = a ++ x :: b ∧ r = a ++ b ∧ (x.segId == sid0) := by
  induction l generalizing r with
  | nil => simp [removeSeg] at h
  | cons a0 t ih =>
    simp only [removeSeg] at h ⊢
    first
    | (split at h
       · rename_i c; first | (cases h; exact ⟨[], t, rfl, by simp_all, by simp_all⟩) | exact ⟨a0, [], t, rfl, by simp_all, by simp_all⟩ | (simp_all; done)
       · rename_i c
         first
         | (obtain ⟨a, b, h1, h2, h3⟩ := ih h; exact ⟨a0 :: a, b, by rw [h1]; rfl, by simp_all, h3⟩)
         | (obtain ⟨y, a, b, h1, h2, h3⟩ := ih h; exact ⟨y, a0 :: a, b, by rw [h1]; rfl, by simp_all, h3⟩)
         | (split at h
            · cases h
            · rename_i e; cases h; obtain ⟨a, b, h1, h2, h3⟩ := ih _ e; exact ⟨a0 :: a, b, by rw [h1]; rfl, by rw [h2]; rfl, h3⟩)
         | (simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h; obtain ⟨⟨u, v⟩, e, e1, e2⟩ := h; subst e1; subst e2; obtain ⟨a, b, h1, h2, h3⟩ := ih _ e; exact ⟨a0 :: a, b, by rw [h1]; rfl, by rw [h2]; rfl, h3⟩))
    | grind
theorem removeSeg_xl (sid0 : Nat) (l : List KexecSegment) (x : KexecSegment) (r : List KexecSegment) (h : (removeSeg sid0 l) = some (x, r)) : r.length + 1 = l.length := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeSeg_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem removeSeg_xm (sid0 : Nat) (l : List KexecSegment) (x : KexecSegment) (r : List KexecSegment) (h : (removeSeg sid0 l) = some (x, r)) : x ∈ l ∧ (x.segId == sid0) := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeSeg_xs_hh (h := h)
  exact ⟨by rw [h1]; simp, h3⟩
theorem removeSeg_xu (sid0 : Nat) (l : List KexecSegment) (x : KexecSegment) (r : List KexecSegment) (h : (removeSeg sid0 l) = some (x, r)) (y : KexecSegment) (hy : y ∈ r) : y ∈ l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeSeg_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem removeSeg_xv (sid0 : Nat) (l : List KexecSegment) (x : KexecSegment) (r : List KexecSegment) (h : (removeSeg sid0 l) = some (x, r)) (y : KexecSegment) (hy : y ∈ l) (hc : ¬ (y.segId == sid0)) : y ∈ r := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeSeg_xs_hh (h := h)
  rw [h1] at hy; rw [h2]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g | g
  · exact Or.inl g
  · subst g; exact absurd h3 hc
  · exact Or.inr g
theorem removeSeg_segId_xn_hh (sid0 : Nat) (l : List KexecSegment) (x : KexecSegment) (r : List KexecSegment) (h : (removeSeg sid0 l) = some (x, r)) (hn : (l.map (·.segId)).Nodup) : (r.map (·.segId)).Nodup := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeSeg_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem NoDupNat_removeSeg_segId_xp (sid0 : Nat) (l : List KexecSegment) (x : KexecSegment) (r : List KexecSegment) (h : (removeSeg sid0 l) = some (x, r)) (hn : NoDupNat (l.map (·.segId))) : NoDupNat (r.map (·.segId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; exact removeSeg_segId_xn_hh (h := h) (hn := hn)
theorem getSeg_pk_hh (sid0 : Nat) (l : List KexecSegment) (e : KexecSegment) (h : getSeg sid0 l = some e) : e ∈ l ∧ (e.segId == sid0) := by
  induction l generalizing e with
  | nil => simp [getSeg] at h
  | cons a0 t ih => first | grind [getSeg] | (simp only [getSeg] at h; (repeat' split at h) <;> grind)
grind_pattern getSeg_pk_hh => getSeg sid0 l, some e
theorem getSeg_pk (sid0 : Nat) (l : List KexecSegment) (e : KexecSegment) (h : getSeg sid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getSeg] at h
  | cons a0 t ih => first | grind [getSeg] | (simp only [getSeg] at h; (repeat' split at h) <;> grind)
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
theorem gn (i : Nat) (l : List KexecSegment) (h : getSeg i l = none) : ∀ r ∈ l, r.segId ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getSeg] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List KexecSegment) (h : getSeg i l = none) : i ∉ l.map (·.segId) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
def cn (g : KexecSegment → Nat) : List KexecSegment → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : KexecSegment → Nat) (l : List KexecSegment) (x : KexecSegment) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem ff (g : KexecSegment → Nat) (l : List KexecSegment) (a : Nat) : l.foldl (fun acc x => acc + g x) a = a + cn g l := by
  induction l generalizing a with
  | nil => rfl
  | cons b t ih => simp only [List.foldl_cons, ih, cn]; omega
theorem s1 (l : List KexecSegment) : sumMemSz l = cn (fun g => g.memsz) l := (ff _ _ _).trans (Nat.zero_add _)
theorem s2 (p : Nat) (l : List KexecSegment) : sumPages p l = cn (fun g => g.memsz / p) l := (ff _ _ _).trans (Nat.zero_add _)
theorem rr (i : Nat) (l : List KexecSegment) (g : KexecSegment) (r : List KexecSegment) (h : removeSeg i l = some (g, r)) : g ∈ l ∧ r.Sublist l ∧ ∀ f, cn f r + f g = cn f l := by
  induction l generalizing r with
  | nil => cases h
  | cons a t ih =>
    simp only [removeSeg] at h; split at h
    · cases h; exact ⟨by simp, List.sublist_cons_self _ _, fun f => by simp only [cn]; omega⟩
    · split at h
      · cases h
      · rename_i x y e; cases h; obtain ⟨a1, a2, a3⟩ := ih _ e; exact ⟨List.mem_cons_of_mem _ a1, a2.cons₂ _, fun f => by have := a3 f; simp only [cn]; omega⟩
theorem pw (l : List KexecSegment) (n : NoDupNat (l.map (·.segId))) (h : ∀ a ∈ l, ∀ b ∈ l, a.segId ≠ b.segId → DisjointSeg a b) : l.Pairwise DisjointSeg := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih => exact List.pairwise_cons.2 ⟨fun x m => h a (by simp) x (List.mem_cons_of_mem _ m) fun e => n.1 (List.mem_map.2 ⟨x, m, e.symm⟩), ih n.2 fun x m y k => h x (List.mem_cons_of_mem _ m) y (List.mem_cons_of_mem _ k)⟩
theorem fs (p : KexecSegment → Bool) (f : KexecSegment → Nat) (l : List KexecSegment) : cn f (l.filter p) + cn f (l.filter (fun x => !(p x))) = cn f l := by
  induction l with
  | nil => rfl
  | cons a t ih => cases e : p a <;> simp only [List.filter_cons, e, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false, cn] <;> omega
theorem pk (n : Nat) (l : List KexecSegment) (hn : l.length ≤ n) (lo hi : Nat) (k : lo ≤ hi) (p : l.Pairwise DisjointSeg) (h : ∀ g ∈ l, lo ≤ g.mem ∧ g.mem + g.memsz ≤ hi) : cn (fun g => g.memsz) l ≤ hi - lo := by
  induction n generalizing l lo hi with
  | zero => cases l with
            | nil => exact Nat.zero_le _
            | cons a t => simp at hn
  | succ n ih =>
    cases l with
    | nil => exact Nat.zero_le _
    | cons a t =>
      have q := List.pairwise_cons.1 p; have ha := h a (by simp); simp only [List.length_cons] at hn
      have F := fs (fun x => decide (x.mem + x.memsz ≤ a.mem)) (fun g => g.memsz) t
      have L := ih (t.filter (fun x => decide (x.mem + x.memsz ≤ a.mem))) (Nat.le_trans (List.length_filter_le _ _) (by omega)) lo a.mem ha.1 (q.2.sublist List.filter_sublist) (fun g m => by
        have m := List.mem_filter.1 m; have := h g (List.mem_cons_of_mem _ m.1); have := m.2; simp only [decide_eq_true_eq] at this; omega)
      have R := ih (t.filter (fun x => !decide (x.mem + x.memsz ≤ a.mem))) (Nat.le_trans (List.length_filter_le _ _) (by omega)) (a.mem + a.memsz) hi ha.2 (q.2.sublist List.filter_sublist) (fun g m => by
        have m := List.mem_filter.1 m; have := h g (List.mem_cons_of_mem _ m.1); have := m.2; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
        rcases q.1 g m.1 with d | d <;> omega)
      simp only [cn]; omega
theorem c7 (s : KexecState) (h : ValidKexec s) : s.totalBytes ≤ s.maxPhysAddr - s.minPhysAddr := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ha, hb, hc, hd⟩ := h
  rw [h8, s1]; exact pk _ _ (Nat.le_refl _) _ _ h2 (pw _ h7 hd) fun g m => ⟨(hc g m).2.2.2.2.1, (hc g m).2.2.2.2.2⟩
theorem step_ok (s : KexecState) (o : KexecOp) (h : ValidKexec s) : ValidKexec (stepKexec s o) := by
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ha, hb, hc, hd⟩ := h
  cases o with
  | commitLoad =>
    simp only [stepKexec]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, List.isEmpty_iff] at z; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ha, fun _ => z.2, hc, hd⟩
  | unload => exact ⟨h1, h2, h3, h4, h5, Nat.zero_le _, trivial, rfl, rfl, Nat.zero_mul _, fun k => (by cases k), fun g m => (by cases m), fun a m => (by cases m)⟩
  | removeSegment i =>
    simp only [stepKexec]; split
    · exact h
    · rename_i nl; split
      · exact h
      · rename_i g r e; obtain ⟨a1, a2, a3⟩ := rr _ _ _ _ e; have b1 := a3 (fun g => g.memsz); have b2 := a3 (fun g => g.memsz / s.pageSize); rw [s1] at h8; rw [s2] at h9
        have dv : g.memsz / s.pageSize * s.pageSize = g.memsz := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (hc g a1).2.2.2.1)
        (try dsimp only at b1 b2)
        exact ⟨h1, h2, h3, h4, h5, Nat.le_trans a2.length_le h6, ns _ _ h7 (a2.map _), by dsimp only; rw [s1]; omega, by dsimp only; rw [s2]; omega, by dsimp only; rw [Nat.sub_mul, dv, ha], fun k => absurd k nl, fun x m => hc x (a2.subset m), fun x m y k => hd x (a2.subset m) y (a2.subset k)⟩
  | addSegment i m z b =>
    simp only [stepKexec]; split
    · exact h
    · rename_i y; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, decide_eq_false_iff_not, beq_eq_false_iff_ne, bne_eq_false_iff_eq, overlapsAny, List.any_eq_false, segOverlaps, decide_eq_true_eq] at y
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨y1, y2⟩, y3⟩, y4⟩, y5⟩, y6⟩, y7⟩, y8⟩, y9⟩, ya⟩ := y
      have dv : z / s.pageSize * s.pageSize = z := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero y7)
      have D : ∀ g ∈ s.segments, DisjointSeg g ⟨i, m, z, b⟩ := fun g k => by have := ya g k; show _ ≤ m ∨ m + z ≤ _; omega
      refine ⟨h1, h2, h3, h4, h5, by simp only [List.length_append, List.length_cons, List.length_nil]; omega, by dsimp only; rw [List.map_append]; exact na _ _ h7 (gk _ _ (oi _ y3)), by dsimp only; rw [s1, ca, ← s1, h8], by dsimp only; rw [s2, ca, ← s2, h9], by dsimp only; rw [Nat.add_mul, dv, ha], fun k => (by dsimp only at k; rw [y1] at k; cases k), fun g k => ?_, fun g k t n d => ?_⟩
      · rcases List.mem_append.1 k with k | k
        · exact hc g k
        · rw [List.mem_singleton.1 k]; dsimp only; exact ⟨by omega, by omega, y6, y7, by omega, by omega⟩
      · rcases List.mem_append.1 k with k | k <;> rcases List.mem_append.1 n with n | n
        · exact hd g k t n d
        · rw [List.mem_singleton.1 n]; exact D g k
        · rw [List.mem_singleton.1 k]; exact (D t n).symm
        · rw [List.mem_singleton.1 k, List.mem_singleton.1 n] at d; exact absurd rfl d
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint gn
--nohint gk
--nohint cn
--nohint ca
--nohint ff
--nohint s1
--nohint s2
--nohint rr
--nohint pw
--nohint fs
--nohint pk
--nohint c7



theorem run_ok (ops : List KexecOp) : ∀ s, ValidKexec s → ValidKexec (runKexec s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidKexec, initKexec, NoDupNat, getSeg, removeSeg, segOverlaps, overlapsAny, sumMemSz, sumPages, rejKexec, DisjointSeg, getSeg_mem, getSeg_none, getSeg_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSeg_gs, getSeg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_segId_ap_id, removeSeg_xl, removeSeg_xm, removeSeg_xu, removeSeg_xv, NoDupNat_removeSeg_segId_xp, getSeg_pk]; done) | grind [ValidKexec, initKexec, NoDupNat, getSeg, removeSeg, segOverlaps, overlapsAny, sumMemSz, sumPages, rejKexec, DisjointSeg, getSeg_mem, getSeg_none, getSeg_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSeg_gs, getSeg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_segId_ap_id, removeSeg_xl, removeSeg_xm, removeSeg_xu, removeSeg_xv, NoDupNat_removeSeg_segId_xp, getSeg_pk] | (simp [ValidKexec, initKexec, NoDupNat, getSeg, removeSeg, segOverlaps, overlapsAny, sumMemSz, sumPages, rejKexec, DisjointSeg, getSeg_mem, getSeg_none, getSeg_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSeg_gs, getSeg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_segId_ap_id, removeSeg_xl, removeSeg_xm, removeSeg_xu, removeSeg_xv, NoDupNat_removeSeg_segId_xp, getSeg_pk]; omega))
  · grind [ValidKexec, stepKexec, NoDupNat, getSeg, removeSeg, segOverlaps, overlapsAny, sumMemSz, sumPages, rejKexec, DisjointSeg, getSeg_mem, getSeg_none, getSeg_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSeg_gs, getSeg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_segId_ap_id, removeSeg_xl, removeSeg_xm, removeSeg_xu, removeSeg_xv, NoDupNat_removeSeg_segId_xp, getSeg_pk]
  · grind [ValidKexec, stepKexec, NoDupNat, getSeg, removeSeg, segOverlaps, overlapsAny, sumMemSz, sumPages, rejKexec, DisjointSeg, getSeg_mem, getSeg_none, getSeg_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSeg_gs, getSeg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_segId_ap_id, removeSeg_xl, removeSeg_xm, removeSeg_xu, removeSeg_xv, NoDupNat_removeSeg_segId_xp, getSeg_pk]
  · grind [ValidKexec, stepKexec, NoDupNat, getSeg, removeSeg, segOverlaps, overlapsAny, sumMemSz, sumPages, rejKexec, DisjointSeg, getSeg_mem, getSeg_none, getSeg_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSeg_gs, getSeg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_segId_ap_id, removeSeg_xl, removeSeg_xm, removeSeg_xu, removeSeg_xv, NoDupNat_removeSeg_segId_xp, getSeg_pk]
  · grind [ValidKexec, stepKexec, NoDupNat, getSeg, removeSeg, segOverlaps, overlapsAny, sumMemSz, sumPages, rejKexec, DisjointSeg, getSeg_mem, getSeg_none, getSeg_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSeg_gs, getSeg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_segId_ap_id, removeSeg_xl, removeSeg_xm, removeSeg_xu, removeSeg_xv, NoDupNat_removeSeg_segId_xp, getSeg_pk]
  · grind [ValidKexec, stepKexec, NoDupNat, getSeg, removeSeg, segOverlaps, overlapsAny, sumMemSz, sumPages, rejKexec, DisjointSeg, getSeg_mem, getSeg_none, getSeg_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSeg_gs, getSeg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_segId_ap_id, removeSeg_xl, removeSeg_xm, removeSeg_xu, removeSeg_xv, NoDupNat_removeSeg_segId_xp, getSeg_pk]
  · grind [ValidKexec, stepKexec, NoDupNat, getSeg, removeSeg, segOverlaps, overlapsAny, sumMemSz, sumPages, rejKexec, DisjointSeg, getSeg_mem, getSeg_none, getSeg_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSeg_gs, getSeg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_segId_ap_id, removeSeg_xl, removeSeg_xm, removeSeg_xu, removeSeg_xv, NoDupNat_removeSeg_segId_xp, getSeg_pk]
  · rename_i h; exact c7 _ h
  · rename_i h; exact (Nat.le_div_iff_mul_le h.1).2 (by rw [h.2.2.2.2.2.2.2.2.2.1]; exact c7 _ h)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
