/-
  AutoPrize (autoprize.org), problem linux-drivers-vfio-iommu-type1-dma-dirty-fsm
  Accepted 2026-12-31, proof id 59808, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findDma_mem (k : Nat) (l : List VfioDma) (e : VfioDma) (h : findDma k l = some e) : e ∈ l ∧ e.iovaStart = k := by
  induction l <;> first | grind [findDma] | grind (splits := 20) [findDma, Option.isSome]
theorem findDma_none (k : Nat) (l : List VfioDma) (h : findDma k l = none) : ∀ e ∈ l, e.iovaStart ≠ k := by
  induction l <;> first | grind [findDma] | grind (splits := 20) [findDma, Option.isSome]
theorem findDma_isNone (k : Nat) (l : List VfioDma) (h : (findDma k l).isSome = false) : findDma k l = none := by
  induction l <;> first | grind [findDma, Option.isSome] | grind (splits := 20) [findDma, Option.isSome, Option.isSome]
theorem updateDma_mem (k : Nat) (fn : VfioDma → VfioDma) (l : List VfioDma) (x : VfioDma) (h : x ∈ updateDma k fn l) : x ∈ l ∨ ∃ e, findDma k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findDma, updateDma] | grind (splits := 20) [findDma, updateDma, Option.isSome]
theorem updateDma_same (k : Nat) (fn : VfioDma → VfioDma) (l : List VfioDma) (hf : ∀ e, (fn e).iovaStart = e.iovaStart) : findDma k (updateDma k fn l) = (findDma k l).map fn := by
  induction l <;> first | grind [findDma, updateDma] | grind (splits := 20) [findDma, updateDma, Option.isSome]
theorem updateDma_other (k j : Nat) (fn : VfioDma → VfioDma) (l : List VfioDma) (hf : ∀ e, (fn e).iovaStart = e.iovaStart) (h : j ≠ k) : findDma j (updateDma k fn l) = findDma j l := by
  induction l <;> first | grind [findDma, updateDma] | grind (splits := 20) [findDma, updateDma, Option.isSome]
theorem sumPinned_updateDma (k : Nat) (fn : VfioDma → VfioDma) (l : List VfioDma) (e : VfioDma) (h : findDma k l = some e) : sumPinned (updateDma k fn l) + (e.pinnedPages) = sumPinned l + ((fn e).pinnedPages) := by
  induction l <;> first | grind [findDma, updateDma, sumPinned] | grind (splits := 20) [findDma, updateDma, sumPinned, Option.isSome]
theorem sumPinned_findDma_le (k : Nat) (l : List VfioDma) (e : VfioDma) (h : findDma k l = some e) : (e.pinnedPages) ≤ sumPinned l := by
  induction l <;> first | grind [findDma, sumPinned] | grind (splits := 20) [findDma, sumPinned, Option.isSome]
theorem sumPinned_removeDma (k : Nat) (l : List VfioDma) (e : VfioDma) (h : findDma k l = some e) : sumPinned (removeDma k l) + (e.pinnedPages) = sumPinned l := by
  induction l <;> first | grind [findDma, removeDma, sumPinned] | grind (splits := 20) [findDma, removeDma, sumPinned, Option.isSome]
theorem removeDma_len (k : Nat) (l : List VfioDma) (e : VfioDma) (h : findDma k l = some e) : (removeDma k l).length + 1 = l.length := by
  induction l <;> first | grind [findDma, removeDma] | grind (splits := 20) [findDma, removeDma, Option.isSome]
theorem updateDma_length (k : Nat) (fn : VfioDma → VfioDma) (l : List VfioDma) : (updateDma k fn l).length = l.length := by
  induction l <;> first | grind [updateDma] | grind (splits := 20) [updateDma, Option.isSome]
theorem removeDma_mem (k : Nat) (l : List VfioDma) (x : VfioDma) (h : x ∈ removeDma k l) : x ∈ l := by
  induction l <;> first | grind [removeDma] | grind (splits := 20) [removeDma, Option.isSome]
theorem sumPinned_append (l m : List VfioDma) : sumPinned (l ++ m) = sumPinned l + sumPinned m := by
  induction l <;> first | grind [sumPinned] | grind (splits := 20) [sumPinned, Option.isSome]
theorem anyOverlap_gx (iova np : Nat) (l : List VfioDma) : anyOverlap iova np l = true ↔ ∃ x ∈ l, (intervalsOverlap iova np x.iovaStart x.npages) := by
  induction l <;> first | grind [anyOverlap] | grind (splits := 20) [anyOverlap, Option.isSome]
theorem findDma_gs (iova : Nat) (l : List VfioDma) (x : VfioDma) (h : findDma iova l = some x) : x ∈ l ∧ (x.iovaStart == iova) := by
  induction l <;> first | grind [findDma] | grind (splits := 20) [findDma, Option.isSome]
theorem findDma_gn (iova : Nat) (l : List VfioDma) (h : findDma iova l = none) : ∀ x ∈ l, ¬(x.iovaStart == iova) := by
  induction l <;> first | grind [findDma] | grind (splits := 20) [findDma, Option.isSome]
theorem removeDma_gm (iova : Nat) (l : List VfioDma) (x : VfioDma) (h : x ∈ removeDma iova l) : x ∈ l := by
  induction l <;> first | grind [removeDma] | grind (splits := 20) [removeDma, Option.isSome]
theorem removeDma_gk (iova : Nat) (l : List VfioDma) (x : VfioDma) (h : x ∈ l) (hc : ¬(x.iovaStart == iova)) : x ∈ removeDma iova l := by
  induction l <;> first | grind [removeDma] | grind (splits := 20) [removeDma, Option.isSome]
theorem removeDma_findDma_gl (iova : Nat) (l : List VfioDma) (h : (findDma iova l).isSome = true) : (removeDma iova l).length + 1 = l.length := by
  induction l <;> first | grind [removeDma, findDma, Option.isSome] | grind (splits := 20) [removeDma, findDma, Option.isSome, Option.isSome]
theorem anyOverlap_app_or (iova np : Nat) (l m : List VfioDma) : anyOverlap iova np (l ++ m) = (anyOverlap iova np l || anyOverlap iova np m) := by
  induction l <;> first | grind [anyOverlap] | grind (splits := 20) [anyOverlap, Option.isSome]
theorem sumPinned_app_add  (l m : List VfioDma) : sumPinned  (l ++ m) = sumPinned  l + sumPinned  m := by
  induction l <;> first | grind [sumPinned] | grind (splits := 20) [sumPinned, Option.isSome]
theorem sumPinned_findDma_fle  (k0 : Nat) (l0 : List VfioDma) (e0 : VfioDma) (h : findDma k0 l0 = some e0) : e0.pinnedPages ≤ sumPinned l0 := by
  induction l0 with
  | nil => simp [findDma] at h
  | cons a0 t0 ih =>
    simp only [findDma] at h; split at h
    · cases h; simp only [sumPinned]; omega
    · have := ih h; simp only [sumPinned]; omega
theorem sumPinned_removeDma_frm  (k0 : Nat) (l0 : List VfioDma) (e0 : VfioDma) (h : findDma k0 l0 = some e0) : sumPinned (removeDma k0 l0) + e0.pinnedPages = sumPinned l0 := by
  induction l0 with
  | nil => simp [findDma] at h
  | cons a0 t0 ih =>
    simp only [findDma] at h; simp only [removeDma]; split at h
    · rename_i c; cases h; simp only [c, if_true, sumPinned]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, sumPinned]; omega
--w135
theorem ao (b n : Nat) (l : List VfioDma) (h : anyOverlap b n l = false) : ∀ m, m ∈ l → intervalsOverlap b n m.iovaStart m.npages = false := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [anyOverlap, Bool.or_eq_false_iff] at h; intro m hm; rcases List.mem_cons.1 hm with g | g
                   · rw [g]; exact h.1
                   · exact ih h.2 m g
theorem pw (l : List VfioDma) : pairwiseDisjoint l ↔ l.Pairwise (fun a b => intervalsOverlap a.iovaStart a.npages b.iovaStart b.npages = false) := by
  induction l with
  | nil => simp [pairwiseDisjoint]
  | cons a t ih => rw [List.pairwise_cons, ← ih]; exact Iff.rfl
theorem mp (f : VfioDma → VfioDma) (hf : ∀ x, (f x).iovaStart = x.iovaStart ∧ (f x).npages = x.npages ∧ (f x).pinnedPages = x.pinnedPages) (l : List VfioDma) : (pairwiseDisjoint l → pairwiseDisjoint (l.map f)) ∧ sumPinned (l.map f) = sumPinned l := by
  induction l with
  | nil => exact ⟨id, rfl⟩
  | cons a t ih => refine ⟨fun h => ⟨fun x hx => ?_, ih.1 h.2⟩, by simp only [List.map_cons, sumPinned, ih.2, (hf a).2.2]⟩
                   obtain ⟨y, h1, h2⟩ := List.mem_map.1 hx; rw [← h2, (hf a).1, (hf a).2.1, (hf y).1, (hf y).2.1]; exact h.1 y h1
theorem up (k : Nat) (f : VfioDma → VfioDma) (hf : ∀ x, (f x).iovaStart = x.iovaStart ∧ (f x).npages = x.npages ∧ (f x).pinnedPages = x.pinnedPages) (l : List VfioDma) : (updateDma k f l).length = l.length ∧ sumPinned (updateDma k f l) = sumPinned l ∧ (∀ x ∈ updateDma k f l, ∃ y ∈ l, x.iovaStart = y.iovaStart ∧ x.npages = y.npages) ∧ (pairwiseDisjoint l → pairwiseDisjoint (updateDma k f l)) ∧ ∀ d, findDma k l = some d → d ∈ l ∧ ∀ x ∈ updateDma k f l, x ∈ l ∨ x = f d := by
  induction l with
  | nil => simp [updateDma, findDma]
  | cons a t ih => obtain ⟨p, q, r, u, v⟩ := ih; simp only [updateDma, findDma]; split
                   · refine ⟨rfl, by simp only [sumPinned, (hf a).2.2], fun x hx => ?_, fun h => ⟨fun x hx => ?_, h.2⟩, fun d e => ?_⟩
                     · rcases List.mem_cons.1 hx with g | g
                       · exact ⟨a, by simp, by rw [g]; exact ⟨(hf a).1, (hf a).2.1⟩⟩
                       · exact ⟨x, by simp [g], rfl, rfl⟩
                     · rw [(hf a).1, (hf a).2.1]; exact h.1 x hx
                     · cases e; exact ⟨by simp, fun x hx => (List.mem_cons.1 hx).elim Or.inr (fun g => Or.inl (by simp [g]))⟩
                   · refine ⟨by simp [p], by simp only [sumPinned, q], fun x hx => ?_, fun h => ⟨fun x hx => ?_, u h.2⟩, fun d e => ⟨by simp [(v d e).1], fun x hx => ?_⟩⟩
                     · rcases List.mem_cons.1 hx with g | g
                       · exact ⟨a, by simp, by rw [g]; exact ⟨rfl, rfl⟩⟩
                       · obtain ⟨y, y1, y2⟩ := r x g; exact ⟨y, by simp [y1], y2⟩
                     · obtain ⟨y, y1, y2, y3⟩ := r x hx; rw [y2, y3]; exact h.1 y y1
                     · rcases List.mem_cons.1 hx with g | g
                       · simp [g]
                       · rcases (v d e).2 x g with z | z <;> simp [z]
theorem rm (k : Nat) (l : List VfioDma) (d : VfioDma) (h : findDma k l = some d) : (removeDma k l).Sublist l ∧ l.length = (removeDma k l).length + 1 ∧ sumPinned (removeDma k l) + d.pinnedPages = sumPinned l := by
  induction l with
  | nil => simp [findDma] at h
  | cons a t ih => simp only [findDma] at h; simp only [removeDma]; split at h
                   · rename_i c; rw [if_pos c]; cases h; exact ⟨List.sublist_cons_self _ _, rfl, by simp only [sumPinned]; omega⟩
                   · rename_i c; rw [if_neg c]; obtain ⟨p, q, r⟩ := ih h; exact ⟨p.cons_cons a, by simp [q], by simp only [sumPinned]; omega⟩
theorem v1 (s : VfioState) (i n : Nat) (w : Bool) (h : ValidVfio s) (e : (decide (0 < n) && !anyOverlap i n s.dmas && decide (s.lockedPages + n ≤ s.rlimitMemlock)) = true) : ValidVfio { s with dmas := ⟨i, n, n, w, []⟩ :: s.dmas, lockedPages := s.lockedPages + n, totalMapped := s.totalMapped + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := h; simp at e; refine ⟨⟨ao _ _ _ e.1.2, b1⟩, fun d hd => ?_, by simp only [sumPinned]; omega, e.2, by simp only [List.length_cons]; omega⟩
  rcases List.mem_cons.1 hd with g | g
  · rw [g]; exact ⟨e.1.1, rfl, fun _ => rfl, by simp⟩
  · exact b2 d g
theorem v2 (s : VfioState) (i : Nat) (d : VfioDma) (h : ValidVfio s) (e : findDma i s.dmas = some d) : ValidVfio { s with dmas := removeDma i s.dmas, lockedPages := s.lockedPages - d.pinnedPages, totalUnmapped := s.totalUnmapped + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := h; obtain ⟨p, q, r⟩ := rm _ _ _ e
  exact ⟨(pw _).2 (((pw _).1 b1).sublist p), fun x hx => b2 x (p.subset hx), by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
theorem v3 (s : VfioState) (h : ValidVfio s) : ValidVfio { s with dirtyTracking := false, dmas := s.dmas.map (fun d => { d with dirtyPages := [] }) } := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := h; have q := mp (fun d => { d with dirtyPages := [] }) (fun _ => ⟨rfl, rfl, rfl⟩) s.dmas
  refine ⟨q.1 b1, fun x hx => ?_, b3.trans q.2.symm, b4, by simp only [List.length_map]; exact b5⟩
  obtain ⟨y, h1, h2⟩ := List.mem_map.1 hx; rw [← h2]; have := b2 y h1; exact ⟨this.1, this.2.1, fun _ => rfl, by simp⟩
theorem v4 (s : VfioState) (i : Nat) (p : List Nat) (d : VfioDma) (a b c g j : Nat) (h : ValidVfio s) (ht : s.dirtyTracking = true) (e : findDma i s.dmas = some d) (hp : ∀ o ∈ p, o < d.npages ∧ d.writable = true) (ha : a = s.totalMapped) (hb : b = s.totalUnmapped) : ValidVfio ⟨s.rlimitMemlock, s.lockedPages, s.dirtyTracking, updateDma i (fun x => { x with dirtyPages := p }) s.dmas, a, b, c, g, j⟩ := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := h; obtain ⟨q1, q2, _, q4, q5⟩ := up i (fun x => { x with dirtyPages := p }) (fun _ => ⟨rfl, rfl, rfl⟩) s.dmas; have z := q5 d e
  refine ⟨q4 b1, fun x hx => ?_, b3.trans q2.symm, b4, by dsimp only; rw [q1]; omega⟩
  rcases z.2 x hx with g | g
  · exact b2 x g
  · rw [g]; have := b2 d z.1; exact ⟨this.1, this.2.1, fun y => absurd (y.symm.trans ht) (by simp), hp⟩
theorem v5 (s : VfioState) (i o : Nat) (d : VfioDma) (h : ValidVfio s) (e : findDma i s.dmas = some d) (c : (d.writable && decide (o < d.npages)) = true) (ht : s.dirtyTracking = true) : ValidVfio { s with dmas := updateDma i (fun x => { x with dirtyPages := o :: d.dirtyPages }) s.dmas, totalDirtyMarks := s.totalDirtyMarks + 1 } := by
  simp at c; refine v4 s i _ d _ _ _ _ _ h ht e (fun y hy => ?_) rfl rfl; rcases List.mem_cons.1 hy with g | g
  · rw [g]; exact ⟨c.2, c.1⟩
  · exact (h.2.1 d ((up i id (fun _ => ⟨rfl, rfl, rfl⟩) _).2.2.2.2 d e).1).2.2.2 y g
theorem v6 (s : VfioState) (i : Nat) (d : VfioDma) (h : ValidVfio s) (e : findDma i s.dmas = some d) (ht : s.dirtyTracking = true) : ValidVfio { s with dmas := updateDma i (fun x => { x with dirtyPages := d.dirtyPages }) s.dmas, totalDirtyMarks := s.totalDirtyMarks + 1 } :=
  v4 s i _ d _ _ _ _ _ h ht e ((h.2.1 d ((up i id (fun _ => ⟨rfl, rfl, rfl⟩) _).2.2.2.2 d e).1).2.2.2) rfl rfl
theorem v7 (s : VfioState) (i : Nat) (h : ValidVfio s) (c : (s.dirtyTracking && findDma i s.dmas != none) = true) : ValidVfio { s with dmas := updateDma i (fun x => { x with dirtyPages := [] }) s.dmas, bitmapClears := s.bitmapClears + 1 } := by
  simp at c; cases e : findDma i s.dmas with
  | none => exact absurd e c.2
  | some d => exact v4 s i _ d _ _ _ _ _ h c.1 e (by simp) rfl rfl
--stepalt have q := v1 s _ _ _ hv0 (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v2 s _ _ hv0 (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v3 s hv0; first | exact q.1 | exact q.2
--stepalt have q := v5 s _ _ _ hv0 (by assumption) (by assumption) (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v6 s _ _ hv0 (by assumption) (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v7 s _ hv0 (by assumption); first | exact q.1 | exact q.2

--nohint ao
--nohint pw
--nohint mp
--nohint up
--nohint rm
--nohint v1
--nohint v2
--nohint v3
--nohint v4
--nohint v5
--nohint v6
--nohint v7
--genstep
theorem step_ok (s : VfioState) (op : VfioOp) (h : ValidVfio s) : ValidVfio (stepVfio s op) := by
  have hv0 := h
  cases op <;> (try simp only [stepVfio]) <;> (repeat' split) <;> first | exact hv0 | (exact v1 s _ _ _ hv0 (by assumption)) | (exact v2 s _ _ hv0 (by assumption)) | (exact v3 s hv0) | (exact v5 s _ _ _ hv0 (by assumption) (by assumption) (by assumption)) | (exact v6 s _ _ hv0 (by assumption) (by assumption)) | (exact v7 s _ hv0 (by assumption)) | (simp only [ValidVfio] at h ⊢; (repeat' (with_reducible apply And.intro)) <;> first | (assumption) | omega | (simp_all; done) | (simp_all; omega) | grind [intervalsOverlap, anyOverlap, findDma, updateDma, removeDma, pairwiseDisjoint, sumPinned] | simp_all [intervalsOverlap, anyOverlap, findDma, updateDma, removeDma, pairwiseDisjoint, sumPinned] | skip)
--endgenstep


theorem run_ok (ops : List VfioOp) : ∀ s, ValidVfio s → ValidVfio (runVfio s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (memlockLimit : Nat) : ValidVfio (initVfio memlockLimit) := by
  first | (simp [ValidVfio, initVfio, intervalsOverlap, anyOverlap, findDma, updateDma, removeDma, pairwiseDisjoint, sumPinned, findDma_mem, findDma_none, findDma_isNone, updateDma_mem, updateDma_same, updateDma_other, sumPinned_updateDma, sumPinned_findDma_le, sumPinned_removeDma, removeDma_len, updateDma_length, removeDma_mem, sumPinned_append, anyOverlap_gx, findDma_gs, findDma_gn, removeDma_gm, removeDma_gk, removeDma_findDma_gl, anyOverlap_app_or, sumPinned_app_add, sumPinned_findDma_fle, sumPinned_removeDma_frm]; done) | grind [ValidVfio, initVfio, intervalsOverlap, anyOverlap, findDma, updateDma, removeDma, pairwiseDisjoint, sumPinned, findDma_mem, findDma_none, findDma_isNone, updateDma_mem, updateDma_same, updateDma_other, sumPinned_updateDma, sumPinned_findDma_le, sumPinned_removeDma, removeDma_len, updateDma_length, removeDma_mem, sumPinned_append, anyOverlap_gx, findDma_gs, findDma_gn, removeDma_gm, removeDma_gk, removeDma_findDma_gl, anyOverlap_app_or, sumPinned_app_add, sumPinned_findDma_fle, sumPinned_removeDma_frm] | (simp [ValidVfio, initVfio, intervalsOverlap, anyOverlap, findDma, updateDma, removeDma, pairwiseDisjoint, sumPinned, findDma_mem, findDma_none, findDma_isNone, updateDma_mem, updateDma_same, updateDma_other, sumPinned_updateDma, sumPinned_findDma_le, sumPinned_removeDma, removeDma_len, updateDma_length, removeDma_mem, sumPinned_append, anyOverlap_gx, findDma_gs, findDma_gn, removeDma_gm, removeDma_gk, removeDma_findDma_gl, anyOverlap_app_or, sumPinned_app_add, sumPinned_findDma_fle, sumPinned_removeDma_frm]; omega)
theorem reach_ok (memlockLimit : Nat) (ops : List VfioOp) : ValidVfio (runVfio (initVfio memlockLimit) ops) := run_ok ops _ (init_ok memlockLimit)
grind_pattern reach_ok => runVfio (initVfio memlockLimit) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidVfio, initVfio, intervalsOverlap, anyOverlap, findDma, updateDma, removeDma, pairwiseDisjoint, sumPinned, findDma_mem, findDma_none, findDma_isNone, updateDma_mem, updateDma_same, updateDma_other, sumPinned_updateDma, sumPinned_findDma_le, sumPinned_removeDma, removeDma_len, updateDma_length, removeDma_mem, sumPinned_append, anyOverlap_gx, findDma_gs, findDma_gn, removeDma_gm, removeDma_gk, removeDma_findDma_gl, anyOverlap_app_or, sumPinned_app_add, sumPinned_findDma_fle, sumPinned_removeDma_frm]; done) | grind [ValidVfio, initVfio, intervalsOverlap, anyOverlap, findDma, updateDma, removeDma, pairwiseDisjoint, sumPinned, findDma_mem, findDma_none, findDma_isNone, updateDma_mem, updateDma_same, updateDma_other, sumPinned_updateDma, sumPinned_findDma_le, sumPinned_removeDma, removeDma_len, updateDma_length, removeDma_mem, sumPinned_append, anyOverlap_gx, findDma_gs, findDma_gn, removeDma_gm, removeDma_gk, removeDma_findDma_gl, anyOverlap_app_or, sumPinned_app_add, sumPinned_findDma_fle, sumPinned_removeDma_frm] | (simp [ValidVfio, initVfio, intervalsOverlap, anyOverlap, findDma, updateDma, removeDma, pairwiseDisjoint, sumPinned, findDma_mem, findDma_none, findDma_isNone, updateDma_mem, updateDma_same, updateDma_other, sumPinned_updateDma, sumPinned_findDma_le, sumPinned_removeDma, removeDma_len, updateDma_length, removeDma_mem, sumPinned_append, anyOverlap_gx, findDma_gs, findDma_gn, removeDma_gm, removeDma_gk, removeDma_findDma_gl, anyOverlap_app_or, sumPinned_app_add, sumPinned_findDma_fle, sumPinned_removeDma_frm]; omega))
  · grind [ValidVfio, stepVfio, intervalsOverlap, anyOverlap, findDma, updateDma, removeDma, pairwiseDisjoint, sumPinned, findDma_mem, findDma_none, findDma_isNone, updateDma_mem, updateDma_same, updateDma_other, sumPinned_updateDma, sumPinned_findDma_le, sumPinned_removeDma, removeDma_len, updateDma_length, removeDma_mem, sumPinned_append, anyOverlap_gx, findDma_gs, findDma_gn, removeDma_gm, removeDma_gk, removeDma_findDma_gl, anyOverlap_app_or, sumPinned_app_add, sumPinned_findDma_fle, sumPinned_removeDma_frm]
  · grind [ValidVfio, stepVfio, intervalsOverlap, anyOverlap, findDma, updateDma, removeDma, pairwiseDisjoint, sumPinned, findDma_mem, findDma_none, findDma_isNone, updateDma_mem, updateDma_same, updateDma_other, sumPinned_updateDma, sumPinned_findDma_le, sumPinned_removeDma, removeDma_len, updateDma_length, removeDma_mem, sumPinned_append, anyOverlap_gx, findDma_gs, findDma_gn, removeDma_gm, removeDma_gk, removeDma_findDma_gl, anyOverlap_app_or, sumPinned_app_add, sumPinned_findDma_fle, sumPinned_removeDma_frm]
  · grind [ValidVfio, stepVfio, intervalsOverlap, anyOverlap, findDma, updateDma, removeDma, pairwiseDisjoint, sumPinned, findDma_mem, findDma_none, findDma_isNone, updateDma_mem, updateDma_same, updateDma_other, sumPinned_updateDma, sumPinned_findDma_le, sumPinned_removeDma, removeDma_len, updateDma_length, removeDma_mem, sumPinned_append, anyOverlap_gx, findDma_gs, findDma_gn, removeDma_gm, removeDma_gk, removeDma_findDma_gl, anyOverlap_app_or, sumPinned_app_add, sumPinned_findDma_fle, sumPinned_removeDma_frm]
  · grind [ValidVfio, stepVfio, intervalsOverlap, anyOverlap, findDma, updateDma, removeDma, pairwiseDisjoint, sumPinned, findDma_mem, findDma_none, findDma_isNone, updateDma_mem, updateDma_same, updateDma_other, sumPinned_updateDma, sumPinned_findDma_le, sumPinned_removeDma, removeDma_len, updateDma_length, removeDma_mem, sumPinned_append, anyOverlap_gx, findDma_gs, findDma_gn, removeDma_gm, removeDma_gk, removeDma_findDma_gl, anyOverlap_app_or, sumPinned_app_add, sumPinned_findDma_fle, sumPinned_removeDma_frm]
  · grind [ValidVfio, stepVfio, intervalsOverlap, anyOverlap, findDma, updateDma, removeDma, pairwiseDisjoint, sumPinned, findDma_mem, findDma_none, findDma_isNone, updateDma_mem, updateDma_same, updateDma_other, sumPinned_updateDma, sumPinned_findDma_le, sumPinned_removeDma, removeDma_len, updateDma_length, removeDma_mem, sumPinned_append, anyOverlap_gx, findDma_gs, findDma_gn, removeDma_gm, removeDma_gk, removeDma_findDma_gl, anyOverlap_app_or, sumPinned_app_add, sumPinned_findDma_fle, sumPinned_removeDma_frm]
  · grind [ValidVfio, stepVfio, intervalsOverlap, anyOverlap, findDma, updateDma, removeDma, pairwiseDisjoint, sumPinned, findDma_mem, findDma_none, findDma_isNone, updateDma_mem, updateDma_same, updateDma_other, sumPinned_updateDma, sumPinned_findDma_le, sumPinned_removeDma, removeDma_len, updateDma_length, removeDma_mem, sumPinned_append, anyOverlap_gx, findDma_gs, findDma_gn, removeDma_gm, removeDma_gk, removeDma_findDma_gl, anyOverlap_app_or, sumPinned_app_add, sumPinned_findDma_fle, sumPinned_removeDma_frm]
  · (simp_all [intervalsOverlap, anyOverlap, findDma, updateDma, removeDma, pairwiseDisjoint, sumPinned, initVfio, stepVfio, runVfio, ValidVfio, vfioWitnessTrace, findDma_mem, findDma_none, findDma_isNone, updateDma_mem, updateDma_same, updateDma_other, sumPinned_updateDma, sumPinned_findDma_le, sumPinned_removeDma, removeDma_len, updateDma_length, removeDma_mem, sumPinned_append, anyOverlap_gx, findDma_gs, findDma_gn, removeDma_gm, removeDma_gk, removeDma_findDma_gl, anyOverlap_app_or, sumPinned_app_add, sumPinned_findDma_fle, sumPinned_removeDma_frm]; done)
  · (simp_all [intervalsOverlap, anyOverlap, findDma, updateDma, removeDma, pairwiseDisjoint, sumPinned, initVfio, stepVfio, runVfio, ValidVfio, vfioWitnessTrace, findDma_mem, findDma_none, findDma_isNone, updateDma_mem, updateDma_same, updateDma_other, sumPinned_updateDma, sumPinned_findDma_le, sumPinned_removeDma, removeDma_len, updateDma_length, removeDma_mem, sumPinned_append, anyOverlap_gx, findDma_gs, findDma_gn, removeDma_gm, removeDma_gk, removeDma_findDma_gl, anyOverlap_app_or, sumPinned_app_add, sumPinned_findDma_fle, sumPinned_removeDma_frm]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
