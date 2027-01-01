/-
  AutoPrize (autoprize.org), problem linux-kvm-virt-coalesced-mmio-ring-zone-fsm
  Accepted 2026-12-31, proof id 60019, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem removeZone_len_le (b sz : Nat) (l : List MmioZone) : (removeZone b sz l).length ≤ l.length := by
  induction l <;> first | grind [removeZone] | grind (splits := 20) [removeZone, Option.isSome]
theorem removeZone_sub (b sz : Nat) (l : List MmioZone) (x : MmioZone) (h : x ∈ removeZone b sz l) : x ∈ l := by
  induction l <;> first | grind [removeZone] | grind (splits := 20) [removeZone, Option.isSome]
theorem PairwiseDisjoint_removeZone_p (b sz : Nat) (l : List MmioZone) (h : PairwiseDisjoint l) : PairwiseDisjoint (removeZone b sz l) := by
  induction l <;> first | grind [removeZone, PairwiseDisjoint, removeZone_sub] | grind (splits := 20) [removeZone, PairwiseDisjoint, removeZone_sub, Option.isSome]
theorem overlapsAny_gx (b sz : Nat) (l : List MmioZone) : overlapsAny b sz l = true ↔ ∃ x ∈ l, (zonesOverlap b sz x.base x.size) := by
  induction l <;> first | grind [overlapsAny] | grind (splits := 20) [overlapsAny, Option.isSome]
theorem inAnyZone_gx (addr : Nat) (l : List MmioZone) : inAnyZone addr l = true ↔ ∃ x ∈ l, (x.base ≤ addr && addr < x.base + x.size) := by
  induction l <;> first | grind [inAnyZone] | grind (splits := 20) [inAnyZone, Option.isSome]
theorem hasZone_gx (b sz : Nat) (l : List MmioZone) : hasZone b sz l = true ↔ ∃ x ∈ l, (x.base == b && x.size == sz) := by
  induction l <;> first | grind [hasZone] | grind (splits := 20) [hasZone, Option.isSome]
theorem removeZone_gm (b sz : Nat) (l : List MmioZone) (x : MmioZone) (h : x ∈ removeZone b sz l) : x ∈ l := by
  induction l <;> first | grind [removeZone] | grind (splits := 20) [removeZone, Option.isSome]
theorem removeZone_gk (b sz : Nat) (l : List MmioZone) (x : MmioZone) (h : x ∈ l) (hc : ¬(x.base == b && x.size == sz)) : x ∈ removeZone b sz l := by
  induction l <;> first | grind [removeZone] | grind (splits := 20) [removeZone, Option.isSome]
theorem removeZone_hasZone_gl (b sz : Nat) (l : List MmioZone) (h : hasZone b sz l = true) : (removeZone b sz l).length + 1 = l.length := by
  induction l <;> first | grind [removeZone, hasZone] | grind (splits := 20) [removeZone, hasZone, Option.isSome]
theorem overlapsAny_app_or (b sz : Nat) (l m : List MmioZone) : overlapsAny b sz (l ++ m) = (overlapsAny b sz l || overlapsAny b sz m) := by
  induction l <;> first | grind [overlapsAny] | grind (splits := 20) [overlapsAny, Option.isSome]
theorem inAnyZone_app_or (addr : Nat) (l m : List MmioZone) : inAnyZone addr (l ++ m) = (inAnyZone addr l || inAnyZone addr m) := by
  induction l <;> first | grind [inAnyZone] | grind (splits := 20) [inAnyZone, Option.isSome]
theorem hasZone_app_or (b sz : Nat) (l m : List MmioZone) : hasZone b sz (l ++ m) = (hasZone b sz l || hasZone b sz m) := by
  induction l <;> first | grind [hasZone] | grind (splits := 20) [hasZone, Option.isSome]
--w131
theorem md (x c : Nat) (h : x < 2 * c) : (x < c ∧ x % c = x) ∨ (c ≤ x ∧ x % c = x - c) := by
  by_cases g : x < c
  · exact Or.inl ⟨g, Nat.mod_eq_of_lt g⟩
  · refine Or.inr ⟨by omega, ?_⟩; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
theorem rg (c f l n : Nat) (h : 2 ≤ c) (h1 : f < c) (h2 : n < c) (h3 : l = (f + n) % c) : l < c ∧ (f = l ↔ n = 0) ∧ ((l + 1) % c = f ↔ n + 1 = c) := by
  have a := md (f + n) c (by omega); have hl : l < c := by omega
  have b := md (l + 1) c (by omega); omega
theorem oa (b z : Nat) (l : List MmioZone) (h : overlapsAny b z l = false) : ∀ w, w ∈ l → zonesOverlap b z w.base w.size = false := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [overlapsAny] at h; split at h
                   · cases h
                   · rename_i c; intro w hw; rcases List.mem_cons.1 hw with g | g
                     · rw [g]; simpa using c
                     · exact ih h w g
theorem rz (b z : Nat) (l : List MmioZone) (h : hasZone b z l = true) : l.length = (removeZone b z l).length + 1 := by
  induction l with
  | nil => simp [hasZone] at h
  | cons a t ih => simp only [hasZone] at h; simp only [removeZone]; split at h
                   · rename_i c; rw [if_pos c]; rfl
                   · rename_i c; rw [if_neg c]; simp [ih h]
theorem rm (b z : Nat) (l : List MmioZone) (h : PairwiseDisjoint l) : (∀ w, w ∈ removeZone b z l → w ∈ l) ∧ PairwiseDisjoint (removeZone b z l) := by
  induction l with
  | nil => exact ⟨by simp [removeZone], h⟩
  | cons a t ih => obtain ⟨p, q⟩ := ih h.2; simp only [removeZone]; split
                   · exact ⟨fun w hw => by simp [hw], h.2⟩
                   · exact ⟨fun w hw => (List.mem_cons.1 hw).elim (fun g => by simp [g]) (fun g => by simp [p w g]), fun w hw => h.1 w (p w hw), q⟩
theorem v0 (s : MmioState) (f l n a b : Nat) (h : ValidMmio s) (h1 : f < s.ringCap) (h2 : n < s.ringCap) (h3 : l = (f + n) % s.ringCap) (h4 : a = b + n) : ValidMmio { s with ringFirst := f, ringLast := l, ringCount := n, writesCoalesced := a, entriesDrained := b } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := h; have q := rg _ _ _ _ b1 h1 h2 h3
  exact ⟨b1, h1, q.1, h2, h3, q.2.1, q.2.2, b8, b9, b10, h4⟩
theorem v1 (s : MmioState) (h : ValidMmio s) (e : ¬ ((s.ringLast + 1) % s.ringCap == s.ringFirst) = true) : ValidMmio { s with ringLast := (s.ringLast + 1) % s.ringCap, ringCount := s.ringCount + 1, writesCoalesced := s.writesCoalesced + 1 } := by
  have q := v0 s s.ringFirst ((s.ringLast + 1) % s.ringCap) (s.ringCount + 1) (s.writesCoalesced + 1) s.entriesDrained h; obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := h; simp at e
  have z : s.ringCount + 1 ≠ s.ringCap := fun g => e (b7.2 g)
  exact q b2 (by omega) (by rw [b5, ← Nat.add_assoc, Nat.mod_add_mod]) (by omega)
theorem v2 (s : MmioState) (m : Nat) (h : ValidMmio s) : ValidMmio { s with ringFirst := (s.ringFirst + min m s.ringCount) % s.ringCap, ringCount := s.ringCount - min m s.ringCount, entriesDrained := s.entriesDrained + min m s.ringCount } := by
  have q := v0 s ((s.ringFirst + min m s.ringCount) % s.ringCap) s.ringLast (s.ringCount - min m s.ringCount) s.writesCoalesced (s.entriesDrained + min m s.ringCount) h; obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := h
  refine q (Nat.mod_lt _ (by omega)) (by omega) ?_ (by omega)
  rw [Nat.mod_add_mod, b5]; congr 1; omega
theorem v3 (s : MmioState) (b z : Nat) (h : ValidMmio s) (e : (decide (0 < z) && !overlapsAny b z s.zones) = true) : ValidMmio { s with zones := { base := b, size := z } :: s.zones, zonesRegistered := s.zonesRegistered + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := h; simp at e
  exact ⟨b1, b2, b3, b4, b5, b6, b7, fun w hw => (List.mem_cons.1 hw).elim (fun g => by rw [g]; exact e.1) (b8 w), ⟨oa _ _ _ e.2, b9⟩, by simp only [List.length_cons]; omega, b11⟩
theorem v4 (s : MmioState) (b z : Nat) (h : ValidMmio s) (e : hasZone b z s.zones = true) : ValidMmio { s with zones := removeZone b z s.zones, zonesUnregistered := s.zonesUnregistered + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := h; have q := rm b z _ b9; have r := rz _ _ _ e
  exact ⟨b1, b2, b3, b4, b5, b6, b7, fun w hw => b8 w (q.1 w hw), q.2, by dsimp only; omega, b11⟩
--stepalt have q := v1 s hv0 (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v2 s _ hv0; first | exact q.1 | exact q.2
--stepalt have q := v3 s _ _ hv0 (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v4 s _ _ hv0 (by assumption); first | exact q.1 | exact q.2

--nohint md
--nohint rg
--nohint oa
--nohint rz
--nohint rm
--nohint v0
--nohint v1
--nohint v2
--nohint v3
--nohint v4
theorem iz (c : Nat) : ValidMmio (initMmio c) := by
  have h1 : 2 ≤ (if c < 2 then 2 else c) := by split <;> omega
  have e : 0 = (0 + 0) % (if c < 2 then 2 else c) := by simp
  obtain ⟨p, q, r⟩ := rg _ 0 0 0 h1 (by omega) (by omega) e
  exact ⟨h1, p, p, p, e, q, r, by simp [initMmio], trivial, rfl, rfl⟩
--nohint iz
--genstep
theorem step_ok (s : MmioState) (op : MmioOp) (h : ValidMmio s) : ValidMmio (stepMmio s op) := by
  have hv0 := h
  cases op <;> (try simp only [stepMmio]) <;> (repeat' split) <;> first | exact hv0 | (exact v1 s hv0 (by assumption)) | (exact v2 s _ hv0) | (exact v3 s _ _ hv0 (by assumption)) | (exact v4 s _ _ hv0 (by assumption)) | (simp only [ValidMmio] at h ⊢; (repeat' (with_reducible apply And.intro)) <;> first | (assumption) | omega | (simp_all; done) | (simp_all; omega) | grind [zonesOverlap, overlapsAny, inAnyZone, hasZone, removeZone, PairwiseDisjoint] | simp_all [zonesOverlap, overlapsAny, inAnyZone, hasZone, removeZone, PairwiseDisjoint] | skip)
--endgenstep


theorem run_ok (ops : List MmioOp) : ∀ s, ValidMmio s → ValidMmio (runMmio s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

theorem rzz (ops : List MmioOp) : ∀ s : MmioState, ValidMmio s → ValidMmio (runMmio s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons o r ih => intro s h; exact ih _ (step_ok s o h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i c ops
    exact rzz ops _ (iz c)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMmio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [zonesOverlap, overlapsAny, inAnyZone, hasZone, removeZone, PairwiseDisjoint, removeZone_len_le, removeZone_sub, PairwiseDisjoint_removeZone_p, overlapsAny_gx, inAnyZone_gx, hasZone_gx, removeZone_gm, removeZone_gk, removeZone_hasZone_gl, overlapsAny_app_or, inAnyZone_app_or, hasZone_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMmio]) <;> (repeat' split) <;> first | rfl | grind [zonesOverlap, overlapsAny, inAnyZone, hasZone, removeZone, PairwiseDisjoint, removeZone_len_le, removeZone_sub, PairwiseDisjoint_removeZone_p, overlapsAny_gx, inAnyZone_gx, hasZone_gx, removeZone_gm, removeZone_gk, removeZone_hasZone_gl, overlapsAny_app_or, inAnyZone_app_or, hasZone_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMmio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [zonesOverlap, overlapsAny, inAnyZone, hasZone, removeZone, PairwiseDisjoint, removeZone_len_le, removeZone_sub, PairwiseDisjoint_removeZone_p, overlapsAny_gx, inAnyZone_gx, hasZone_gx, removeZone_gm, removeZone_gk, removeZone_hasZone_gl, overlapsAny_app_or, inAnyZone_app_or, hasZone_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMmio]) <;> (repeat' split) <;> first | rfl | grind [zonesOverlap, overlapsAny, inAnyZone, hasZone, removeZone, PairwiseDisjoint, removeZone_len_le, removeZone_sub, PairwiseDisjoint_removeZone_p, overlapsAny_gx, inAnyZone_gx, hasZone_gx, removeZone_gm, removeZone_gk, removeZone_hasZone_gl, overlapsAny_app_or, inAnyZone_app_or, hasZone_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMmio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [zonesOverlap, overlapsAny, inAnyZone, hasZone, removeZone, PairwiseDisjoint, removeZone_len_le, removeZone_sub, PairwiseDisjoint_removeZone_p, overlapsAny_gx, inAnyZone_gx, hasZone_gx, removeZone_gm, removeZone_gk, removeZone_hasZone_gl, overlapsAny_app_or, inAnyZone_app_or, hasZone_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMmio]) <;> (repeat' split) <;> first | rfl | grind [zonesOverlap, overlapsAny, inAnyZone, hasZone, removeZone, PairwiseDisjoint, removeZone_len_le, removeZone_sub, PairwiseDisjoint_removeZone_p, overlapsAny_gx, inAnyZone_gx, hasZone_gx, removeZone_gm, removeZone_gk, removeZone_hasZone_gl, overlapsAny_app_or, inAnyZone_app_or, hasZone_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMmio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [zonesOverlap, overlapsAny, inAnyZone, hasZone, removeZone, PairwiseDisjoint, removeZone_len_le, removeZone_sub, PairwiseDisjoint_removeZone_p, overlapsAny_gx, inAnyZone_gx, hasZone_gx, removeZone_gm, removeZone_gk, removeZone_hasZone_gl, overlapsAny_app_or, inAnyZone_app_or, hasZone_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMmio]) <;> (repeat' split) <;> first | rfl | grind [zonesOverlap, overlapsAny, inAnyZone, hasZone, removeZone, PairwiseDisjoint, removeZone_len_le, removeZone_sub, PairwiseDisjoint_removeZone_p, overlapsAny_gx, inAnyZone_gx, hasZone_gx, removeZone_gm, removeZone_gk, removeZone_hasZone_gl, overlapsAny_app_or, inAnyZone_app_or, hasZone_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMmio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [zonesOverlap, overlapsAny, inAnyZone, hasZone, removeZone, PairwiseDisjoint, removeZone_len_le, removeZone_sub, PairwiseDisjoint_removeZone_p, overlapsAny_gx, inAnyZone_gx, hasZone_gx, removeZone_gm, removeZone_gk, removeZone_hasZone_gl, overlapsAny_app_or, inAnyZone_app_or, hasZone_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMmio]) <;> (repeat' split) <;> first | rfl | grind [zonesOverlap, overlapsAny, inAnyZone, hasZone, removeZone, PairwiseDisjoint, removeZone_len_le, removeZone_sub, PairwiseDisjoint_removeZone_p, overlapsAny_gx, inAnyZone_gx, hasZone_gx, removeZone_gm, removeZone_gk, removeZone_hasZone_gl, overlapsAny_app_or, inAnyZone_app_or, hasZone_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMmio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [zonesOverlap, overlapsAny, inAnyZone, hasZone, removeZone, PairwiseDisjoint, removeZone_len_le, removeZone_sub, PairwiseDisjoint_removeZone_p, overlapsAny_gx, inAnyZone_gx, hasZone_gx, removeZone_gm, removeZone_gk, removeZone_hasZone_gl, overlapsAny_app_or, inAnyZone_app_or, hasZone_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMmio]) <;> (repeat' split) <;> first | rfl | grind [zonesOverlap, overlapsAny, inAnyZone, hasZone, removeZone, PairwiseDisjoint, removeZone_len_le, removeZone_sub, PairwiseDisjoint_removeZone_p, overlapsAny_gx, inAnyZone_gx, hasZone_gx, removeZone_gm, removeZone_gk, removeZone_hasZone_gl, overlapsAny_app_or, inAnyZone_app_or, hasZone_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMmio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [zonesOverlap, overlapsAny, inAnyZone, hasZone, removeZone, PairwiseDisjoint, removeZone_len_le, removeZone_sub, PairwiseDisjoint_removeZone_p, overlapsAny_gx, inAnyZone_gx, hasZone_gx, removeZone_gm, removeZone_gk, removeZone_hasZone_gl, overlapsAny_app_or, inAnyZone_app_or, hasZone_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMmio]) <;> (repeat' split) <;> first | rfl | grind [zonesOverlap, overlapsAny, inAnyZone, hasZone, removeZone, PairwiseDisjoint, removeZone_len_le, removeZone_sub, PairwiseDisjoint_removeZone_p, overlapsAny_gx, inAnyZone_gx, hasZone_gx, removeZone_gm, removeZone_gk, removeZone_hasZone_gl, overlapsAny_app_or, inAnyZone_app_or, hasZone_app_or]))
  · grind [ValidMmio, stepMmio, zonesOverlap, overlapsAny, inAnyZone, hasZone, removeZone, PairwiseDisjoint, removeZone_len_le, removeZone_sub, PairwiseDisjoint_removeZone_p, overlapsAny_gx, inAnyZone_gx, hasZone_gx, removeZone_gm, removeZone_gk, removeZone_hasZone_gl, overlapsAny_app_or, inAnyZone_app_or, hasZone_app_or]
  · grind [ValidMmio, stepMmio, zonesOverlap, overlapsAny, inAnyZone, hasZone, removeZone, PairwiseDisjoint, removeZone_len_le, removeZone_sub, PairwiseDisjoint_removeZone_p, overlapsAny_gx, inAnyZone_gx, hasZone_gx, removeZone_gm, removeZone_gk, removeZone_hasZone_gl, overlapsAny_app_or, inAnyZone_app_or, hasZone_app_or]
  · (simp_all [zonesOverlap, overlapsAny, inAnyZone, hasZone, removeZone, PairwiseDisjoint, initMmio, stepMmio, runMmio, ValidMmio, mmioWitnessTrace, removeZone_len_le, removeZone_sub, PairwiseDisjoint_removeZone_p, overlapsAny_gx, inAnyZone_gx, hasZone_gx, removeZone_gm, removeZone_gk, removeZone_hasZone_gl, overlapsAny_app_or, inAnyZone_app_or, hasZone_app_or]; done)
  · (simp_all [zonesOverlap, overlapsAny, inAnyZone, hasZone, removeZone, PairwiseDisjoint, initMmio, stepMmio, runMmio, ValidMmio, mmioWitnessTrace, removeZone_len_le, removeZone_sub, PairwiseDisjoint_removeZone_p, overlapsAny_gx, inAnyZone_gx, hasZone_gx, removeZone_gm, removeZone_gk, removeZone_hasZone_gl, overlapsAny_app_or, inAnyZone_app_or, hasZone_app_or]; done)
  · (simp_all [zonesOverlap, overlapsAny, inAnyZone, hasZone, removeZone, PairwiseDisjoint, initMmio, stepMmio, runMmio, ValidMmio, mmioWitnessTrace, removeZone_len_le, removeZone_sub, PairwiseDisjoint_removeZone_p, overlapsAny_gx, inAnyZone_gx, hasZone_gx, removeZone_gm, removeZone_gk, removeZone_hasZone_gl, overlapsAny_app_or, inAnyZone_app_or, hasZone_app_or]; done)
  · (simp_all [zonesOverlap, overlapsAny, inAnyZone, hasZone, removeZone, PairwiseDisjoint, initMmio, stepMmio, runMmio, ValidMmio, mmioWitnessTrace, removeZone_len_le, removeZone_sub, PairwiseDisjoint_removeZone_p, overlapsAny_gx, inAnyZone_gx, hasZone_gx, removeZone_gm, removeZone_gk, removeZone_hasZone_gl, overlapsAny_app_or, inAnyZone_app_or, hasZone_app_or]; done)
  · grind [ValidMmio, stepMmio, zonesOverlap, overlapsAny, inAnyZone, hasZone, removeZone, PairwiseDisjoint, removeZone_len_le, removeZone_sub, PairwiseDisjoint_removeZone_p, overlapsAny_gx, inAnyZone_gx, hasZone_gx, removeZone_gm, removeZone_gk, removeZone_hasZone_gl, overlapsAny_app_or, inAnyZone_app_or, hasZone_app_or]
  · grind [ValidMmio, stepMmio, zonesOverlap, overlapsAny, inAnyZone, hasZone, removeZone, PairwiseDisjoint, removeZone_len_le, removeZone_sub, PairwiseDisjoint_removeZone_p, overlapsAny_gx, inAnyZone_gx, hasZone_gx, removeZone_gm, removeZone_gk, removeZone_hasZone_gl, overlapsAny_app_or, inAnyZone_app_or, hasZone_app_or]
  · grind [ValidMmio, stepMmio, zonesOverlap, overlapsAny, inAnyZone, hasZone, removeZone, PairwiseDisjoint, removeZone_len_le, removeZone_sub, PairwiseDisjoint_removeZone_p, overlapsAny_gx, inAnyZone_gx, hasZone_gx, removeZone_gm, removeZone_gk, removeZone_hasZone_gl, overlapsAny_app_or, inAnyZone_app_or, hasZone_app_or]
  · grind [ValidMmio, stepMmio, zonesOverlap, overlapsAny, inAnyZone, hasZone, removeZone, PairwiseDisjoint, removeZone_len_le, removeZone_sub, PairwiseDisjoint_removeZone_p, overlapsAny_gx, inAnyZone_gx, hasZone_gx, removeZone_gm, removeZone_gk, removeZone_hasZone_gl, overlapsAny_app_or, inAnyZone_app_or, hasZone_app_or]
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
