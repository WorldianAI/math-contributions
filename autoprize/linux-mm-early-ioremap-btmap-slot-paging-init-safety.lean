/-
  AutoPrize (autoprize.org), problem linux-mm-early-ioremap-btmap-slot-paging-init-safety
  Accepted 2026-12-31, proof id 59669, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findBtmap_mem (k : Nat) (l : List BtmapSlot) (e : BtmapSlot) (h : findBtmap k l = some e) : e ∈ l ∧ e.slotId = k := by
  induction l <;> first | grind [findBtmap] | grind (splits := 20) [findBtmap, Option.isSome]
theorem findBtmap_none (k : Nat) (l : List BtmapSlot) (h : findBtmap k l = none) : ∀ e ∈ l, e.slotId ≠ k := by
  induction l <;> first | grind [findBtmap] | grind (splits := 20) [findBtmap, Option.isSome]
theorem findBtmap_isNone (k : Nat) (l : List BtmapSlot) (h : (findBtmap k l).isSome = false) : findBtmap k l = none := by
  induction l <;> first | grind [findBtmap, Option.isSome] | grind (splits := 20) [findBtmap, Option.isSome, Option.isSome]
theorem findBtmap_uniq (l : List BtmapSlot) (e : BtmapSlot) (hn : NoDupBtmapIds l) (h : e ∈ l) : findBtmap e.slotId l = some e := by
  induction l <;> first | grind [findBtmap, NoDupBtmapIds] | grind (splits := 20) [findBtmap, NoDupBtmapIds, Option.isSome]
theorem updBtmap_mem (k : Nat) (fn : BtmapSlot → BtmapSlot) (l : List BtmapSlot) (x : BtmapSlot) (h : x ∈ updBtmap k fn l) : x ∈ l ∨ ∃ e, findBtmap k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findBtmap, updBtmap] | grind (splits := 20) [findBtmap, updBtmap, Option.isSome]
theorem updBtmap_same (k : Nat) (fn : BtmapSlot → BtmapSlot) (l : List BtmapSlot) (hf : ∀ e, (fn e).slotId = e.slotId) : findBtmap k (updBtmap k fn l) = (findBtmap k l).map fn := by
  induction l <;> first | grind [findBtmap, updBtmap] | grind (splits := 20) [findBtmap, updBtmap, Option.isSome]
theorem updBtmap_other (k j : Nat) (fn : BtmapSlot → BtmapSlot) (l : List BtmapSlot) (hf : ∀ e, (fn e).slotId = e.slotId) (h : j ≠ k) : findBtmap j (updBtmap k fn l) = findBtmap j l := by
  induction l <;> first | grind [findBtmap, updBtmap] | grind (splits := 20) [findBtmap, updBtmap, Option.isSome]
theorem updBtmap_memk (k : Nat) (fn : BtmapSlot → BtmapSlot) (l : List BtmapSlot) (x : BtmapSlot) (hf : ∀ e, (fn e).slotId = e.slotId) (hn : NoDupBtmapIds l) (h : x ∈ updBtmap k fn l) : (x ∈ l ∧ x.slotId ≠ k) ∨ ∃ e, findBtmap k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findBtmap, updBtmap, NoDupBtmapIds, updBtmap_mem, findBtmap_mem] | grind (splits := 20) [findBtmap, updBtmap, NoDupBtmapIds, updBtmap_mem, findBtmap_mem, Option.isSome]
theorem sumBtmapPages_updBtmap (k : Nat) (fn : BtmapSlot → BtmapSlot) (l : List BtmapSlot) (e : BtmapSlot) (h : findBtmap k l = some e) : sumBtmapPages (updBtmap k fn l) + (e.mappedPages) = sumBtmapPages l + ((fn e).mappedPages) := by
  induction l <;> first | grind [findBtmap, updBtmap, sumBtmapPages] | grind (splits := 20) [findBtmap, updBtmap, sumBtmapPages, Option.isSome]
theorem sumBtmapPages_findBtmap_le (k : Nat) (l : List BtmapSlot) (e : BtmapSlot) (h : findBtmap k l = some e) : (e.mappedPages) ≤ sumBtmapPages l := by
  induction l <;> first | grind [findBtmap, sumBtmapPages] | grind (splits := 20) [findBtmap, sumBtmapPages, Option.isSome]
theorem updBtmap_length (k : Nat) (fn : BtmapSlot → BtmapSlot) (l : List BtmapSlot) : (updBtmap k fn l).length = l.length := by
  induction l <;> first | grind [updBtmap] | grind (splits := 20) [updBtmap, Option.isSome]
theorem NoDupBtmapIds_updBtmap (k : Nat) (fn : BtmapSlot → BtmapSlot) (l : List BtmapSlot) (hf : ∀ e, (fn e).slotId = e.slotId) (h : NoDupBtmapIds l) : NoDupBtmapIds (updBtmap k fn l) := by
  induction l <;> first | grind [updBtmap, NoDupBtmapIds, findBtmap_mem, updBtmap_mem] | grind (splits := 20) [updBtmap, NoDupBtmapIds, findBtmap_mem, updBtmap_mem, Option.isSome]
theorem sumBtmapPages_append (l m : List BtmapSlot) : sumBtmapPages (l ++ m) = sumBtmapPages l + sumBtmapPages m := by
  induction l <;> first | grind [sumBtmapPages] | grind (splits := 20) [sumBtmapPages, Option.isSome]
theorem NoDupBtmapIds_append (l : List BtmapSlot) (a : BtmapSlot) (h : NoDupBtmapIds l) (h2 : ∀ x ∈ l, x.slotId ≠ a.slotId) : NoDupBtmapIds (l ++ [a]) := by
  induction l <;> first | grind [NoDupBtmapIds] | grind (splits := 20) [NoDupBtmapIds, Option.isSome]
theorem NoDupBtmapIds_cat_slotId (l m : List BtmapSlot) : NoDupBtmapIds (l ++ m) ↔ NoDupBtmapIds l ∧ NoDupBtmapIds m ∧ ∀ x ∈ l, ∀ y ∈ m, x.slotId ≠ y.slotId := by
  induction l <;> first | grind [NoDupBtmapIds] | grind (splits := 20) [NoDupBtmapIds, Option.isSome]
theorem findBtmap_gs (sid : Nat) (l : List BtmapSlot) (x : BtmapSlot) (h : findBtmap sid l = some x) : x ∈ l ∧ (x.slotId == sid) := by
  induction l <;> first | grind [findBtmap] | grind (splits := 20) [findBtmap, Option.isSome]
theorem findBtmap_gn (sid : Nat) (l : List BtmapSlot) (h : findBtmap sid l = none) : ∀ x ∈ l, ¬(x.slotId == sid) := by
  induction l <;> first | grind [findBtmap] | grind (splits := 20) [findBtmap, Option.isSome]
theorem countBtmap_app_add (st : BtmapSlotState) (l m : List BtmapSlot) : countBtmap st (l ++ m) = countBtmap st l + countBtmap st m := by
  induction l <;> first | grind [countBtmap] | grind (splits := 20) [countBtmap, Option.isSome]
theorem sumBtmapPages_app_add  (l m : List BtmapSlot) : sumBtmapPages  (l ++ m) = sumBtmapPages  l + sumBtmapPages  m := by
  induction l <;> first | grind [sumBtmapPages] | grind (splits := 20) [sumBtmapPages, Option.isSome]
theorem countBtmap_updBtmap (st : BtmapSlotState) (k : Nat) (fn : BtmapSlot → BtmapSlot) (l : List BtmapSlot) (e : BtmapSlot) (h : findBtmap k l = some e) : countBtmap st (updBtmap k fn l) + ((if e.state == st then 1 else 0)) = countBtmap st l + ((if (fn e).state == st then 1 else 0)) := by
  induction l <;> first | grind [findBtmap, updBtmap, countBtmap] | grind (splits := 20) [findBtmap, updBtmap, countBtmap, Option.isSome]
theorem countBtmap_findBtmap_ge (st : BtmapSlotState) (k : Nat) (l : List BtmapSlot) (e : BtmapSlot) (h : findBtmap k l = some e) : ((if e.state == st then 1 else 0)) ≤ countBtmap st l := by
  induction l <;> first | grind [findBtmap, countBtmap] | grind (splits := 20) [findBtmap, countBtmap, Option.isSome]
theorem bd (P : Nat) (l : List BtmapSlot) (h : ∀ sl ∈ l, (sl.state = .freeSlot → sl.mappedPages = 0) ∧ (sl.state = .mappedSlot → sl.mappedPages ≤ P)) : sumBtmapPages l ≤ countBtmap .mappedSlot l * P := by
  induction l with
  | nil => simp [sumBtmapPages]
  | cons a t ih =>
    have i := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)); have q := h a (by simp)
    simp only [sumBtmapPages, countBtmap, Nat.add_mul]
    cases e : a.state with
    | freeSlot => have := q.1 e; simp; omega
    | mappedSlot => have := q.2 e; simp; omega
theorem fd (k : Nat) (l : List BtmapSlot) (e : BtmapSlot) (h : findBtmap k l = some e) : e ∈ l ∧ e.slotId = k := by
  induction l with
  | nil => simp [findBtmap] at h
  | cons a t ih => simp only [findBtmap] at h; split at h <;> grind
theorem um (k : Nat) (f : BtmapSlot → BtmapSlot) (l : List BtmapSlot) (e x : BtmapSlot) (he : findBtmap k l = some e) (h : x ∈ updBtmap k f l) : x = f e ∨ x ∈ l := by
  induction l with
  | nil => simp [updBtmap] at h
  | cons a t ih => simp only [updBtmap] at h; simp only [findBtmap] at he; split at h <;> grind
theorem ui (k : Nat) (f : BtmapSlot → BtmapSlot) (hf : ∀ x, (f x).slotId = x.slotId) (l : List BtmapSlot) (x : BtmapSlot) (h : x ∈ updBtmap k f l) : ∃ y ∈ l, x.slotId = y.slotId := by
  induction l with
  | nil => simp [updBtmap] at h
  | cons a t ih =>
    simp only [updBtmap] at h; split at h <;> rcases List.mem_cons.1 h with rfl | h
    · exact ⟨a, by simp, hf a⟩
    · exact ⟨x, by simp [h], rfl⟩
    · exact ⟨x, by simp, rfl⟩
    · obtain ⟨y, h1, h2⟩ := ih h; exact ⟨y, by simp [h1], h2⟩
theorem nu (k : Nat) (f : BtmapSlot → BtmapSlot) (l : List BtmapSlot) (hf : ∀ x, (f x).slotId = x.slotId) (h : NoDupBtmapIds l) : NoDupBtmapIds (updBtmap k f l) := by
  induction l with
  | nil => exact h
  | cons a t ih =>
    simp only [updBtmap]; split
    · exact ⟨fun x hx => by rw [hf]; exact h.1 x hx, h.2⟩
    · exact ⟨fun x hx => by obtain ⟨y, h1, h2⟩ := ui k f hf t x hx; rw [h2]; exact h.1 y h1, ih h.2⟩
theorem uc (k : Nat) (f : BtmapSlot → BtmapSlot) (l : List BtmapSlot) (e : BtmapSlot) (he : findBtmap k l = some e) (st : BtmapSlotState) : countBtmap st (updBtmap k f l) + (if e.state == st then 1 else 0) = countBtmap st l + (if (f e).state == st then 1 else 0) := by
  induction l with
  | nil => simp [findBtmap] at he
  | cons a t ih =>
    simp only [findBtmap] at he; simp only [updBtmap]; split at he
    · rename_i c; cases he; simp only [c, if_true, countBtmap]; omega
    · rename_i c; have := ih he; simp only [c, Bool.false_eq_true, if_false, countBtmap]; omega
theorem us (k : Nat) (f : BtmapSlot → BtmapSlot) (l : List BtmapSlot) (e : BtmapSlot) (he : findBtmap k l = some e) : sumBtmapPages (updBtmap k f l) + e.mappedPages = sumBtmapPages l + (f e).mappedPages ∧ (updBtmap k f l).length = l.length := by
  induction l with
  | nil => simp [findBtmap] at he
  | cons a t ih =>
    simp only [findBtmap] at he; simp only [updBtmap]; split at he
    · rename_i c; cases he; simp only [c, if_true, sumBtmapPages, List.length_cons]; refine ⟨?_, trivial⟩; omega
    · rename_i c; have := ih he; simp only [c, Bool.false_eq_true, if_false, sumBtmapPages, List.length_cons]; omega
theorem step_ok (s : EarlyIoState) (op : EarlyIoOp) (h : ValidEarlyIo s) : ValidEarlyIo (stepEarlyIo s op) := by
  have h0 := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  cases op with
  | earlyMap sid pgs =>
    simp only [stepEarlyIo]; split
    · exact h0
    · split
      · exact h0
      · split
        · exact h0
        · rename_i a b _ e he; split
          · rename_i hs
            simp at b
            have c1 := uc sid (fun x => { x with mappedPages := pgs, state := .mappedSlot }) _ _ he .freeSlot
            have c2 := uc sid (fun x => { x with mappedPages := pgs, state := .mappedSlot }) _ _ he .mappedSlot
            have c3 := us sid (fun x => { x with mappedPages := pgs, state := .mappedSlot }) _ _ he
            have z := (h9 e (fd _ _ _ he).1).1 hs
            simp [hs] at c1 c2 c3
            have m : ∀ sl ∈ updBtmap sid (fun x => { x with mappedPages := pgs, state := .mappedSlot }) s.slots, (sl.state = .freeSlot → sl.mappedPages = 0) ∧ (sl.state = .mappedSlot → 0 < sl.mappedPages ∧ sl.mappedPages ≤ s.maxPagesPerSlot) := by
              intro x hx; rcases um _ _ _ _ _ he hx with rfl | hx
              · refine ⟨fun q => by simp at q, fun _ => ⟨?_, ?_⟩⟩ <;> dsimp only <;> omega
              · exact h9 x hx
            have q := bd s.maxPagesPerSlot _ (fun x hx => ⟨(m x hx).1, fun y => ((m x hx).2 y).2⟩)
            refine ⟨nu _ _ _ (fun _ => rfl) h1, ?_, ?_, ?_, ?_, ?_, ?_, fun w => absurd w (by simpa using a), m⟩ <;> dsimp only
            · omega
            · omega
            · omega
            · omega
            · omega
            · have w1 : s.mappedCount + 1 = countBtmap .mappedSlot (updBtmap sid (fun x => { x with mappedPages := pgs, state := .mappedSlot }) s.slots) := by omega
              rw [w1]; omega
          · exact h0
  | earlyUnmap sid =>
    simp only [stepEarlyIo]; split
    · exact h0
    · rename_i _ e he; split
      · rename_i hs
        have c1 := uc sid (fun x => { x with mappedPages := 0, state := .freeSlot }) _ _ he .freeSlot
        have c2 := uc sid (fun x => { x with mappedPages := 0, state := .freeSlot }) _ _ he .mappedSlot
        have c3 := us sid (fun x => { x with mappedPages := 0, state := .freeSlot }) _ _ he
        simp [hs] at c1 c2 c3
        have m : ∀ sl ∈ updBtmap sid (fun x => { x with mappedPages := 0, state := .freeSlot }) s.slots, (sl.state = .freeSlot → sl.mappedPages = 0) ∧ (sl.state = .mappedSlot → 0 < sl.mappedPages ∧ sl.mappedPages ≤ s.maxPagesPerSlot) := by
          intro x hx; rcases um _ _ _ _ _ he hx with rfl | hx
          · exact ⟨fun _ => rfl, fun q => by simp at q⟩
          · exact h9 x hx
        have q := bd s.maxPagesPerSlot _ (fun x hx => ⟨(m x hx).1, fun y => ((m x hx).2 y).2⟩)
        refine ⟨nu _ _ _ (fun _ => rfl) h1, ?_, ?_, ?_, ?_, ?_, ?_, fun w => ?_, m⟩ <;> dsimp only
        · omega
        · omega
        · omega
        · omega
        · omega
        · have w1 : s.mappedCount - 1 = countBtmap .mappedSlot (updBtmap sid (fun x => { x with mappedPages := 0, state := .freeSlot }) s.slots) := by omega
          rw [w1]; omega
        · have := h8 w; omega
      · exact h0
  | resetAfterPagingInit =>
    simp only [stepEarlyIo]; split
    · exact h0
    · split
      · exact h0
      · rename_i c
        refine ⟨h1, h2, h3, h4, h5, h6, h7, fun _ => ⟨by dsimp only; omega, ?_⟩, h9⟩
        have : s.mappedCount = 0 := by omega
        rw [this] at h7; dsimp only; omega
--nohint bd
--nohint fd
--nohint um
--nohint ui
--nohint nu
--nohint uc
--nohint us


theorem run_ok (ops : List EarlyIoOp) : ∀ s, ValidEarlyIo s → ValidEarlyIo (runEarlyIo s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidEarlyIo (initEarlyIo ) := by
  first | (simp [ValidEarlyIo, initEarlyIo, findBtmap, updBtmap, countBtmap, sumBtmapPages, NoDupBtmapIds, findBtmap_mem, findBtmap_none, findBtmap_isNone, findBtmap_uniq, updBtmap_mem, updBtmap_same, updBtmap_other, updBtmap_memk, sumBtmapPages_updBtmap, sumBtmapPages_findBtmap_le, updBtmap_length, NoDupBtmapIds_updBtmap, sumBtmapPages_append, NoDupBtmapIds_append, NoDupBtmapIds_cat_slotId, findBtmap_gs, findBtmap_gn, countBtmap_app_add, sumBtmapPages_app_add, countBtmap_updBtmap, countBtmap_findBtmap_ge]; done) | grind [ValidEarlyIo, initEarlyIo, findBtmap, updBtmap, countBtmap, sumBtmapPages, NoDupBtmapIds, findBtmap_mem, findBtmap_none, findBtmap_isNone, findBtmap_uniq, updBtmap_mem, updBtmap_same, updBtmap_other, updBtmap_memk, sumBtmapPages_updBtmap, sumBtmapPages_findBtmap_le, updBtmap_length, NoDupBtmapIds_updBtmap, sumBtmapPages_append, NoDupBtmapIds_append, NoDupBtmapIds_cat_slotId, findBtmap_gs, findBtmap_gn, countBtmap_app_add, sumBtmapPages_app_add, countBtmap_updBtmap, countBtmap_findBtmap_ge] | (simp [ValidEarlyIo, initEarlyIo, findBtmap, updBtmap, countBtmap, sumBtmapPages, NoDupBtmapIds, findBtmap_mem, findBtmap_none, findBtmap_isNone, findBtmap_uniq, updBtmap_mem, updBtmap_same, updBtmap_other, updBtmap_memk, sumBtmapPages_updBtmap, sumBtmapPages_findBtmap_le, updBtmap_length, NoDupBtmapIds_updBtmap, sumBtmapPages_append, NoDupBtmapIds_append, NoDupBtmapIds_cat_slotId, findBtmap_gs, findBtmap_gn, countBtmap_app_add, sumBtmapPages_app_add, countBtmap_updBtmap, countBtmap_findBtmap_ge]; omega)
theorem reach_ok  (ops : List EarlyIoOp) : ValidEarlyIo (runEarlyIo (initEarlyIo ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runEarlyIo (initEarlyIo ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidEarlyIo, initEarlyIo, findBtmap, updBtmap, countBtmap, sumBtmapPages, NoDupBtmapIds, findBtmap_mem, findBtmap_none, findBtmap_isNone, findBtmap_uniq, updBtmap_mem, updBtmap_same, updBtmap_other, updBtmap_memk, sumBtmapPages_updBtmap, sumBtmapPages_findBtmap_le, updBtmap_length, NoDupBtmapIds_updBtmap, sumBtmapPages_append, NoDupBtmapIds_append, NoDupBtmapIds_cat_slotId, findBtmap_gs, findBtmap_gn, countBtmap_app_add, sumBtmapPages_app_add, countBtmap_updBtmap, countBtmap_findBtmap_ge]; done) | grind [ValidEarlyIo, initEarlyIo, findBtmap, updBtmap, countBtmap, sumBtmapPages, NoDupBtmapIds, findBtmap_mem, findBtmap_none, findBtmap_isNone, findBtmap_uniq, updBtmap_mem, updBtmap_same, updBtmap_other, updBtmap_memk, sumBtmapPages_updBtmap, sumBtmapPages_findBtmap_le, updBtmap_length, NoDupBtmapIds_updBtmap, sumBtmapPages_append, NoDupBtmapIds_append, NoDupBtmapIds_cat_slotId, findBtmap_gs, findBtmap_gn, countBtmap_app_add, sumBtmapPages_app_add, countBtmap_updBtmap, countBtmap_findBtmap_ge] | (simp [ValidEarlyIo, initEarlyIo, findBtmap, updBtmap, countBtmap, sumBtmapPages, NoDupBtmapIds, findBtmap_mem, findBtmap_none, findBtmap_isNone, findBtmap_uniq, updBtmap_mem, updBtmap_same, updBtmap_other, updBtmap_memk, sumBtmapPages_updBtmap, sumBtmapPages_findBtmap_le, updBtmap_length, NoDupBtmapIds_updBtmap, sumBtmapPages_append, NoDupBtmapIds_append, NoDupBtmapIds_cat_slotId, findBtmap_gs, findBtmap_gn, countBtmap_app_add, sumBtmapPages_app_add, countBtmap_updBtmap, countBtmap_findBtmap_ge]; omega))
  · (simp_all [findBtmap, updBtmap, countBtmap, sumBtmapPages, initEarlyIo, stepEarlyIo, runEarlyIo, NoDupBtmapIds, ValidEarlyIo, earlyIoWitnessTrace, findBtmap_mem, findBtmap_none, findBtmap_isNone, findBtmap_uniq, updBtmap_mem, updBtmap_same, updBtmap_other, updBtmap_memk, sumBtmapPages_updBtmap, sumBtmapPages_findBtmap_le, updBtmap_length, NoDupBtmapIds_updBtmap, sumBtmapPages_append, NoDupBtmapIds_append, NoDupBtmapIds_cat_slotId, findBtmap_gs, findBtmap_gn, countBtmap_app_add, sumBtmapPages_app_add, countBtmap_updBtmap, countBtmap_findBtmap_ge]; done)
  · grind [ValidEarlyIo, stepEarlyIo, findBtmap, updBtmap, countBtmap, sumBtmapPages, NoDupBtmapIds, findBtmap_mem, findBtmap_none, findBtmap_isNone, findBtmap_uniq, updBtmap_mem, updBtmap_same, updBtmap_other, updBtmap_memk, sumBtmapPages_updBtmap, sumBtmapPages_findBtmap_le, updBtmap_length, NoDupBtmapIds_updBtmap, sumBtmapPages_append, NoDupBtmapIds_append, NoDupBtmapIds_cat_slotId, findBtmap_gs, findBtmap_gn, countBtmap_app_add, sumBtmapPages_app_add, countBtmap_updBtmap, countBtmap_findBtmap_ge]
  · (simp_all [findBtmap, updBtmap, countBtmap, sumBtmapPages, initEarlyIo, stepEarlyIo, runEarlyIo, NoDupBtmapIds, ValidEarlyIo, earlyIoWitnessTrace, findBtmap_mem, findBtmap_none, findBtmap_isNone, findBtmap_uniq, updBtmap_mem, updBtmap_same, updBtmap_other, updBtmap_memk, sumBtmapPages_updBtmap, sumBtmapPages_findBtmap_le, updBtmap_length, NoDupBtmapIds_updBtmap, sumBtmapPages_append, NoDupBtmapIds_append, NoDupBtmapIds_cat_slotId, findBtmap_gs, findBtmap_gn, countBtmap_app_add, sumBtmapPages_app_add, countBtmap_updBtmap, countBtmap_findBtmap_ge]; done)
  · (simp_all [findBtmap, updBtmap, countBtmap, sumBtmapPages, initEarlyIo, stepEarlyIo, runEarlyIo, NoDupBtmapIds, ValidEarlyIo, earlyIoWitnessTrace, findBtmap_mem, findBtmap_none, findBtmap_isNone, findBtmap_uniq, updBtmap_mem, updBtmap_same, updBtmap_other, updBtmap_memk, sumBtmapPages_updBtmap, sumBtmapPages_findBtmap_le, updBtmap_length, NoDupBtmapIds_updBtmap, sumBtmapPages_append, NoDupBtmapIds_append, NoDupBtmapIds_cat_slotId, findBtmap_gs, findBtmap_gn, countBtmap_app_add, sumBtmapPages_app_add, countBtmap_updBtmap, countBtmap_findBtmap_ge]; done)
  · (simp_all [findBtmap, updBtmap, countBtmap, sumBtmapPages, initEarlyIo, stepEarlyIo, runEarlyIo, NoDupBtmapIds, ValidEarlyIo, earlyIoWitnessTrace, findBtmap_mem, findBtmap_none, findBtmap_isNone, findBtmap_uniq, updBtmap_mem, updBtmap_same, updBtmap_other, updBtmap_memk, sumBtmapPages_updBtmap, sumBtmapPages_findBtmap_le, updBtmap_length, NoDupBtmapIds_updBtmap, sumBtmapPages_append, NoDupBtmapIds_append, NoDupBtmapIds_cat_slotId, findBtmap_gs, findBtmap_gn, countBtmap_app_add, sumBtmapPages_app_add, countBtmap_updBtmap, countBtmap_findBtmap_ge]; done)
  · (simp_all [findBtmap, updBtmap, countBtmap, sumBtmapPages, initEarlyIo, stepEarlyIo, runEarlyIo, NoDupBtmapIds, ValidEarlyIo, earlyIoWitnessTrace, findBtmap_mem, findBtmap_none, findBtmap_isNone, findBtmap_uniq, updBtmap_mem, updBtmap_same, updBtmap_other, updBtmap_memk, sumBtmapPages_updBtmap, sumBtmapPages_findBtmap_le, updBtmap_length, NoDupBtmapIds_updBtmap, sumBtmapPages_append, NoDupBtmapIds_append, NoDupBtmapIds_cat_slotId, findBtmap_gs, findBtmap_gn, countBtmap_app_add, sumBtmapPages_app_add, countBtmap_updBtmap, countBtmap_findBtmap_ge]; done)
  · grind [ValidEarlyIo, stepEarlyIo, findBtmap, updBtmap, countBtmap, sumBtmapPages, NoDupBtmapIds, findBtmap_mem, findBtmap_none, findBtmap_isNone, findBtmap_uniq, updBtmap_mem, updBtmap_same, updBtmap_other, updBtmap_memk, sumBtmapPages_updBtmap, sumBtmapPages_findBtmap_le, updBtmap_length, NoDupBtmapIds_updBtmap, sumBtmapPages_append, NoDupBtmapIds_append, NoDupBtmapIds_cat_slotId, findBtmap_gs, findBtmap_gn, countBtmap_app_add, sumBtmapPages_app_add, countBtmap_updBtmap, countBtmap_findBtmap_ge]
  · grind [ValidEarlyIo, stepEarlyIo, findBtmap, updBtmap, countBtmap, sumBtmapPages, NoDupBtmapIds, findBtmap_mem, findBtmap_none, findBtmap_isNone, findBtmap_uniq, updBtmap_mem, updBtmap_same, updBtmap_other, updBtmap_memk, sumBtmapPages_updBtmap, sumBtmapPages_findBtmap_le, updBtmap_length, NoDupBtmapIds_updBtmap, sumBtmapPages_append, NoDupBtmapIds_append, NoDupBtmapIds_cat_slotId, findBtmap_gs, findBtmap_gn, countBtmap_app_add, sumBtmapPages_app_add, countBtmap_updBtmap, countBtmap_findBtmap_ge]
  · grind [ValidEarlyIo, stepEarlyIo, findBtmap, updBtmap, countBtmap, sumBtmapPages, NoDupBtmapIds, findBtmap_mem, findBtmap_none, findBtmap_isNone, findBtmap_uniq, updBtmap_mem, updBtmap_same, updBtmap_other, updBtmap_memk, sumBtmapPages_updBtmap, sumBtmapPages_findBtmap_le, updBtmap_length, NoDupBtmapIds_updBtmap, sumBtmapPages_append, NoDupBtmapIds_append, NoDupBtmapIds_cat_slotId, findBtmap_gs, findBtmap_gn, countBtmap_app_add, sumBtmapPages_app_add, countBtmap_updBtmap, countBtmap_findBtmap_ge]
  · (simp_all [findBtmap, updBtmap, countBtmap, sumBtmapPages, initEarlyIo, stepEarlyIo, runEarlyIo, NoDupBtmapIds, ValidEarlyIo, earlyIoWitnessTrace, findBtmap_mem, findBtmap_none, findBtmap_isNone, findBtmap_uniq, updBtmap_mem, updBtmap_same, updBtmap_other, updBtmap_memk, sumBtmapPages_updBtmap, sumBtmapPages_findBtmap_le, updBtmap_length, NoDupBtmapIds_updBtmap, sumBtmapPages_append, NoDupBtmapIds_append, NoDupBtmapIds_cat_slotId, findBtmap_gs, findBtmap_gn, countBtmap_app_add, sumBtmapPages_app_add, countBtmap_updBtmap, countBtmap_findBtmap_ge]; done)
  · (simp_all [findBtmap, updBtmap, countBtmap, sumBtmapPages, initEarlyIo, stepEarlyIo, runEarlyIo, NoDupBtmapIds, ValidEarlyIo, earlyIoWitnessTrace, findBtmap_mem, findBtmap_none, findBtmap_isNone, findBtmap_uniq, updBtmap_mem, updBtmap_same, updBtmap_other, updBtmap_memk, sumBtmapPages_updBtmap, sumBtmapPages_findBtmap_le, updBtmap_length, NoDupBtmapIds_updBtmap, sumBtmapPages_append, NoDupBtmapIds_append, NoDupBtmapIds_cat_slotId, findBtmap_gs, findBtmap_gn, countBtmap_app_add, sumBtmapPages_app_add, countBtmap_updBtmap, countBtmap_findBtmap_ge]; done)
  · (simp_all [findBtmap, updBtmap, countBtmap, sumBtmapPages, initEarlyIo, stepEarlyIo, runEarlyIo, NoDupBtmapIds, ValidEarlyIo, earlyIoWitnessTrace, findBtmap_mem, findBtmap_none, findBtmap_isNone, findBtmap_uniq, updBtmap_mem, updBtmap_same, updBtmap_other, updBtmap_memk, sumBtmapPages_updBtmap, sumBtmapPages_findBtmap_le, updBtmap_length, NoDupBtmapIds_updBtmap, sumBtmapPages_append, NoDupBtmapIds_append, NoDupBtmapIds_cat_slotId, findBtmap_gs, findBtmap_gn, countBtmap_app_add, sumBtmapPages_app_add, countBtmap_updBtmap, countBtmap_findBtmap_ge]; done)
  · (simp_all [findBtmap, updBtmap, countBtmap, sumBtmapPages, initEarlyIo, stepEarlyIo, runEarlyIo, NoDupBtmapIds, ValidEarlyIo, earlyIoWitnessTrace, findBtmap_mem, findBtmap_none, findBtmap_isNone, findBtmap_uniq, updBtmap_mem, updBtmap_same, updBtmap_other, updBtmap_memk, sumBtmapPages_updBtmap, sumBtmapPages_findBtmap_le, updBtmap_length, NoDupBtmapIds_updBtmap, sumBtmapPages_append, NoDupBtmapIds_append, NoDupBtmapIds_cat_slotId, findBtmap_gs, findBtmap_gn, countBtmap_app_add, sumBtmapPages_app_add, countBtmap_updBtmap, countBtmap_findBtmap_ge]; done)
  · (simp_all [findBtmap, updBtmap, countBtmap, sumBtmapPages, initEarlyIo, stepEarlyIo, runEarlyIo, NoDupBtmapIds, ValidEarlyIo, earlyIoWitnessTrace, findBtmap_mem, findBtmap_none, findBtmap_isNone, findBtmap_uniq, updBtmap_mem, updBtmap_same, updBtmap_other, updBtmap_memk, sumBtmapPages_updBtmap, sumBtmapPages_findBtmap_le, updBtmap_length, NoDupBtmapIds_updBtmap, sumBtmapPages_append, NoDupBtmapIds_append, NoDupBtmapIds_cat_slotId, findBtmap_gs, findBtmap_gn, countBtmap_app_add, sumBtmapPages_app_add, countBtmap_updBtmap, countBtmap_findBtmap_ge]; done)
  · (simp_all [findBtmap, updBtmap, countBtmap, sumBtmapPages, initEarlyIo, stepEarlyIo, runEarlyIo, NoDupBtmapIds, ValidEarlyIo, earlyIoWitnessTrace, findBtmap_mem, findBtmap_none, findBtmap_isNone, findBtmap_uniq, updBtmap_mem, updBtmap_same, updBtmap_other, updBtmap_memk, sumBtmapPages_updBtmap, sumBtmapPages_findBtmap_le, updBtmap_length, NoDupBtmapIds_updBtmap, sumBtmapPages_append, NoDupBtmapIds_append, NoDupBtmapIds_cat_slotId, findBtmap_gs, findBtmap_gn, countBtmap_app_add, sumBtmapPages_app_add, countBtmap_updBtmap, countBtmap_findBtmap_ge]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEarlyIo]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findBtmap, updBtmap, countBtmap, sumBtmapPages, NoDupBtmapIds, findBtmap_mem, findBtmap_none, findBtmap_isNone, findBtmap_uniq, updBtmap_mem, updBtmap_same, updBtmap_other, updBtmap_memk, sumBtmapPages_updBtmap, sumBtmapPages_findBtmap_le, updBtmap_length, NoDupBtmapIds_updBtmap, sumBtmapPages_append, NoDupBtmapIds_append, NoDupBtmapIds_cat_slotId, findBtmap_gs, findBtmap_gn, countBtmap_app_add, sumBtmapPages_app_add, countBtmap_updBtmap, countBtmap_findBtmap_ge])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEarlyIo]) <;> (repeat' split) <;> first | rfl | grind [findBtmap, updBtmap, countBtmap, sumBtmapPages, NoDupBtmapIds, findBtmap_mem, findBtmap_none, findBtmap_isNone, findBtmap_uniq, updBtmap_mem, updBtmap_same, updBtmap_other, updBtmap_memk, sumBtmapPages_updBtmap, sumBtmapPages_findBtmap_le, updBtmap_length, NoDupBtmapIds_updBtmap, sumBtmapPages_append, NoDupBtmapIds_append, NoDupBtmapIds_cat_slotId, findBtmap_gs, findBtmap_gn, countBtmap_app_add, sumBtmapPages_app_add, countBtmap_updBtmap, countBtmap_findBtmap_ge]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEarlyIo]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findBtmap, updBtmap, countBtmap, sumBtmapPages, NoDupBtmapIds, findBtmap_mem, findBtmap_none, findBtmap_isNone, findBtmap_uniq, updBtmap_mem, updBtmap_same, updBtmap_other, updBtmap_memk, sumBtmapPages_updBtmap, sumBtmapPages_findBtmap_le, updBtmap_length, NoDupBtmapIds_updBtmap, sumBtmapPages_append, NoDupBtmapIds_append, NoDupBtmapIds_cat_slotId, findBtmap_gs, findBtmap_gn, countBtmap_app_add, sumBtmapPages_app_add, countBtmap_updBtmap, countBtmap_findBtmap_ge])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEarlyIo]) <;> (repeat' split) <;> first | rfl | grind [findBtmap, updBtmap, countBtmap, sumBtmapPages, NoDupBtmapIds, findBtmap_mem, findBtmap_none, findBtmap_isNone, findBtmap_uniq, updBtmap_mem, updBtmap_same, updBtmap_other, updBtmap_memk, sumBtmapPages_updBtmap, sumBtmapPages_findBtmap_le, updBtmap_length, NoDupBtmapIds_updBtmap, sumBtmapPages_append, NoDupBtmapIds_append, NoDupBtmapIds_cat_slotId, findBtmap_gs, findBtmap_gn, countBtmap_app_add, sumBtmapPages_app_add, countBtmap_updBtmap, countBtmap_findBtmap_ge]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEarlyIo]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findBtmap, updBtmap, countBtmap, sumBtmapPages, NoDupBtmapIds, findBtmap_mem, findBtmap_none, findBtmap_isNone, findBtmap_uniq, updBtmap_mem, updBtmap_same, updBtmap_other, updBtmap_memk, sumBtmapPages_updBtmap, sumBtmapPages_findBtmap_le, updBtmap_length, NoDupBtmapIds_updBtmap, sumBtmapPages_append, NoDupBtmapIds_append, NoDupBtmapIds_cat_slotId, findBtmap_gs, findBtmap_gn, countBtmap_app_add, sumBtmapPages_app_add, countBtmap_updBtmap, countBtmap_findBtmap_ge])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEarlyIo]) <;> (repeat' split) <;> first | rfl | grind [findBtmap, updBtmap, countBtmap, sumBtmapPages, NoDupBtmapIds, findBtmap_mem, findBtmap_none, findBtmap_isNone, findBtmap_uniq, updBtmap_mem, updBtmap_same, updBtmap_other, updBtmap_memk, sumBtmapPages_updBtmap, sumBtmapPages_findBtmap_le, updBtmap_length, NoDupBtmapIds_updBtmap, sumBtmapPages_append, NoDupBtmapIds_append, NoDupBtmapIds_cat_slotId, findBtmap_gs, findBtmap_gn, countBtmap_app_add, sumBtmapPages_app_add, countBtmap_updBtmap, countBtmap_findBtmap_ge]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEarlyIo]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findBtmap, updBtmap, countBtmap, sumBtmapPages, NoDupBtmapIds, findBtmap_mem, findBtmap_none, findBtmap_isNone, findBtmap_uniq, updBtmap_mem, updBtmap_same, updBtmap_other, updBtmap_memk, sumBtmapPages_updBtmap, sumBtmapPages_findBtmap_le, updBtmap_length, NoDupBtmapIds_updBtmap, sumBtmapPages_append, NoDupBtmapIds_append, NoDupBtmapIds_cat_slotId, findBtmap_gs, findBtmap_gn, countBtmap_app_add, sumBtmapPages_app_add, countBtmap_updBtmap, countBtmap_findBtmap_ge])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEarlyIo]) <;> (repeat' split) <;> first | rfl | grind [findBtmap, updBtmap, countBtmap, sumBtmapPages, NoDupBtmapIds, findBtmap_mem, findBtmap_none, findBtmap_isNone, findBtmap_uniq, updBtmap_mem, updBtmap_same, updBtmap_other, updBtmap_memk, sumBtmapPages_updBtmap, sumBtmapPages_findBtmap_le, updBtmap_length, NoDupBtmapIds_updBtmap, sumBtmapPages_append, NoDupBtmapIds_append, NoDupBtmapIds_cat_slotId, findBtmap_gs, findBtmap_gn, countBtmap_app_add, sumBtmapPages_app_add, countBtmap_updBtmap, countBtmap_findBtmap_ge]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEarlyIo]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findBtmap, updBtmap, countBtmap, sumBtmapPages, NoDupBtmapIds, findBtmap_mem, findBtmap_none, findBtmap_isNone, findBtmap_uniq, updBtmap_mem, updBtmap_same, updBtmap_other, updBtmap_memk, sumBtmapPages_updBtmap, sumBtmapPages_findBtmap_le, updBtmap_length, NoDupBtmapIds_updBtmap, sumBtmapPages_append, NoDupBtmapIds_append, NoDupBtmapIds_cat_slotId, findBtmap_gs, findBtmap_gn, countBtmap_app_add, sumBtmapPages_app_add, countBtmap_updBtmap, countBtmap_findBtmap_ge])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEarlyIo]) <;> (repeat' split) <;> first | rfl | grind [findBtmap, updBtmap, countBtmap, sumBtmapPages, NoDupBtmapIds, findBtmap_mem, findBtmap_none, findBtmap_isNone, findBtmap_uniq, updBtmap_mem, updBtmap_same, updBtmap_other, updBtmap_memk, sumBtmapPages_updBtmap, sumBtmapPages_findBtmap_le, updBtmap_length, NoDupBtmapIds_updBtmap, sumBtmapPages_append, NoDupBtmapIds_append, NoDupBtmapIds_cat_slotId, findBtmap_gs, findBtmap_gn, countBtmap_app_add, sumBtmapPages_app_add, countBtmap_updBtmap, countBtmap_findBtmap_ge]))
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
