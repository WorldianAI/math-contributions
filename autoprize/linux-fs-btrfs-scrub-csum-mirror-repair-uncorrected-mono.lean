/-
  AutoPrize (autoprize.org), problem linux-fs-btrfs-scrub-csum-mirror-repair-uncorrected-mono
  Accepted 2026-12-30, proof id 59619, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findStripe_mem (k : Nat) (l : List RaidStripe) (e : RaidStripe) (h : findStripe k l = some e) : e ∈ l ∧ e.stripeId = k := by
  induction l <;> first | grind [findStripe] | grind (splits := 20) [findStripe, Option.isSome]
theorem findStripe_none (k : Nat) (l : List RaidStripe) (h : findStripe k l = none) : ∀ e ∈ l, e.stripeId ≠ k := by
  induction l <;> first | grind [findStripe] | grind (splits := 20) [findStripe, Option.isSome]
theorem findStripe_isNone (k : Nat) (l : List RaidStripe) (h : (findStripe k l).isSome = false) : findStripe k l = none := by
  induction l <;> first | grind [findStripe, Option.isSome] | grind (splits := 20) [findStripe, Option.isSome, Option.isSome]
theorem findStripe_uniq (l : List RaidStripe) (e : RaidStripe) (hn : NoDupStripes l) (h : e ∈ l) : findStripe e.stripeId l = some e := by
  induction l <;> first | grind [findStripe, NoDupStripes] | grind (splits := 20) [findStripe, NoDupStripes, Option.isSome]
theorem updStripe_mem (k : Nat) (fn : RaidStripe → RaidStripe) (l : List RaidStripe) (x : RaidStripe) (h : x ∈ updStripe k fn l) : x ∈ l ∨ ∃ e, findStripe k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findStripe, updStripe] | grind (splits := 20) [findStripe, updStripe, Option.isSome]
theorem updStripe_same (k : Nat) (fn : RaidStripe → RaidStripe) (l : List RaidStripe) (hf : ∀ e, (fn e).stripeId = e.stripeId) : findStripe k (updStripe k fn l) = (findStripe k l).map fn := by
  induction l <;> first | grind [findStripe, updStripe] | grind (splits := 20) [findStripe, updStripe, Option.isSome]
theorem updStripe_other (k j : Nat) (fn : RaidStripe → RaidStripe) (l : List RaidStripe) (hf : ∀ e, (fn e).stripeId = e.stripeId) (h : j ≠ k) : findStripe j (updStripe k fn l) = findStripe j l := by
  induction l <;> first | grind [findStripe, updStripe] | grind (splits := 20) [findStripe, updStripe, Option.isSome]
theorem updStripe_memk (k : Nat) (fn : RaidStripe → RaidStripe) (l : List RaidStripe) (x : RaidStripe) (hf : ∀ e, (fn e).stripeId = e.stripeId) (hn : NoDupStripes l) (h : x ∈ updStripe k fn l) : (x ∈ l ∧ x.stripeId ≠ k) ∨ ∃ e, findStripe k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findStripe, updStripe, NoDupStripes, updStripe_mem, findStripe_mem] | grind (splits := 20) [findStripe, updStripe, NoDupStripes, updStripe_mem, findStripe_mem, Option.isSome]
theorem updStripe_length (k : Nat) (fn : RaidStripe → RaidStripe) (l : List RaidStripe) : (updStripe k fn l).length = l.length := by
  induction l <;> first | grind [updStripe] | grind (splits := 20) [updStripe, Option.isSome]
theorem NoDupStripes_updStripe (k : Nat) (fn : RaidStripe → RaidStripe) (l : List RaidStripe) (hf : ∀ e, (fn e).stripeId = e.stripeId) (h : NoDupStripes l) : NoDupStripes (updStripe k fn l) := by
  induction l <;> first | grind [updStripe, NoDupStripes, findStripe_mem, updStripe_mem] | grind (splits := 20) [updStripe, NoDupStripes, findStripe_mem, updStripe_mem, Option.isSome]
theorem NoDupStripes_append (l : List RaidStripe) (a : RaidStripe) (h : NoDupStripes l) (h2 : ∀ x ∈ l, x.stripeId ≠ a.stripeId) : NoDupStripes (l ++ [a]) := by
  induction l <;> first | grind [NoDupStripes] | grind (splits := 20) [NoDupStripes, Option.isSome]
theorem NoDupStripes_cat_stripeId (l m : List RaidStripe) : NoDupStripes (l ++ m) ↔ NoDupStripes l ∧ NoDupStripes m ∧ ∀ x ∈ l, ∀ y ∈ m, x.stripeId ≠ y.stripeId := by
  induction l <;> first | grind [NoDupStripes] | grind (splits := 20) [NoDupStripes, Option.isSome]
theorem findStripe_gs (sid : Nat) (l : List RaidStripe) (x : RaidStripe) (h : findStripe sid l = some x) : x ∈ l ∧ (x.stripeId == sid) := by
  induction l <;> first | grind [findStripe] | grind (splits := 20) [findStripe, Option.isSome]
theorem findStripe_gn (sid : Nat) (l : List RaidStripe) (h : findStripe sid l = none) : ∀ x ∈ l, ¬(x.stripeId == sid) := by
  induction l <;> first | grind [findStripe] | grind (splits := 20) [findStripe, Option.isSome]
theorem us_mem (sid : Nat) (f : RaidStripe → RaidStripe) (hf : ∀ x, x.stripeId = sid → (f x).stripeId = sid) (l : List RaidStripe) (x : RaidStripe) (h : x ∈ updStripe sid f l) : ∃ y ∈ l, y.stripeId = x.stripeId := by
  induction l <;> grind [updStripe]
theorem us_nd (sid : Nat) (f : RaidStripe → RaidStripe) (hf : ∀ x, x.stripeId = sid → (f x).stripeId = sid) (l : List RaidStripe) (h : NoDupStripes l) : NoDupStripes (updStripe sid f l) := by
  induction l with
  | nil => simp [updStripe, NoDupStripes]
  | cons a t ih =>
    simp only [updStripe]; split
    · rename_i he; have he : a.stripeId = sid := by simpa using he
      exact ⟨fun x hx => by rw [hf a he, ← he]; exact h.1 x hx, h.2⟩
    · refine ⟨fun x hx => ?_, ih h.2⟩
      obtain ⟨y, hy, e⟩ := us_mem sid f hf t x hx
      rw [← e]; exact h.1 y hy
theorem fs_none (sid : Nat) (l : List RaidStripe) (h : findStripe sid l = none) : ∀ x ∈ l, sid ≠ x.stripeId := by
  induction l <;> grind [findStripe]
theorem step_ok (s : ScrubState) (op : ScrubOp) (h : ValidScrub s) : ValidScrub (stepScrub s op) := by
  obtain ⟨h1, h2⟩ := h
  cases op <;> simp only [stepScrub] <;> (repeat' split) <;> refine ⟨?_, ?_⟩ <;> (try dsimp only) <;> first
    | exact h1 | exact h2 | omega
    | exact us_nd _ _ (by intro x hx; first | rfl | exact hx | (dsimp only; split <;> exact hx)) _ h1
    | exact ⟨fs_none _ _ (by assumption), h1⟩
--nohint us_mem
--nohint us_nd


theorem run_ok (ops : List ScrubOp) : ∀ s, ValidScrub s → ValidScrub (runScrub s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidScrub (initScrub ) := by
  first | (simp [ValidScrub, initScrub, csumOf, findStripe, updStripe, NoDupStripes, findStripe_mem, findStripe_none, findStripe_isNone, findStripe_uniq, updStripe_mem, updStripe_same, updStripe_other, updStripe_memk, updStripe_length, NoDupStripes_updStripe, NoDupStripes_append, NoDupStripes_cat_stripeId, findStripe_gs, findStripe_gn, fs_none]; done) | grind [ValidScrub, initScrub, csumOf, findStripe, updStripe, NoDupStripes, findStripe_mem, findStripe_none, findStripe_isNone, findStripe_uniq, updStripe_mem, updStripe_same, updStripe_other, updStripe_memk, updStripe_length, NoDupStripes_updStripe, NoDupStripes_append, NoDupStripes_cat_stripeId, findStripe_gs, findStripe_gn, fs_none] | (simp [ValidScrub, initScrub, csumOf, findStripe, updStripe, NoDupStripes, findStripe_mem, findStripe_none, findStripe_isNone, findStripe_uniq, updStripe_mem, updStripe_same, updStripe_other, updStripe_memk, updStripe_length, NoDupStripes_updStripe, NoDupStripes_append, NoDupStripes_cat_stripeId, findStripe_gs, findStripe_gn, fs_none]; omega)
theorem reach_ok  (ops : List ScrubOp) : ValidScrub (runScrub (initScrub ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runScrub (initScrub ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidScrub, initScrub, csumOf, findStripe, updStripe, NoDupStripes, findStripe_mem, findStripe_none, findStripe_isNone, findStripe_uniq, updStripe_mem, updStripe_same, updStripe_other, updStripe_memk, updStripe_length, NoDupStripes_updStripe, NoDupStripes_append, NoDupStripes_cat_stripeId, findStripe_gs, findStripe_gn, fs_none]; done) | grind [ValidScrub, initScrub, csumOf, findStripe, updStripe, NoDupStripes, findStripe_mem, findStripe_none, findStripe_isNone, findStripe_uniq, updStripe_mem, updStripe_same, updStripe_other, updStripe_memk, updStripe_length, NoDupStripes_updStripe, NoDupStripes_append, NoDupStripes_cat_stripeId, findStripe_gs, findStripe_gn, fs_none] | (simp [ValidScrub, initScrub, csumOf, findStripe, updStripe, NoDupStripes, findStripe_mem, findStripe_none, findStripe_isNone, findStripe_uniq, updStripe_mem, updStripe_same, updStripe_other, updStripe_memk, updStripe_length, NoDupStripes_updStripe, NoDupStripes_append, NoDupStripes_cat_stripeId, findStripe_gs, findStripe_gn, fs_none]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepScrub]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [csumOf, findStripe, updStripe, NoDupStripes, findStripe_mem, findStripe_none, findStripe_isNone, findStripe_uniq, updStripe_mem, updStripe_same, updStripe_other, updStripe_memk, updStripe_length, NoDupStripes_updStripe, NoDupStripes_append, NoDupStripes_cat_stripeId, findStripe_gs, findStripe_gn, fs_none])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepScrub]) <;> (repeat' split) <;> first | rfl | grind [csumOf, findStripe, updStripe, NoDupStripes, findStripe_mem, findStripe_none, findStripe_isNone, findStripe_uniq, updStripe_mem, updStripe_same, updStripe_other, updStripe_memk, updStripe_length, NoDupStripes_updStripe, NoDupStripes_append, NoDupStripes_cat_stripeId, findStripe_gs, findStripe_gn, fs_none]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepScrub]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [csumOf, findStripe, updStripe, NoDupStripes, findStripe_mem, findStripe_none, findStripe_isNone, findStripe_uniq, updStripe_mem, updStripe_same, updStripe_other, updStripe_memk, updStripe_length, NoDupStripes_updStripe, NoDupStripes_append, NoDupStripes_cat_stripeId, findStripe_gs, findStripe_gn, fs_none])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepScrub]) <;> (repeat' split) <;> first | rfl | grind [csumOf, findStripe, updStripe, NoDupStripes, findStripe_mem, findStripe_none, findStripe_isNone, findStripe_uniq, updStripe_mem, updStripe_same, updStripe_other, updStripe_memk, updStripe_length, NoDupStripes_updStripe, NoDupStripes_append, NoDupStripes_cat_stripeId, findStripe_gs, findStripe_gn, fs_none]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepScrub]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [csumOf, findStripe, updStripe, NoDupStripes, findStripe_mem, findStripe_none, findStripe_isNone, findStripe_uniq, updStripe_mem, updStripe_same, updStripe_other, updStripe_memk, updStripe_length, NoDupStripes_updStripe, NoDupStripes_append, NoDupStripes_cat_stripeId, findStripe_gs, findStripe_gn, fs_none])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepScrub]) <;> (repeat' split) <;> first | rfl | grind [csumOf, findStripe, updStripe, NoDupStripes, findStripe_mem, findStripe_none, findStripe_isNone, findStripe_uniq, updStripe_mem, updStripe_same, updStripe_other, updStripe_memk, updStripe_length, NoDupStripes_updStripe, NoDupStripes_append, NoDupStripes_cat_stripeId, findStripe_gs, findStripe_gn, fs_none]))
  · (simp_all [csumOf, findStripe, updStripe, initScrub, stepScrub, runScrub, NoDupStripes, ValidScrub, scrubWitnessTrace, findStripe_mem, findStripe_none, findStripe_isNone, findStripe_uniq, updStripe_mem, updStripe_same, updStripe_other, updStripe_memk, updStripe_length, NoDupStripes_updStripe, NoDupStripes_append, NoDupStripes_cat_stripeId, findStripe_gs, findStripe_gn, fs_none]; done)
  · (simp_all [csumOf, findStripe, updStripe, initScrub, stepScrub, runScrub, NoDupStripes, ValidScrub, scrubWitnessTrace, findStripe_mem, findStripe_none, findStripe_isNone, findStripe_uniq, updStripe_mem, updStripe_same, updStripe_other, updStripe_memk, updStripe_length, NoDupStripes_updStripe, NoDupStripes_append, NoDupStripes_cat_stripeId, findStripe_gs, findStripe_gn, fs_none]; done)
  · (simp_all [csumOf, findStripe, updStripe, initScrub, stepScrub, runScrub, NoDupStripes, ValidScrub, scrubWitnessTrace, findStripe_mem, findStripe_none, findStripe_isNone, findStripe_uniq, updStripe_mem, updStripe_same, updStripe_other, updStripe_memk, updStripe_length, NoDupStripes_updStripe, NoDupStripes_append, NoDupStripes_cat_stripeId, findStripe_gs, findStripe_gn, fs_none]; done)
  · (simp_all [csumOf, findStripe, updStripe, initScrub, stepScrub, runScrub, NoDupStripes, ValidScrub, scrubWitnessTrace, findStripe_mem, findStripe_none, findStripe_isNone, findStripe_uniq, updStripe_mem, updStripe_same, updStripe_other, updStripe_memk, updStripe_length, NoDupStripes_updStripe, NoDupStripes_append, NoDupStripes_cat_stripeId, findStripe_gs, findStripe_gn, fs_none]; done)
  · (simp_all [csumOf, findStripe, updStripe, initScrub, stepScrub, runScrub, NoDupStripes, ValidScrub, scrubWitnessTrace, findStripe_mem, findStripe_none, findStripe_isNone, findStripe_uniq, updStripe_mem, updStripe_same, updStripe_other, updStripe_memk, updStripe_length, NoDupStripes_updStripe, NoDupStripes_append, NoDupStripes_cat_stripeId, findStripe_gs, findStripe_gn, fs_none]; done)
  · grind [ValidScrub, stepScrub, csumOf, findStripe, updStripe, NoDupStripes, findStripe_mem, findStripe_none, findStripe_isNone, findStripe_uniq, updStripe_mem, updStripe_same, updStripe_other, updStripe_memk, updStripe_length, NoDupStripes_updStripe, NoDupStripes_append, NoDupStripes_cat_stripeId, findStripe_gs, findStripe_gn, fs_none]
  · grind [ValidScrub, stepScrub, csumOf, findStripe, updStripe, NoDupStripes, findStripe_mem, findStripe_none, findStripe_isNone, findStripe_uniq, updStripe_mem, updStripe_same, updStripe_other, updStripe_memk, updStripe_length, NoDupStripes_updStripe, NoDupStripes_append, NoDupStripes_cat_stripeId, findStripe_gs, findStripe_gn, fs_none]
  · grind [ValidScrub, stepScrub, csumOf, findStripe, updStripe, NoDupStripes, findStripe_mem, findStripe_none, findStripe_isNone, findStripe_uniq, updStripe_mem, updStripe_same, updStripe_other, updStripe_memk, updStripe_length, NoDupStripes_updStripe, NoDupStripes_append, NoDupStripes_cat_stripeId, findStripe_gs, findStripe_gn, fs_none]
  · (simp_all [csumOf, findStripe, updStripe, initScrub, stepScrub, runScrub, NoDupStripes, ValidScrub, scrubWitnessTrace, findStripe_mem, findStripe_none, findStripe_isNone, findStripe_uniq, updStripe_mem, updStripe_same, updStripe_other, updStripe_memk, updStripe_length, NoDupStripes_updStripe, NoDupStripes_append, NoDupStripes_cat_stripeId, findStripe_gs, findStripe_gn, fs_none]; done)
  · (simp_all [csumOf, findStripe, updStripe, initScrub, stepScrub, runScrub, NoDupStripes, ValidScrub, scrubWitnessTrace, findStripe_mem, findStripe_none, findStripe_isNone, findStripe_uniq, updStripe_mem, updStripe_same, updStripe_other, updStripe_memk, updStripe_length, NoDupStripes_updStripe, NoDupStripes_append, NoDupStripes_cat_stripeId, findStripe_gs, findStripe_gn, fs_none]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
