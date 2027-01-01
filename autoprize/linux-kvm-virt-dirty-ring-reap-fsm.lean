/-
  AutoPrize (autoprize.org), problem linux-kvm-virt-dirty-ring-reap-fsm
  Accepted 2026-12-31, proof id 60190, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem AllDirty_mem (l : List DirtyEntry) (e : DirtyEntry) (h : AllDirty l) (hm : e ∈ l) : e.flag = .dirty := by
  induction l <;> first | grind [AllDirty] | grind (splits := 20) [AllDirty, Option.isSome]
theorem AllDirty_append (l m : List DirtyEntry) : AllDirty (l ++ m) ↔ AllDirty l ∧ AllDirty m := by
  induction l <;> first | grind [AllDirty] | grind (splits := 20) [AllDirty, Option.isSome]
theorem harvestFirstDirty_len_le  (l : List DirtyEntry) : (harvestFirstDirty  l).length ≤ l.length := by
  induction l <;> first | grind [harvestFirstDirty] | grind (splits := 20) [harvestFirstDirty, Option.isSome]
theorem harvestFirstDirty_len_eq  (l : List DirtyEntry) : (harvestFirstDirty  l).length = l.length := by
  induction l <;> first | grind [harvestFirstDirty] | grind (splits := 20) [harvestFirstDirty, Option.isSome]
theorem AllDirty_cat (l m : List DirtyEntry) : AllDirty (l ++ m) ↔ AllDirty l ∧ AllDirty m := by
  induction l <;> first | grind [AllDirty] | grind (splits := 20) [AllDirty, Option.isSome]
theorem AllDirty_gp  (l : List DirtyEntry) (x : DirtyEntry) (h : AllDirty l) (hm : x ∈ l) : (x.flag = .dirty) := by
  induction l <;> first | grind [AllDirty] | grind (splits := 20) [AllDirty, Option.isSome]
theorem countFlag_app_add (f : DirtyFlag) (l m : List DirtyEntry) : countFlag f (l ++ m) = countFlag f l + countFlag f m := by
  induction l <;> first | grind [countFlag] | grind (splits := 20) [countFlag, Option.isSome]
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
theorem countFlag_ml_hh (f0 : DirtyFlag) (l : List DirtyEntry) (e : DirtyEntry) (h : e ∈ l) : countFlag f0 [e] ≤ countFlag f0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countFlag]; omega
                    · have := ih g; simp only [countFlag] at *; omega
grind_pattern countFlag_ml_hh => countFlag f0 l, e ∈ l
--auto
theorem c1 (g : Nat) (r : List DirtyEntry) : countFlag .harvested (⟨g, .harvested⟩ :: r) = 1 + countFlag .harvested r := rfl
theorem c2 (g : Nat) (r : List DirtyEntry) : countFlag .harvested (⟨g, .dirty⟩ :: r) = 0 + countFlag .harvested r := rfl
theorem c3 (g : Nat) (r : List DirtyEntry) : countFlag .dirty (⟨g, .harvested⟩ :: r) = 0 + countFlag .dirty r := rfl
theorem c4 (g : Nat) (r : List DirtyEntry) : countFlag .dirty (⟨g, .dirty⟩ :: r) = 1 + countFlag .dirty r := rfl
theorem ad (g : Nat) (l : List DirtyEntry) (h : AllDirty l) : AllDirty (l ++ [⟨g, .dirty⟩]) := by
  induction l with
  | nil => exact ⟨rfl, trivial⟩
  | cons a t ih => exact ⟨h.1, ih h.2⟩
theorem ah (l : List DirtyEntry) (h : AllDirty l) : HarvestedBeforeDirty l := by
  induction l with
  | nil => trivial
  | cons a t ih => exact ⟨fun _ => ih h.2, fun _ => h.2⟩
theorem hd' (g : Nat) (l : List DirtyEntry) (h : HarvestedBeforeDirty l) : HarvestedBeforeDirty (l ++ [⟨g, .dirty⟩]) := by
  induction l with
  | nil => exact ⟨fun _ => trivial, fun _ => trivial⟩
  | cons a t ih => exact ⟨fun z => ih (h.1 z), fun z => ad _ _ (h.2 z)⟩
theorem hv (l : List DirtyEntry) (h : HarvestedBeforeDirty l) (p : 0 < countFlag .dirty l) : HarvestedBeforeDirty (harvestFirstDirty l) ∧ countFlag .harvested (harvestFirstDirty l) = countFlag .harvested l + 1 ∧ countFlag .dirty (harvestFirstDirty l) + 1 = countFlag .dirty l := by
  induction l with
  | nil => exact absurd p (Nat.lt_irrefl 0)
  | cons a t ih =>
    obtain ⟨g, f⟩ := a; cases f with
    | dirty => simp only [harvestFirstDirty, c1, c2, c3, c4]; exact ⟨⟨fun _ => ah _ (h.2 rfl), fun z => (by cases z)⟩, by omega, by omega⟩
    | harvested => rw [c3] at p; have q := ih (h.1 rfl) (by omega); simp only [harvestFirstDirty, c1, c3]; exact ⟨⟨fun _ => q.1, fun z => (by cases z)⟩, by omega, by omega⟩
theorem rp (l : List DirtyEntry) : ∀ n, HarvestedBeforeDirty l → HarvestedBeforeDirty (reapHarvested n l) ∧ countReapable n l + countFlag .harvested (reapHarvested n l) = countFlag .harvested l ∧ countFlag .dirty (reapHarvested n l) = countFlag .dirty l ∧ countReapable n l + (reapHarvested n l).length = l.length := by
  induction l with
  | nil => intro n h; cases n <;> simp only [reapHarvested, countReapable] <;> exact ⟨h, by simp [countFlag], trivial, by simp⟩
  | cons a t ih =>
    intro n h; cases n with
    | zero => simp only [reapHarvested, countReapable]; exact ⟨h, by omega, trivial, by omega⟩
    | succ n =>
      obtain ⟨g, f⟩ := a; cases f with
      | dirty => simp only [reapHarvested, countReapable]; exact ⟨h, by omega, trivial, by omega⟩
      | harvested => have q := ih n (h.1 rfl); simp only [reapHarvested, countReapable, c1, c3, List.length_cons]; exact ⟨q.1, by omega, by omega, by omega⟩
theorem z0 (l : List DirtyEntry) (n : Nat) (h : countFlag .harvested l = 0) : reapHarvested n l = l ∧ countReapable n l = 0 := by
  cases n with
  | zero => simp only [reapHarvested, countReapable]; exact ⟨trivial, trivial⟩
  | succ n => cases l with
    | nil => simp only [reapHarvested, countReapable]; exact ⟨trivial, trivial⟩
    | cons a t => obtain ⟨g, f⟩ := a; cases f with
      | dirty => simp only [reapHarvested, countReapable]; exact ⟨trivial, trivial⟩
      | harvested => rw [c1] at h; omega
theorem z1 (s : DirtyRingState) (n : Nat) (h : ValidDirtyRing s) (e : s.harvestIndex = s.resetIndex) : reapHarvested n s.ring = s.ring ∧ countReapable n s.ring = 0 := z0 s.ring n (by obtain ⟨_, _, _, _, _, _, _, h8, _⟩ := h; omega)
--nohint c1
--nohint c2
--nohint c3
--nohint c4
--nohint ad
--nohint ah
--nohint hd
--nohint hv
--nohint rp
--nohint z0
--nohint z1

set_option maxHeartbeats 0 in
theorem step_ok (s : DirtyRingState) (op : DirtyRingOp) (h : ValidDirtyRing s) : ValidDirtyRing (stepDirtyRing s op) := by
  have hv0 := h
  simp only [ValidDirtyRing] at h
  cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidDirtyRing]); (repeat' apply And.intro)))
  · omega
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · exact hd' _ _ h.2.2.2.2.2.2.1
  · grind [countFlag, countFlag_app_add]
  · grind [countFlag, countFlag_app_add]
  · omega
  · omega
  · grind []
  · omega
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · exact hd' _ _ h.2.2.2.2.2.2.1
  · grind [countFlag, countFlag_app_add]
  · grind [countFlag, countFlag_app_add]
  · omega
  · omega
  · grind []
  · omega
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · exact hd' _ _ h.2.2.2.2.2.2.1
  · grind [countFlag, countFlag_app_add]
  · grind [countFlag, countFlag_app_add]
  · omega
  · omega
  · grind []
  · omega
  · omega
  · omega
  · assumption
  · grind [harvestFirstDirty, harvestFirstDirty_len_le, harvestFirstDirty_len_eq]
  · grind [harvestFirstDirty, harvestFirstDirty_len_le, harvestFirstDirty_len_eq]
  · obtain ⟨_, _, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h; exact (hv _ h7 (by omega)).1
  · obtain ⟨_, _, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h; have := (hv _ h7 (by omega)).2.1; omega
  · obtain ⟨_, _, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h; have := (hv _ h7 (by omega)).2.2; omega
  · omega
  · omega
  · grind [harvestFirstDirty, harvestFirstDirty_len_le, harvestFirstDirty_len_eq]
  · omega
  · omega
  · rename_i n; obtain ⟨_, _, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h; have := (rp s.ring n h7).2; omega
  · omega
  · rename_i n; obtain ⟨_, _, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h; have := (rp s.ring n h7).2; omega
  · rename_i n; obtain ⟨_, _, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h; have := (rp s.ring n h7).2; omega
  · exact (rp _ _ h.2.2.2.2.2.2.1).1
  · rename_i n; obtain ⟨_, _, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h; have := (rp s.ring n h7).2; omega
  · rename_i n; obtain ⟨_, _, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h; have := (rp s.ring n h7).2; omega
  · omega
  · omega
  · rename_i n; obtain ⟨_, _, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h; have := (rp s.ring n h7).2; omega
theorem run_ok (ops : List DirtyRingOp) : ∀ s, ValidDirtyRing s → ValidDirtyRing (runDirtyRing s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (rSz sLim : Nat) : ValidDirtyRing (initDirtyRing rSz sLim) := by
  first | (simp [ValidDirtyRing, initDirtyRing, harvestFirstDirty, reapHarvested, countReapable, countFlag, AllDirty, HarvestedBeforeDirty, AllDirty_mem, AllDirty_append, harvestFirstDirty_len_le, harvestFirstDirty_len_eq, AllDirty_cat, AllDirty_gp, countFlag_app_add]; done) | grind [ValidDirtyRing, initDirtyRing, harvestFirstDirty, reapHarvested, countReapable, countFlag, AllDirty, HarvestedBeforeDirty, AllDirty_mem, AllDirty_append, harvestFirstDirty_len_le, harvestFirstDirty_len_eq, AllDirty_cat, AllDirty_gp, countFlag_app_add] | (simp [ValidDirtyRing, initDirtyRing, harvestFirstDirty, reapHarvested, countReapable, countFlag, AllDirty, HarvestedBeforeDirty, AllDirty_mem, AllDirty_append, harvestFirstDirty_len_le, harvestFirstDirty_len_eq, AllDirty_cat, AllDirty_gp, countFlag_app_add]; omega)
theorem reach_ok (rSz sLim : Nat) (ops : List DirtyRingOp) : ValidDirtyRing (runDirtyRing (initDirtyRing rSz sLim) ops) := run_ok ops _ (init_ok rSz sLim)
grind_pattern reach_ok => runDirtyRing (initDirtyRing rSz sLim) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDirtyRing, initDirtyRing, harvestFirstDirty, reapHarvested, countReapable, countFlag, AllDirty, HarvestedBeforeDirty, AllDirty_mem, AllDirty_append, harvestFirstDirty_len_le, harvestFirstDirty_len_eq, AllDirty_cat, AllDirty_gp, countFlag_app_add]; done) | grind [ValidDirtyRing, initDirtyRing, harvestFirstDirty, reapHarvested, countReapable, countFlag, AllDirty, HarvestedBeforeDirty, AllDirty_mem, AllDirty_append, harvestFirstDirty_len_le, harvestFirstDirty_len_eq, AllDirty_cat, AllDirty_gp, countFlag_app_add] | (simp [ValidDirtyRing, initDirtyRing, harvestFirstDirty, reapHarvested, countReapable, countFlag, AllDirty, HarvestedBeforeDirty, AllDirty_mem, AllDirty_append, harvestFirstDirty_len_le, harvestFirstDirty_len_eq, AllDirty_cat, AllDirty_gp, countFlag_app_add]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [harvestFirstDirty, reapHarvested, countReapable, countFlag, AllDirty, HarvestedBeforeDirty, AllDirty_mem, AllDirty_append, harvestFirstDirty_len_le, harvestFirstDirty_len_eq, AllDirty_cat, AllDirty_gp, countFlag_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | rfl | grind [harvestFirstDirty, reapHarvested, countReapable, countFlag, AllDirty, HarvestedBeforeDirty, AllDirty_mem, AllDirty_append, harvestFirstDirty_len_le, harvestFirstDirty_len_eq, AllDirty_cat, AllDirty_gp, countFlag_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [harvestFirstDirty, reapHarvested, countReapable, countFlag, AllDirty, HarvestedBeforeDirty, AllDirty_mem, AllDirty_append, harvestFirstDirty_len_le, harvestFirstDirty_len_eq, AllDirty_cat, AllDirty_gp, countFlag_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | rfl | grind [harvestFirstDirty, reapHarvested, countReapable, countFlag, AllDirty, HarvestedBeforeDirty, AllDirty_mem, AllDirty_append, harvestFirstDirty_len_le, harvestFirstDirty_len_eq, AllDirty_cat, AllDirty_gp, countFlag_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [harvestFirstDirty, reapHarvested, countReapable, countFlag, AllDirty, HarvestedBeforeDirty, AllDirty_mem, AllDirty_append, harvestFirstDirty_len_le, harvestFirstDirty_len_eq, AllDirty_cat, AllDirty_gp, countFlag_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | rfl | grind [harvestFirstDirty, reapHarvested, countReapable, countFlag, AllDirty, HarvestedBeforeDirty, AllDirty_mem, AllDirty_append, harvestFirstDirty_len_le, harvestFirstDirty_len_eq, AllDirty_cat, AllDirty_gp, countFlag_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [harvestFirstDirty, reapHarvested, countReapable, countFlag, AllDirty, HarvestedBeforeDirty, AllDirty_mem, AllDirty_append, harvestFirstDirty_len_le, harvestFirstDirty_len_eq, AllDirty_cat, AllDirty_gp, countFlag_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | rfl | grind [harvestFirstDirty, reapHarvested, countReapable, countFlag, AllDirty, HarvestedBeforeDirty, AllDirty_mem, AllDirty_append, harvestFirstDirty_len_le, harvestFirstDirty_len_eq, AllDirty_cat, AllDirty_gp, countFlag_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [harvestFirstDirty, reapHarvested, countReapable, countFlag, AllDirty, HarvestedBeforeDirty, AllDirty_mem, AllDirty_append, harvestFirstDirty_len_le, harvestFirstDirty_len_eq, AllDirty_cat, AllDirty_gp, countFlag_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | rfl | grind [harvestFirstDirty, reapHarvested, countReapable, countFlag, AllDirty, HarvestedBeforeDirty, AllDirty_mem, AllDirty_append, harvestFirstDirty_len_le, harvestFirstDirty_len_eq, AllDirty_cat, AllDirty_gp, countFlag_app_add]))
  · (simp_all [harvestFirstDirty, reapHarvested, countReapable, countFlag, initDirtyRing, stepDirtyRing, runDirtyRing, AllDirty, HarvestedBeforeDirty, ValidDirtyRing, dirtyRingWitnessTrace, AllDirty_mem, AllDirty_append, harvestFirstDirty_len_le, harvestFirstDirty_len_eq, AllDirty_cat, AllDirty_gp, countFlag_app_add]; done)
  · (simp_all [harvestFirstDirty, reapHarvested, countReapable, countFlag, initDirtyRing, stepDirtyRing, runDirtyRing, AllDirty, HarvestedBeforeDirty, ValidDirtyRing, dirtyRingWitnessTrace, AllDirty_mem, AllDirty_append, harvestFirstDirty_len_le, harvestFirstDirty_len_eq, AllDirty_cat, AllDirty_gp, countFlag_app_add]; done)
  · (simp_all [harvestFirstDirty, reapHarvested, countReapable, countFlag, initDirtyRing, stepDirtyRing, runDirtyRing, AllDirty, HarvestedBeforeDirty, ValidDirtyRing, dirtyRingWitnessTrace, AllDirty_mem, AllDirty_append, harvestFirstDirty_len_le, harvestFirstDirty_len_eq, AllDirty_cat, AllDirty_gp, countFlag_app_add]; done)
  · grind [ValidDirtyRing, stepDirtyRing, harvestFirstDirty, reapHarvested, countReapable, countFlag, AllDirty, HarvestedBeforeDirty, AllDirty_mem, AllDirty_append, harvestFirstDirty_len_le, harvestFirstDirty_len_eq, AllDirty_cat, AllDirty_gp, countFlag_app_add]
  · grind [ValidDirtyRing, stepDirtyRing, harvestFirstDirty, reapHarvested, countReapable, countFlag, AllDirty, HarvestedBeforeDirty, AllDirty_mem, AllDirty_append, harvestFirstDirty_len_le, harvestFirstDirty_len_eq, AllDirty_cat, AllDirty_gp, countFlag_app_add]
  · exact (z1 _ _ (by assumption) (by assumption)).1
  · rename_i s n h e; show s.resetIndex + countReapable n s.ring = _; rw [(z1 s n h e).2]; rfl
  · rename_i s n h e; show s.reapedTotal + countReapable n s.ring = _; rw [(z1 s n h e).2]; rfl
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
