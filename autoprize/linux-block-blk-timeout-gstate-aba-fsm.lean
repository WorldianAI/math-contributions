/-
  AutoPrize (autoprize.org), problem linux-block-blk-timeout-gstate-aba-fsm
  Accepted 2026-12-31, proof id 59681, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findSlot_mem (k : Nat) (l : List RqSlot) (e : RqSlot) (h : findSlot k l = some e) : e ∈ l ∧ e.tag = k := by
  induction l <;> first | grind [findSlot] | grind (splits := 20) [findSlot, Option.isSome]
theorem findSlot_none (k : Nat) (l : List RqSlot) (h : findSlot k l = none) : ∀ e ∈ l, e.tag ≠ k := by
  induction l <;> first | grind [findSlot] | grind (splits := 20) [findSlot, Option.isSome]
theorem findSlot_isNone (k : Nat) (l : List RqSlot) (h : (findSlot k l).isSome = false) : findSlot k l = none := by
  induction l <;> first | grind [findSlot, Option.isSome] | grind (splits := 20) [findSlot, Option.isSome, Option.isSome]
theorem findSlot_uniq (l : List RqSlot) (e : RqSlot) (hn : NoDupTag l) (h : e ∈ l) : findSlot e.tag l = some e := by
  induction l <;> first | grind [findSlot, NoDupTag] | grind (splits := 20) [findSlot, NoDupTag, Option.isSome]
theorem updateSlot_mem (k : Nat) (fn : RqSlot → RqSlot) (l : List RqSlot) (x : RqSlot) (h : x ∈ updateSlot k fn l) : x ∈ l ∨ ∃ e, findSlot k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findSlot, updateSlot] | grind (splits := 20) [findSlot, updateSlot, Option.isSome]
theorem updateSlot_same (k : Nat) (fn : RqSlot → RqSlot) (l : List RqSlot) (hf : ∀ e, (fn e).tag = e.tag) : findSlot k (updateSlot k fn l) = (findSlot k l).map fn := by
  induction l <;> first | grind [findSlot, updateSlot] | grind (splits := 20) [findSlot, updateSlot, Option.isSome]
theorem updateSlot_other (k j : Nat) (fn : RqSlot → RqSlot) (l : List RqSlot) (hf : ∀ e, (fn e).tag = e.tag) (h : j ≠ k) : findSlot j (updateSlot k fn l) = findSlot j l := by
  induction l <;> first | grind [findSlot, updateSlot] | grind (splits := 20) [findSlot, updateSlot, Option.isSome]
theorem updateSlot_memk (k : Nat) (fn : RqSlot → RqSlot) (l : List RqSlot) (x : RqSlot) (hf : ∀ e, (fn e).tag = e.tag) (hn : NoDupTag l) (h : x ∈ updateSlot k fn l) : (x ∈ l ∧ x.tag ≠ k) ∨ ∃ e, findSlot k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findSlot, updateSlot, NoDupTag, updateSlot_mem, findSlot_mem] | grind (splits := 20) [findSlot, updateSlot, NoDupTag, updateSlot_mem, findSlot_mem, Option.isSome]
theorem sumGen_updateSlot (k : Nat) (fn : RqSlot → RqSlot) (l : List RqSlot) (e : RqSlot) (h : findSlot k l = some e) : sumGen (updateSlot k fn l) + (e.gen) = sumGen l + ((fn e).gen) := by
  induction l <;> first | grind [findSlot, updateSlot, sumGen] | grind (splits := 20) [findSlot, updateSlot, sumGen, Option.isSome]
theorem sumGen_findSlot_le (k : Nat) (l : List RqSlot) (e : RqSlot) (h : findSlot k l = some e) : (e.gen) ≤ sumGen l := by
  induction l <;> first | grind [findSlot, sumGen] | grind (splits := 20) [findSlot, sumGen, Option.isSome]
theorem updateSlot_length (k : Nat) (fn : RqSlot → RqSlot) (l : List RqSlot) : (updateSlot k fn l).length = l.length := by
  induction l <;> first | grind [updateSlot] | grind (splits := 20) [updateSlot, Option.isSome]
theorem NoDupTag_updateSlot (k : Nat) (fn : RqSlot → RqSlot) (l : List RqSlot) (hf : ∀ e, (fn e).tag = e.tag) (h : NoDupTag l) : NoDupTag (updateSlot k fn l) := by
  induction l <;> first | grind [updateSlot, NoDupTag, findSlot_mem, updateSlot_mem] | grind (splits := 20) [updateSlot, NoDupTag, findSlot_mem, updateSlot_mem, Option.isSome]
theorem sumGen_append (l m : List RqSlot) : sumGen (l ++ m) = sumGen l + sumGen m := by
  induction l <;> first | grind [sumGen] | grind (splits := 20) [sumGen, Option.isSome]
theorem NoDupTag_append (l : List RqSlot) (a : RqSlot) (h : NoDupTag l) (h2 : ∀ x ∈ l, x.tag ≠ a.tag) : NoDupTag (l ++ [a]) := by
  induction l <;> first | grind [NoDupTag] | grind (splits := 20) [NoDupTag, Option.isSome]
theorem NoDupTag_cat_tag (l m : List RqSlot) : NoDupTag (l ++ m) ↔ NoDupTag l ∧ NoDupTag m ∧ ∀ x ∈ l, ∀ y ∈ m, x.tag ≠ y.tag := by
  induction l <;> first | grind [NoDupTag] | grind (splits := 20) [NoDupTag, Option.isSome]
theorem findSlot_gs (tag : Nat) (l : List RqSlot) (x : RqSlot) (h : findSlot tag l = some x) : x ∈ l ∧ (x.tag == tag) := by
  induction l <;> first | grind [findSlot] | grind (splits := 20) [findSlot, Option.isSome]
theorem findSlot_gn (tag : Nat) (l : List RqSlot) (h : findSlot tag l = none) : ∀ x ∈ l, ¬(x.tag == tag) := by
  induction l <;> first | grind [findSlot] | grind (splits := 20) [findSlot, Option.isSome]
theorem countState_app_add (st : RqState) (l m : List RqSlot) : countState st (l ++ m) = countState st l + countState st m := by
  induction l <;> first | grind [countState] | grind (splits := 20) [countState, Option.isSome]
theorem sumGen_app_add  (l m : List RqSlot) : sumGen  (l ++ m) = sumGen  l + sumGen  m := by
  induction l <;> first | grind [sumGen] | grind (splits := 20) [sumGen, Option.isSome]
theorem countState_updateSlot (st : RqState) (k : Nat) (fn : RqSlot → RqSlot) (l : List RqSlot) (e : RqSlot) (h : findSlot k l = some e) : countState st (updateSlot k fn l) + ((if e.rqState == st then 1 else 0)) = countState st l + ((if (fn e).rqState == st then 1 else 0)) := by
  induction l <;> first | grind [findSlot, updateSlot, countState] | grind (splits := 20) [findSlot, updateSlot, countState, Option.isSome]
theorem countState_findSlot_ge (st : RqState) (k : Nat) (l : List RqSlot) (e : RqSlot) (h : findSlot k l = some e) : ((if e.rqState == st then 1 else 0)) ≤ countState st l := by
  induction l <;> first | grind [findSlot, countState] | grind (splits := 20) [findSlot, countState, Option.isSome]
theorem ff (k j : Nat) (f : RqSlot → RqSlot) (hf : ∀ x, (f x).tag = x.tag) (l : List RqSlot) : findSlot k (updateSlot j f l) = if k = j then (findSlot k l).map f else findSlot k l := by
  induction l with
  | nil => simp [findSlot, updateSlot]
  | cons a t ih =>
    simp only [findSlot, updateSlot]
    by_cases e : a.tag = j <;> by_cases q : a.tag = k <;> by_cases r : k = j <;> simp_all [findSlot]
theorem fm (k : Nat) (l : List RqSlot) (x : RqSlot) (h : findSlot k l = some x) : x ∈ l ∧ x.tag = k := by
  induction l with
  | nil => simp [findSlot] at h
  | cons a t ih =>
    simp only [findSlot] at h; split at h
    · rename_i e; simp at h; subst h; simp_all
    · have := ih h; simp [this]
--nohint ff
--nohint fm
theorem ps (k g : Nat) (s : TimeoutState) (op : TimeoutOp) (h : ∃ r, findSlot k s.slots = some r ∧ g ≤ r.gen) : ∃ r, findSlot k (stepTimeout s op).slots = some r ∧ g ≤ r.gen := by
  obtain ⟨r, h1, h2⟩ := h
  cases op <;> simp only [stepTimeout] <;> (repeat' split) <;> first
      | exact ⟨r, h1, h2⟩
      | (dsimp only; rw [ff _ _ _ (by intro x; rfl)]; split
         · refine ⟨_, by rw [h1]; rfl, ?_⟩
           dsimp only; omega
         · exact ⟨r, h1, h2⟩)
theorem pr (k g : Nat) (ops : List TimeoutOp) : ∀ s : TimeoutState, (∃ r, findSlot k s.slots = some r ∧ g ≤ r.gen) → ∃ r, findSlot k (runTimeout s ops).slots = some r ∧ g ≤ r.gen := by
  induction ops with
  | nil => intro s h; exact h
  | cons o t ih => intro s h; exact ih _ (ps _ _ _ _ h)
theorem mk (n : Nat) : ∀ r ∈ mkSlots n, r.tag < n ∧ r.gen = 0 ∧ r.rqState = .idle := by
  induction n with
  | zero => simp [mkSlots]
  | succ n ih =>
    intro r hr; simp only [mkSlots, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · have := ih r hr; exact ⟨by omega, this.2⟩
    · exact ⟨by simp, rfl, rfl⟩
theorem c0 (l : List RqSlot) (h : ∀ r ∈ l, r.gen = 0 ∧ r.rqState = .idle) : countState .inFlight l = 0 ∧ countState .complete l = 0 ∧ sumGen l = 0 := by
  induction l with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons a t ih =>
    have := ih (fun r hr => h r (List.mem_cons_of_mem _ hr)); have q := h a (by simp)
    simp [countState, sumGen, this, q]
theorem na (l : List RqSlot) (a : RqSlot) (h : NoDupTag l) (h2 : ∀ x ∈ l, x.tag ≠ a.tag) : NoDupTag (l ++ [a]) := by
  induction l with
  | nil => exact ⟨by simp, trivial⟩
  | cons b t ih =>
    refine ⟨?_, ih h.2 (fun x hx => h2 x (List.mem_cons_of_mem _ hx))⟩
    intro x hx
    have hx : x ∈ t ++ [a] := hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h.1 x hx
    · rw [List.mem_singleton.1 hx]; exact h2 b (by simp)
theorem nm (n : Nat) : NoDupTag (mkSlots n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact na _ _ ih (fun x hx => Nat.ne_of_lt (mk n x hx).1)
--nohint ps
--nohint pr
--nohint mk
--nohint c0
--nohint na
--nohint nm

theorem step_ok (s : TimeoutState) (op : TimeoutOp) (h : ValidTimeout s) : ValidTimeout (stepTimeout s op) := by
  simp only [ValidTimeout] at h
  cases op <;> (try simp only [stepTimeout]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidTimeout]); (repeat' apply And.intro) <;> first | omega | grind [ValidTimeout, mkSlots, findSlot, updateSlot, countState, sumGen, NoDupTag, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_memk, sumGen_updateSlot, sumGen_findSlot_le, updateSlot_length, NoDupTag_updateSlot, sumGen_append, NoDupTag_append, NoDupTag_cat_tag, findSlot_gs, findSlot_gn, countState_app_add, sumGen_app_add, countState_updateSlot, countState_findSlot_ge] | grind (splits := 20) [ValidTimeout, Option.isSome, mkSlots, findSlot, updateSlot, countState, sumGen, NoDupTag, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_memk, sumGen_updateSlot, sumGen_findSlot_le, updateSlot_length, NoDupTag_updateSlot, sumGen_append, NoDupTag_append, NoDupTag_cat_tag, findSlot_gs, findSlot_gn, countState_app_add, sumGen_app_add, countState_updateSlot, countState_findSlot_ge, cases RqState] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidTimeout, mkSlots, findSlot, updateSlot, countState, sumGen, NoDupTag, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_memk, sumGen_updateSlot, sumGen_findSlot_le, updateSlot_length, NoDupTag_updateSlot, sumGen_append, NoDupTag_append, NoDupTag_cat_tag, findSlot_gs, findSlot_gn, countState_app_add, sumGen_app_add, countState_updateSlot, countState_findSlot_ge, cases RqState]) | ((skip) <;> grind [ValidTimeout, Option.isSome, mkSlots, findSlot, updateSlot, countState, sumGen, NoDupTag, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_memk, sumGen_updateSlot, sumGen_findSlot_le, updateSlot_length, NoDupTag_updateSlot, sumGen_append, NoDupTag_append, NoDupTag_cat_tag, findSlot_gs, findSlot_gn, countState_app_add, sumGen_app_add, countState_updateSlot, countState_findSlot_ge, cases RqState]) | (simp_all [Option.isSome]; grind [mkSlots, findSlot, updateSlot, countState, sumGen, NoDupTag, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_memk, sumGen_updateSlot, sumGen_findSlot_le, updateSlot_length, NoDupTag_updateSlot, sumGen_append, NoDupTag_append, NoDupTag_cat_tag, findSlot_gs, findSlot_gn, countState_app_add, sumGen_app_add, countState_updateSlot, countState_findSlot_ge]) | grind (splits := 25) (ematch := 10) [ValidTimeout, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, mkSlots, findSlot, updateSlot, countState, sumGen, NoDupTag, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_memk, sumGen_updateSlot, sumGen_findSlot_le, updateSlot_length, NoDupTag_updateSlot, sumGen_append, NoDupTag_append, NoDupTag_cat_tag, findSlot_gs, findSlot_gn, countState_app_add, sumGen_app_add, countState_updateSlot, countState_findSlot_ge, cases RqState]))
theorem run_ok (ops : List TimeoutOp) : ∀ s, ValidTimeout s → ValidTimeout (runTimeout s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i n ops
    have c := c0 _ (fun r hr => (mk n r hr).2)
    refine run_ok _ _ ⟨nm n, ?_, ?_, ?_, Nat.le_refl _, c.2.2⟩
    · intro r hr hs; have := (mk n r hr).2.2; simp [this] at hs
    · show 0 = 0 + countState .inFlight (mkSlots n); rw [c.1]
    · show 0 = 0 + countState .complete (mkSlots n); rw [c.2.1]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTimeout]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkSlots, findSlot, updateSlot, countState, sumGen, NoDupTag, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_memk, sumGen_updateSlot, sumGen_findSlot_le, updateSlot_length, NoDupTag_updateSlot, sumGen_append, NoDupTag_append, NoDupTag_cat_tag, findSlot_gs, findSlot_gn, countState_app_add, sumGen_app_add, countState_updateSlot, countState_findSlot_ge])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTimeout]) <;> (repeat' split) <;> first | rfl | grind [mkSlots, findSlot, updateSlot, countState, sumGen, NoDupTag, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_memk, sumGen_updateSlot, sumGen_findSlot_le, updateSlot_length, NoDupTag_updateSlot, sumGen_append, NoDupTag_append, NoDupTag_cat_tag, findSlot_gs, findSlot_gn, countState_app_add, sumGen_app_add, countState_updateSlot, countState_findSlot_ge]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTimeout]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkSlots, findSlot, updateSlot, countState, sumGen, NoDupTag, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_memk, sumGen_updateSlot, sumGen_findSlot_le, updateSlot_length, NoDupTag_updateSlot, sumGen_append, NoDupTag_append, NoDupTag_cat_tag, findSlot_gs, findSlot_gn, countState_app_add, sumGen_app_add, countState_updateSlot, countState_findSlot_ge])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTimeout]) <;> (repeat' split) <;> first | rfl | grind [mkSlots, findSlot, updateSlot, countState, sumGen, NoDupTag, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_memk, sumGen_updateSlot, sumGen_findSlot_le, updateSlot_length, NoDupTag_updateSlot, sumGen_append, NoDupTag_append, NoDupTag_cat_tag, findSlot_gs, findSlot_gn, countState_app_add, sumGen_app_add, countState_updateSlot, countState_findSlot_ge]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTimeout]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkSlots, findSlot, updateSlot, countState, sumGen, NoDupTag, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_memk, sumGen_updateSlot, sumGen_findSlot_le, updateSlot_length, NoDupTag_updateSlot, sumGen_append, NoDupTag_append, NoDupTag_cat_tag, findSlot_gs, findSlot_gn, countState_app_add, sumGen_app_add, countState_updateSlot, countState_findSlot_ge])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTimeout]) <;> (repeat' split) <;> first | rfl | grind [mkSlots, findSlot, updateSlot, countState, sumGen, NoDupTag, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_memk, sumGen_updateSlot, sumGen_findSlot_le, updateSlot_length, NoDupTag_updateSlot, sumGen_append, NoDupTag_append, NoDupTag_cat_tag, findSlot_gs, findSlot_gn, countState_app_add, sumGen_app_add, countState_updateSlot, countState_findSlot_ge]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTimeout]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkSlots, findSlot, updateSlot, countState, sumGen, NoDupTag, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_memk, sumGen_updateSlot, sumGen_findSlot_le, updateSlot_length, NoDupTag_updateSlot, sumGen_append, NoDupTag_append, NoDupTag_cat_tag, findSlot_gs, findSlot_gn, countState_app_add, sumGen_app_add, countState_updateSlot, countState_findSlot_ge])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTimeout]) <;> (repeat' split) <;> first | rfl | grind [mkSlots, findSlot, updateSlot, countState, sumGen, NoDupTag, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_memk, sumGen_updateSlot, sumGen_findSlot_le, updateSlot_length, NoDupTag_updateSlot, sumGen_append, NoDupTag_append, NoDupTag_cat_tag, findSlot_gs, findSlot_gn, countState_app_add, sumGen_app_add, countState_updateSlot, countState_findSlot_ge]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTimeout]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkSlots, findSlot, updateSlot, countState, sumGen, NoDupTag, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_memk, sumGen_updateSlot, sumGen_findSlot_le, updateSlot_length, NoDupTag_updateSlot, sumGen_append, NoDupTag_append, NoDupTag_cat_tag, findSlot_gs, findSlot_gn, countState_app_add, sumGen_app_add, countState_updateSlot, countState_findSlot_ge])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTimeout]) <;> (repeat' split) <;> first | rfl | grind [mkSlots, findSlot, updateSlot, countState, sumGen, NoDupTag, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_memk, sumGen_updateSlot, sumGen_findSlot_le, updateSlot_length, NoDupTag_updateSlot, sumGen_append, NoDupTag_append, NoDupTag_cat_tag, findSlot_gs, findSlot_gn, countState_app_add, sumGen_app_add, countState_updateSlot, countState_findSlot_ge]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTimeout]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkSlots, findSlot, updateSlot, countState, sumGen, NoDupTag, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_memk, sumGen_updateSlot, sumGen_findSlot_le, updateSlot_length, NoDupTag_updateSlot, sumGen_append, NoDupTag_append, NoDupTag_cat_tag, findSlot_gs, findSlot_gn, countState_app_add, sumGen_app_add, countState_updateSlot, countState_findSlot_ge])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTimeout]) <;> (repeat' split) <;> first | rfl | grind [mkSlots, findSlot, updateSlot, countState, sumGen, NoDupTag, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_memk, sumGen_updateSlot, sumGen_findSlot_le, updateSlot_length, NoDupTag_updateSlot, sumGen_append, NoDupTag_append, NoDupTag_cat_tag, findSlot_gs, findSlot_gn, countState_app_add, sumGen_app_add, countState_updateSlot, countState_findSlot_ge]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTimeout]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkSlots, findSlot, updateSlot, countState, sumGen, NoDupTag, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_memk, sumGen_updateSlot, sumGen_findSlot_le, updateSlot_length, NoDupTag_updateSlot, sumGen_append, NoDupTag_append, NoDupTag_cat_tag, findSlot_gs, findSlot_gn, countState_app_add, sumGen_app_add, countState_updateSlot, countState_findSlot_ge])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTimeout]) <;> (repeat' split) <;> first | rfl | grind [mkSlots, findSlot, updateSlot, countState, sumGen, NoDupTag, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_memk, sumGen_updateSlot, sumGen_findSlot_le, updateSlot_length, NoDupTag_updateSlot, sumGen_append, NoDupTag_append, NoDupTag_cat_tag, findSlot_gs, findSlot_gn, countState_app_add, sumGen_app_add, countState_updateSlot, countState_findSlot_ge]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTimeout]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkSlots, findSlot, updateSlot, countState, sumGen, NoDupTag, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_memk, sumGen_updateSlot, sumGen_findSlot_le, updateSlot_length, NoDupTag_updateSlot, sumGen_append, NoDupTag_append, NoDupTag_cat_tag, findSlot_gs, findSlot_gn, countState_app_add, sumGen_app_add, countState_updateSlot, countState_findSlot_ge])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTimeout]) <;> (repeat' split) <;> first | rfl | grind [mkSlots, findSlot, updateSlot, countState, sumGen, NoDupTag, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_memk, sumGen_updateSlot, sumGen_findSlot_le, updateSlot_length, NoDupTag_updateSlot, sumGen_append, NoDupTag_append, NoDupTag_cat_tag, findSlot_gs, findSlot_gn, countState_app_add, sumGen_app_add, countState_updateSlot, countState_findSlot_ge]))
  · rename_i s ops k r r2 h h1 h2
    obtain ⟨x, e, g⟩ := pr k r.gen ops s ⟨r, h1, Nat.le_refl _⟩
    rw [h2] at e; cases e; exact g
  · grind [ValidTimeout, stepTimeout, mkSlots, findSlot, updateSlot, countState, sumGen, NoDupTag, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_memk, sumGen_updateSlot, sumGen_findSlot_le, updateSlot_length, NoDupTag_updateSlot, sumGen_append, NoDupTag_append, NoDupTag_cat_tag, findSlot_gs, findSlot_gn, countState_app_add, sumGen_app_add, countState_updateSlot, countState_findSlot_ge]
  · grind [ValidTimeout, stepTimeout, mkSlots, findSlot, updateSlot, countState, sumGen, NoDupTag, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_memk, sumGen_updateSlot, sumGen_findSlot_le, updateSlot_length, NoDupTag_updateSlot, sumGen_append, NoDupTag_append, NoDupTag_cat_tag, findSlot_gs, findSlot_gn, countState_app_add, sumGen_app_add, countState_updateSlot, countState_findSlot_ge]
  · grind [ValidTimeout, stepTimeout, mkSlots, findSlot, updateSlot, countState, sumGen, NoDupTag, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_memk, sumGen_updateSlot, sumGen_findSlot_le, updateSlot_length, NoDupTag_updateSlot, sumGen_append, NoDupTag_append, NoDupTag_cat_tag, findSlot_gs, findSlot_gn, countState_app_add, sumGen_app_add, countState_updateSlot, countState_findSlot_ge]
  · (simp_all [mkSlots, findSlot, updateSlot, countState, sumGen, NoDupTag, initTimeout, stepTimeout, runTimeout, ValidTimeout, timeoutWitnessTrace, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_memk, sumGen_updateSlot, sumGen_findSlot_le, updateSlot_length, NoDupTag_updateSlot, sumGen_append, NoDupTag_append, NoDupTag_cat_tag, findSlot_gs, findSlot_gn, countState_app_add, sumGen_app_add, countState_updateSlot, countState_findSlot_ge]; done)
  · (simp_all [mkSlots, findSlot, updateSlot, countState, sumGen, NoDupTag, initTimeout, stepTimeout, runTimeout, ValidTimeout, timeoutWitnessTrace, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_memk, sumGen_updateSlot, sumGen_findSlot_le, updateSlot_length, NoDupTag_updateSlot, sumGen_append, NoDupTag_append, NoDupTag_cat_tag, findSlot_gs, findSlot_gn, countState_app_add, sumGen_app_add, countState_updateSlot, countState_findSlot_ge]; done)
  · (simp_all [mkSlots, findSlot, updateSlot, countState, sumGen, NoDupTag, initTimeout, stepTimeout, runTimeout, ValidTimeout, timeoutWitnessTrace, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_memk, sumGen_updateSlot, sumGen_findSlot_le, updateSlot_length, NoDupTag_updateSlot, sumGen_append, NoDupTag_append, NoDupTag_cat_tag, findSlot_gs, findSlot_gn, countState_app_add, sumGen_app_add, countState_updateSlot, countState_findSlot_ge]; done)
  · (simp_all [mkSlots, findSlot, updateSlot, countState, sumGen, NoDupTag, initTimeout, stepTimeout, runTimeout, ValidTimeout, timeoutWitnessTrace, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_memk, sumGen_updateSlot, sumGen_findSlot_le, updateSlot_length, NoDupTag_updateSlot, sumGen_append, NoDupTag_append, NoDupTag_cat_tag, findSlot_gs, findSlot_gn, countState_app_add, sumGen_app_add, countState_updateSlot, countState_findSlot_ge]; done)
  · (simp_all [mkSlots, findSlot, updateSlot, countState, sumGen, NoDupTag, initTimeout, stepTimeout, runTimeout, ValidTimeout, timeoutWitnessTrace, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_memk, sumGen_updateSlot, sumGen_findSlot_le, updateSlot_length, NoDupTag_updateSlot, sumGen_append, NoDupTag_append, NoDupTag_cat_tag, findSlot_gs, findSlot_gn, countState_app_add, sumGen_app_add, countState_updateSlot, countState_findSlot_ge]; done)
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
