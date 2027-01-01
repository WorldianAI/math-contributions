/-
  AutoPrize (autoprize.org), problem linux-arch-x86-resctrl-cbm-task-migrate-fsm
  Accepted 2026-12-31, proof id 59951, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findGroup_mem (k : Nat) (l : List ClosidGroup) (e : ClosidGroup) (h : findGroup k l = some e) : e ∈ l ∧ e.closid = k := by
  induction l <;> first | grind [findGroup] | grind (splits := 20) [findGroup, Option.isSome]
theorem findGroup_none (k : Nat) (l : List ClosidGroup) (h : findGroup k l = none) : ∀ e ∈ l, e.closid ≠ k := by
  induction l <;> first | grind [findGroup] | grind (splits := 20) [findGroup, Option.isSome]
theorem findGroup_isNone (k : Nat) (l : List ClosidGroup) (h : (findGroup k l).isSome = false) : findGroup k l = none := by
  induction l <;> first | grind [findGroup, Option.isSome] | grind (splits := 20) [findGroup, Option.isSome, Option.isSome]
theorem findGroup_uniq (l : List ClosidGroup) (e : ClosidGroup) (hn : NoDupClosid l) (h : e ∈ l) : findGroup e.closid l = some e := by
  induction l <;> first | grind [findGroup, NoDupClosid] | grind (splits := 20) [findGroup, NoDupClosid, Option.isSome]
theorem updateGroup_mem (k : Nat) (fn : ClosidGroup → ClosidGroup) (l : List ClosidGroup) (x : ClosidGroup) (h : x ∈ updateGroup k fn l) : x ∈ l ∨ ∃ e, findGroup k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findGroup, updateGroup] | grind (splits := 20) [findGroup, updateGroup, Option.isSome]
theorem updateGroup_same (k : Nat) (fn : ClosidGroup → ClosidGroup) (l : List ClosidGroup) (hf : ∀ e, (fn e).closid = e.closid) : findGroup k (updateGroup k fn l) = (findGroup k l).map fn := by
  induction l <;> first | grind [findGroup, updateGroup] | grind (splits := 20) [findGroup, updateGroup, Option.isSome]
theorem updateGroup_other (k j : Nat) (fn : ClosidGroup → ClosidGroup) (l : List ClosidGroup) (hf : ∀ e, (fn e).closid = e.closid) (h : j ≠ k) : findGroup j (updateGroup k fn l) = findGroup j l := by
  induction l <;> first | grind [findGroup, updateGroup] | grind (splits := 20) [findGroup, updateGroup, Option.isSome]
theorem updateGroup_memk (k : Nat) (fn : ClosidGroup → ClosidGroup) (l : List ClosidGroup) (x : ClosidGroup) (hf : ∀ e, (fn e).closid = e.closid) (hn : NoDupClosid l) (h : x ∈ updateGroup k fn l) : (x ∈ l ∧ x.closid ≠ k) ∨ ∃ e, findGroup k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findGroup, updateGroup, NoDupClosid, updateGroup_mem, findGroup_mem] | grind (splits := 20) [findGroup, updateGroup, NoDupClosid, updateGroup_mem, findGroup_mem, Option.isSome]
theorem countActive_updateGroup (k : Nat) (fn : ClosidGroup → ClosidGroup) (l : List ClosidGroup) (e : ClosidGroup) (h : findGroup k l = some e) : countActive (updateGroup k fn l) + ((if e.inUse then 1 else 0)) = countActive l + ((if (fn e).inUse then 1 else 0)) := by
  induction l <;> first | grind [findGroup, updateGroup, countActive] | grind (splits := 20) [findGroup, updateGroup, countActive, Option.isSome]
theorem sumTasks_updateGroup (k : Nat) (fn : ClosidGroup → ClosidGroup) (l : List ClosidGroup) (e : ClosidGroup) (h : findGroup k l = some e) : sumTasks (updateGroup k fn l) + (e.taskCount) = sumTasks l + ((fn e).taskCount) := by
  induction l <;> first | grind [findGroup, updateGroup, sumTasks] | grind (splits := 20) [findGroup, updateGroup, sumTasks, Option.isSome]
theorem countActive_findGroup_le (k : Nat) (l : List ClosidGroup) (e : ClosidGroup) (h : findGroup k l = some e) : ((if e.inUse then 1 else 0)) ≤ countActive l := by
  induction l <;> first | grind [findGroup, countActive] | grind (splits := 20) [findGroup, countActive, Option.isSome]
theorem sumTasks_findGroup_le (k : Nat) (l : List ClosidGroup) (e : ClosidGroup) (h : findGroup k l = some e) : (e.taskCount) ≤ sumTasks l := by
  induction l <;> first | grind [findGroup, sumTasks] | grind (splits := 20) [findGroup, sumTasks, Option.isSome]
theorem updateGroup_length (k : Nat) (fn : ClosidGroup → ClosidGroup) (l : List ClosidGroup) : (updateGroup k fn l).length = l.length := by
  induction l <;> first | grind [updateGroup] | grind (splits := 20) [updateGroup, Option.isSome]
theorem NoDupClosid_updateGroup (k : Nat) (fn : ClosidGroup → ClosidGroup) (l : List ClosidGroup) (hf : ∀ e, (fn e).closid = e.closid) (h : NoDupClosid l) : NoDupClosid (updateGroup k fn l) := by
  induction l <;> first | grind [updateGroup, NoDupClosid, findGroup_mem, updateGroup_mem] | grind (splits := 20) [updateGroup, NoDupClosid, findGroup_mem, updateGroup_mem, Option.isSome]
theorem countActive_append (l m : List ClosidGroup) : countActive (l ++ m) = countActive l + countActive m := by
  induction l <;> first | grind [countActive] | grind (splits := 20) [countActive, Option.isSome]
theorem sumTasks_append (l m : List ClosidGroup) : sumTasks (l ++ m) = sumTasks l + sumTasks m := by
  induction l <;> first | grind [sumTasks] | grind (splits := 20) [sumTasks, Option.isSome]
theorem NoDupClosid_append (l : List ClosidGroup) (a : ClosidGroup) (h : NoDupClosid l) (h2 : ∀ x ∈ l, x.closid ≠ a.closid) : NoDupClosid (l ++ [a]) := by
  induction l <;> first | grind [NoDupClosid] | grind (splits := 20) [NoDupClosid, Option.isSome]
theorem NoDupClosid_cat_closid (l m : List ClosidGroup) : NoDupClosid (l ++ m) ↔ NoDupClosid l ∧ NoDupClosid m ∧ ∀ x ∈ l, ∀ y ∈ m, x.closid ≠ y.closid := by
  induction l <;> first | grind [NoDupClosid] | grind (splits := 20) [NoDupClosid, Option.isSome]
theorem findGroup_gs (cid : Nat) (l : List ClosidGroup) (x : ClosidGroup) (h : findGroup cid l = some x) : x ∈ l ∧ (x.closid == cid) := by
  induction l <;> first | grind [findGroup] | grind (splits := 20) [findGroup, Option.isSome]
theorem findGroup_gn (cid : Nat) (l : List ClosidGroup) (h : findGroup cid l = none) : ∀ x ∈ l, ¬(x.closid == cid) := by
  induction l <;> first | grind [findGroup] | grind (splits := 20) [findGroup, Option.isSome]
theorem findFreeClosid_gs  (l : List ClosidGroup) (x : ClosidGroup) (h : findFreeClosid  l = some x) : x ∈ l ∧ (!x.inUse) := by
  induction l <;> first | grind [findFreeClosid] | grind (splits := 20) [findFreeClosid, Option.isSome]
theorem findFreeClosid_gn  (l : List ClosidGroup) (h : findFreeClosid  l = none) : ∀ x ∈ l, ¬(!x.inUse) := by
  induction l <;> first | grind [findFreeClosid] | grind (splits := 20) [findFreeClosid, Option.isSome]
theorem countActive_app_add  (l m : List ClosidGroup) : countActive  (l ++ m) = countActive  l + countActive  m := by
  induction l <;> first | grind [countActive] | grind (splits := 20) [countActive, Option.isSome]
theorem sumTasks_app_add  (l m : List ClosidGroup) : sumTasks  (l ++ m) = sumTasks  l + sumTasks  m := by
  induction l <;> first | grind [sumTasks] | grind (splits := 20) [sumTasks, Option.isSome]
theorem NoDupClosid_n_hh (l : List ClosidGroup) : (NoDupClosid l) ↔ (l.map (·.closid)).Nodup := by
  induction l with
  | nil => simp [NoDupClosid]
  | cons a0 t ih => simp only [NoDupClosid, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupClosid_ap_id (a : ClosidGroup) (l : List ClosidGroup) (h : NoDupClosid l) (h2 : ∀ x ∈ l, x.closid ≠ a.closid) : NoDupClosid (l ++ [a]) := by
  rw [NoDupClosid_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateGroup_closid_s_hh (cid : Nat) (f : ClosidGroup → ClosidGroup) (l : List ClosidGroup) (hf_f : ∀ x, (f x).closid = x.closid) : ((updateGroup cid f l).map (·.closid)).Sublist (l.map (·.closid)) := by
  induction l with
  | nil => simp [updateGroup]
  | cons a0 t ih =>
    simp only [updateGroup, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupClosid_updateGroup_id (cid : Nat) (f : ClosidGroup → ClosidGroup) (l : List ClosidGroup) (hf_f : ∀ x, (f x).closid = x.closid) (h : NoDupClosid l) : NoDupClosid (updateGroup cid f l) := by
  rw [NoDupClosid_n_hh] at h ⊢; exact h.sublist (updateGroup_closid_s_hh cid f l hf_f)
theorem countActive_findGroup_fle  (k0 : Nat) (l0 : List ClosidGroup) (e0 : ClosidGroup) (h : findGroup k0 l0 = some e0) : (if e0.inUse then 1 else 0) ≤ countActive l0 := by
  induction l0 with
  | nil => simp [findGroup] at h
  | cons a0 t0 ih =>
    simp only [findGroup] at h; split at h
    · cases h; simp only [countActive]; omega
    · have := ih h; simp only [countActive]; omega
theorem sumTasks_findGroup_fle  (k0 : Nat) (l0 : List ClosidGroup) (e0 : ClosidGroup) (h : findGroup k0 l0 = some e0) : e0.taskCount ≤ sumTasks l0 := by
  induction l0 with
  | nil => simp [findGroup] at h
  | cons a0 t0 ih =>
    simp only [findGroup] at h; split at h
    · cases h; simp only [sumTasks]; omega
    · have := ih h; simp only [sumTasks]; omega
theorem cl (l : List ClosidGroup) : countActive l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a t ih => simp only [countActive, List.length_cons]; split <;> omega
theorem ca (l : List ClosidGroup) (g : ClosidGroup) (h : findFreeClosid l = some g) : countActive l + 1 ≤ l.length := by
  induction l with
  | nil => simp [findFreeClosid] at h
  | cons a t ih =>
    simp only [findFreeClosid] at h; simp only [countActive, List.length_cons]; have := cl t
    cases e : a.inUse <;> simp [e] at h ⊢
    · omega
    · have := ih h; omega
theorem c1 (k : Nat) (l : List ClosidGroup) (g : ClosidGroup) (h : findGroup k l = some g) (hu : g.inUse = true) : 1 ≤ countActive l := by
  induction l with
  | nil => simp [findGroup] at h
  | cons a t ih =>
    simp only [findGroup] at h; simp only [countActive]; split at h
    · cases h; simp [hu]
    · have := ih h; omega
theorem c2 (j k : Nat) (l : List ClosidGroup) (g e : ClosidGroup) (h : findGroup k l = some g) (h2 : findGroup j l = some e) (hu : g.inUse = true) (hv : e.inUse = true) (hn : j ≠ k) : 2 ≤ countActive l := by
  induction l with
  | nil => simp [findGroup] at h
  | cons a t ih =>
    simp only [findGroup] at h h2; simp only [countActive]; split at h <;> split at h2
    · rename_i x y; simp at x y; omega
    · cases h; have := c1 _ _ _ h2 hv; simp [hu]; omega
    · cases h2; have := c1 _ _ _ h hu; simp [hv]; omega
    · have := ih h h2; omega
theorem ap (l : List ClosidGroup) (a : ClosidGroup) : countActive (l ++ [a]) = countActive l + (if a.inUse then 1 else 0) ∧ sumTasks (l ++ [a]) = sumTasks l + a.taskCount ∧ (∀ e k, findGroup k l = some e → findGroup k (l ++ [a]) = some e) ∧ ((∀ x ∈ l, x.closid ≠ a.closid) → NoDupClosid l → NoDupClosid (l ++ [a])) := by
  induction l with
  | nil => exact ⟨by simp [countActive], by simp [sumTasks], fun e k h => by simp [findGroup] at h, fun _ _ => ⟨by simp, trivial⟩⟩
  | cons b t ih => obtain ⟨p, q, r, u⟩ := ih; refine ⟨by simp only [List.cons_append, countActive]; omega, by simp only [List.cons_append, sumTasks]; omega, fun e k h => ?_, fun h1 h2 => ⟨fun x hx => ?_, u (fun x hx => h1 x (by simp [hx])) h2.2⟩⟩
                   · simp only [List.cons_append, findGroup] at h ⊢; split at h
                     · rename_i c; rw [if_pos c]; exact h
                     · rename_i c; rw [if_neg c]; exact r e k h
                   · rcases List.mem_append.1 hx with g | g
                     · exact h2.1 x g
                     · simp at g; rw [g]; exact h1 b (by simp)
theorem mk (c t : Nat) : ∀ n, (mkClosids c t n).length = n ∧ (∀ g ∈ mkClosids c t n, g.closid < n ∧ g.cbmMask = c ∧ (g.inUse = false → g.taskCount = 0)) ∧ NoDupClosid (mkClosids c t n) ∧ (0 < n → (∃ g0, findGroup 0 (mkClosids c t n) = some g0 ∧ g0.inUse = true) ∧ countActive (mkClosids c t n) = 1 ∧ sumTasks (mkClosids c t n) = t) := by
  intro n; induction n with
  | zero => exact ⟨rfl, by simp [mkClosids], trivial, by omega⟩
  | succ n ih => obtain ⟨p, q, r, u⟩ := ih; have w := ap (mkClosids c t n) { closid := n, inUse := decide (n = 0), taskCount := if n == 0 then t else 0, cbmMask := c }
                 refine ⟨by simp [mkClosids, p], fun g hg => ?_, w.2.2.2 (fun x hx => Nat.ne_of_lt (q x hx).1) r, fun _ => ?_⟩
                 · rcases List.mem_append.1 hg with g1 | g1
                   · have := q g g1; exact ⟨by omega, this.2⟩
                   · simp only [List.mem_singleton] at g1; rw [g1]; exact ⟨by simp, rfl, fun z => by simp at z; simp [z]⟩
                 · by_cases z : n = 0
                   · subst z; exact ⟨⟨_, rfl, rfl⟩, rfl, by simp [mkClosids, sumTasks]⟩
                   · obtain ⟨⟨g0, g1, g2⟩, u2, u3⟩ := u (by omega); exact ⟨⟨g0, w.2.2.1 _ _ g1, g2⟩, by simp only [mkClosids]; rw [w.1, u2]; simp [z], by simp only [mkClosids]; rw [w.2.1, u3]; simp [z]⟩
theorem iz (a b c : Nat) : ValidResctrl (initResctrl a b c) := by
  have h1 : 2 ≤ (if a < 2 then 2 else a) := by split <;> omega
  have h2 : 0 < (if b == 0 then 1 else b) := by split <;> simp_all; omega
  obtain ⟨p, q, r, u⟩ := mk (if b == 0 then 1 else b) c (if a < 2 then 2 else a); obtain ⟨u1, u2, u3⟩ := u (by omega)
  exact ⟨h1, h2, p, r, u1, fun g hg => by have := q g hg; exact ⟨this.1, by rw [this.2.1]; exact h2, by rw [this.2.1]; exact Nat.le_refl _, this.2.2⟩, u2.symm, Nat.le_refl _, by simp only [initResctrl]; omega, u3.symm, rfl⟩
--nohint ap
--nohint mk
--nohint iz

theorem step_ok (s : ResctrlState) (op : ResctrlOp) (h : ValidResctrl s) : ValidResctrl (stepResctrl s op) := by
  simp only [ValidResctrl] at h
  cases op <;> (try simp only [stepResctrl]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidResctrl]); (repeat' apply And.intro) <;> first | omega | grind [ValidResctrl, findGroup, findFreeClosid, updateGroup, countActive, sumTasks, mkClosids, NoDupClosid, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_uniq, updateGroup_mem, updateGroup_same, updateGroup_other, updateGroup_memk, countActive_updateGroup, sumTasks_updateGroup, countActive_findGroup_le, sumTasks_findGroup_le, updateGroup_length, NoDupClosid_updateGroup, countActive_append, sumTasks_append, NoDupClosid_append, NoDupClosid_cat_closid, findGroup_gs, findGroup_gn, findFreeClosid_gs, findFreeClosid_gn, countActive_app_add, sumTasks_app_add, NoDupClosid_ap_id, NoDupClosid_updateGroup_id, countActive_findGroup_fle, sumTasks_findGroup_fle, cl, ca, c1, c2] | ((try have q0 := countActive_findGroup_fle (h := by assumption) ..); (try have q1 := sumTasks_findGroup_fle (h := by assumption) ..); first | omega | grind [ValidResctrl, findGroup, findFreeClosid, updateGroup, countActive, sumTasks, mkClosids, NoDupClosid, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_uniq, updateGroup_mem, updateGroup_same, updateGroup_other, updateGroup_memk, countActive_updateGroup, sumTasks_updateGroup, countActive_findGroup_le, sumTasks_findGroup_le, updateGroup_length, NoDupClosid_updateGroup, countActive_append, sumTasks_append, NoDupClosid_append, NoDupClosid_cat_closid, findGroup_gs, findGroup_gn, findFreeClosid_gs, findFreeClosid_gn, countActive_app_add, sumTasks_app_add, NoDupClosid_ap_id, NoDupClosid_updateGroup_id, countActive_findGroup_fle, sumTasks_findGroup_fle, cl, ca, c1, c2]) | grind (splits := 20) [ValidResctrl, Option.isSome, findGroup, findFreeClosid, updateGroup, countActive, sumTasks, mkClosids, NoDupClosid, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_uniq, updateGroup_mem, updateGroup_same, updateGroup_other, updateGroup_memk, countActive_updateGroup, sumTasks_updateGroup, countActive_findGroup_le, sumTasks_findGroup_le, updateGroup_length, NoDupClosid_updateGroup, countActive_append, sumTasks_append, NoDupClosid_append, NoDupClosid_cat_closid, findGroup_gs, findGroup_gn, findFreeClosid_gs, findFreeClosid_gn, countActive_app_add, sumTasks_app_add, NoDupClosid_ap_id, NoDupClosid_updateGroup_id, countActive_findGroup_fle, sumTasks_findGroup_fle, cl, ca, c1, c2] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidResctrl, findGroup, findFreeClosid, updateGroup, countActive, sumTasks, mkClosids, NoDupClosid, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_uniq, updateGroup_mem, updateGroup_same, updateGroup_other, updateGroup_memk, countActive_updateGroup, sumTasks_updateGroup, countActive_findGroup_le, sumTasks_findGroup_le, updateGroup_length, NoDupClosid_updateGroup, countActive_append, sumTasks_append, NoDupClosid_append, NoDupClosid_cat_closid, findGroup_gs, findGroup_gn, findFreeClosid_gs, findFreeClosid_gn, countActive_app_add, sumTasks_app_add, NoDupClosid_ap_id, NoDupClosid_updateGroup_id, countActive_findGroup_fle, sumTasks_findGroup_fle, cl, ca, c1, c2]) | ((skip) <;> grind [ValidResctrl, Option.isSome, findGroup, findFreeClosid, updateGroup, countActive, sumTasks, mkClosids, NoDupClosid, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_uniq, updateGroup_mem, updateGroup_same, updateGroup_other, updateGroup_memk, countActive_updateGroup, sumTasks_updateGroup, countActive_findGroup_le, sumTasks_findGroup_le, updateGroup_length, NoDupClosid_updateGroup, countActive_append, sumTasks_append, NoDupClosid_append, NoDupClosid_cat_closid, findGroup_gs, findGroup_gn, findFreeClosid_gs, findFreeClosid_gn, countActive_app_add, sumTasks_app_add, NoDupClosid_ap_id, NoDupClosid_updateGroup_id, countActive_findGroup_fle, sumTasks_findGroup_fle, cl, ca, c1, c2]) | (simp_all [Option.isSome]; grind [findGroup, findFreeClosid, updateGroup, countActive, sumTasks, mkClosids, NoDupClosid, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_uniq, updateGroup_mem, updateGroup_same, updateGroup_other, updateGroup_memk, countActive_updateGroup, sumTasks_updateGroup, countActive_findGroup_le, sumTasks_findGroup_le, updateGroup_length, NoDupClosid_updateGroup, countActive_append, sumTasks_append, NoDupClosid_append, NoDupClosid_cat_closid, findGroup_gs, findGroup_gn, findFreeClosid_gs, findFreeClosid_gn, countActive_app_add, sumTasks_app_add, NoDupClosid_ap_id, NoDupClosid_updateGroup_id, countActive_findGroup_fle, sumTasks_findGroup_fle, cl, ca, c1, c2]) | grind (splits := 25) (ematch := 10) [ValidResctrl, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findGroup, findFreeClosid, updateGroup, countActive, sumTasks, mkClosids, NoDupClosid, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_uniq, updateGroup_mem, updateGroup_same, updateGroup_other, updateGroup_memk, countActive_updateGroup, sumTasks_updateGroup, countActive_findGroup_le, sumTasks_findGroup_le, updateGroup_length, NoDupClosid_updateGroup, countActive_append, sumTasks_append, NoDupClosid_append, NoDupClosid_cat_closid, findGroup_gs, findGroup_gn, findFreeClosid_gs, findFreeClosid_gn, countActive_app_add, sumTasks_app_add, NoDupClosid_ap_id, NoDupClosid_updateGroup_id, countActive_findGroup_fle, sumTasks_findGroup_fle, cl, ca, c1, c2]))
theorem run_ok (ops : List ResctrlOp) : ∀ s, ValidResctrl s → ValidResctrl (runResctrl s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

theorem rz (ops : List ResctrlOp) : ∀ s : ResctrlState, ValidResctrl s → ValidResctrl (runResctrl s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons o r ih => intro s h; exact ih _ (step_ok s o h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i a b c ops
    exact rz ops _ (iz a b c)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepResctrl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findGroup, findFreeClosid, updateGroup, countActive, sumTasks, mkClosids, NoDupClosid, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_uniq, updateGroup_mem, updateGroup_same, updateGroup_other, updateGroup_memk, countActive_updateGroup, sumTasks_updateGroup, countActive_findGroup_le, sumTasks_findGroup_le, updateGroup_length, NoDupClosid_updateGroup, countActive_append, sumTasks_append, NoDupClosid_append, NoDupClosid_cat_closid, findGroup_gs, findGroup_gn, findFreeClosid_gs, findFreeClosid_gn, countActive_app_add, sumTasks_app_add, NoDupClosid_ap_id, NoDupClosid_updateGroup_id, countActive_findGroup_fle, sumTasks_findGroup_fle, cl, ca, c1, c2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepResctrl]) <;> (repeat' split) <;> first | rfl | grind [findGroup, findFreeClosid, updateGroup, countActive, sumTasks, mkClosids, NoDupClosid, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_uniq, updateGroup_mem, updateGroup_same, updateGroup_other, updateGroup_memk, countActive_updateGroup, sumTasks_updateGroup, countActive_findGroup_le, sumTasks_findGroup_le, updateGroup_length, NoDupClosid_updateGroup, countActive_append, sumTasks_append, NoDupClosid_append, NoDupClosid_cat_closid, findGroup_gs, findGroup_gn, findFreeClosid_gs, findFreeClosid_gn, countActive_app_add, sumTasks_app_add, NoDupClosid_ap_id, NoDupClosid_updateGroup_id, countActive_findGroup_fle, sumTasks_findGroup_fle, cl, ca, c1, c2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepResctrl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findGroup, findFreeClosid, updateGroup, countActive, sumTasks, mkClosids, NoDupClosid, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_uniq, updateGroup_mem, updateGroup_same, updateGroup_other, updateGroup_memk, countActive_updateGroup, sumTasks_updateGroup, countActive_findGroup_le, sumTasks_findGroup_le, updateGroup_length, NoDupClosid_updateGroup, countActive_append, sumTasks_append, NoDupClosid_append, NoDupClosid_cat_closid, findGroup_gs, findGroup_gn, findFreeClosid_gs, findFreeClosid_gn, countActive_app_add, sumTasks_app_add, NoDupClosid_ap_id, NoDupClosid_updateGroup_id, countActive_findGroup_fle, sumTasks_findGroup_fle, cl, ca, c1, c2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepResctrl]) <;> (repeat' split) <;> first | rfl | grind [findGroup, findFreeClosid, updateGroup, countActive, sumTasks, mkClosids, NoDupClosid, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_uniq, updateGroup_mem, updateGroup_same, updateGroup_other, updateGroup_memk, countActive_updateGroup, sumTasks_updateGroup, countActive_findGroup_le, sumTasks_findGroup_le, updateGroup_length, NoDupClosid_updateGroup, countActive_append, sumTasks_append, NoDupClosid_append, NoDupClosid_cat_closid, findGroup_gs, findGroup_gn, findFreeClosid_gs, findFreeClosid_gn, countActive_app_add, sumTasks_app_add, NoDupClosid_ap_id, NoDupClosid_updateGroup_id, countActive_findGroup_fle, sumTasks_findGroup_fle, cl, ca, c1, c2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepResctrl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findGroup, findFreeClosid, updateGroup, countActive, sumTasks, mkClosids, NoDupClosid, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_uniq, updateGroup_mem, updateGroup_same, updateGroup_other, updateGroup_memk, countActive_updateGroup, sumTasks_updateGroup, countActive_findGroup_le, sumTasks_findGroup_le, updateGroup_length, NoDupClosid_updateGroup, countActive_append, sumTasks_append, NoDupClosid_append, NoDupClosid_cat_closid, findGroup_gs, findGroup_gn, findFreeClosid_gs, findFreeClosid_gn, countActive_app_add, sumTasks_app_add, NoDupClosid_ap_id, NoDupClosid_updateGroup_id, countActive_findGroup_fle, sumTasks_findGroup_fle, cl, ca, c1, c2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepResctrl]) <;> (repeat' split) <;> first | rfl | grind [findGroup, findFreeClosid, updateGroup, countActive, sumTasks, mkClosids, NoDupClosid, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_uniq, updateGroup_mem, updateGroup_same, updateGroup_other, updateGroup_memk, countActive_updateGroup, sumTasks_updateGroup, countActive_findGroup_le, sumTasks_findGroup_le, updateGroup_length, NoDupClosid_updateGroup, countActive_append, sumTasks_append, NoDupClosid_append, NoDupClosid_cat_closid, findGroup_gs, findGroup_gn, findFreeClosid_gs, findFreeClosid_gn, countActive_app_add, sumTasks_app_add, NoDupClosid_ap_id, NoDupClosid_updateGroup_id, countActive_findGroup_fle, sumTasks_findGroup_fle, cl, ca, c1, c2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepResctrl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findGroup, findFreeClosid, updateGroup, countActive, sumTasks, mkClosids, NoDupClosid, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_uniq, updateGroup_mem, updateGroup_same, updateGroup_other, updateGroup_memk, countActive_updateGroup, sumTasks_updateGroup, countActive_findGroup_le, sumTasks_findGroup_le, updateGroup_length, NoDupClosid_updateGroup, countActive_append, sumTasks_append, NoDupClosid_append, NoDupClosid_cat_closid, findGroup_gs, findGroup_gn, findFreeClosid_gs, findFreeClosid_gn, countActive_app_add, sumTasks_app_add, NoDupClosid_ap_id, NoDupClosid_updateGroup_id, countActive_findGroup_fle, sumTasks_findGroup_fle, cl, ca, c1, c2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepResctrl]) <;> (repeat' split) <;> first | rfl | grind [findGroup, findFreeClosid, updateGroup, countActive, sumTasks, mkClosids, NoDupClosid, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_uniq, updateGroup_mem, updateGroup_same, updateGroup_other, updateGroup_memk, countActive_updateGroup, sumTasks_updateGroup, countActive_findGroup_le, sumTasks_findGroup_le, updateGroup_length, NoDupClosid_updateGroup, countActive_append, sumTasks_append, NoDupClosid_append, NoDupClosid_cat_closid, findGroup_gs, findGroup_gn, findFreeClosid_gs, findFreeClosid_gn, countActive_app_add, sumTasks_app_add, NoDupClosid_ap_id, NoDupClosid_updateGroup_id, countActive_findGroup_fle, sumTasks_findGroup_fle, cl, ca, c1, c2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepResctrl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findGroup, findFreeClosid, updateGroup, countActive, sumTasks, mkClosids, NoDupClosid, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_uniq, updateGroup_mem, updateGroup_same, updateGroup_other, updateGroup_memk, countActive_updateGroup, sumTasks_updateGroup, countActive_findGroup_le, sumTasks_findGroup_le, updateGroup_length, NoDupClosid_updateGroup, countActive_append, sumTasks_append, NoDupClosid_append, NoDupClosid_cat_closid, findGroup_gs, findGroup_gn, findFreeClosid_gs, findFreeClosid_gn, countActive_app_add, sumTasks_app_add, NoDupClosid_ap_id, NoDupClosid_updateGroup_id, countActive_findGroup_fle, sumTasks_findGroup_fle, cl, ca, c1, c2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepResctrl]) <;> (repeat' split) <;> first | rfl | grind [findGroup, findFreeClosid, updateGroup, countActive, sumTasks, mkClosids, NoDupClosid, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_uniq, updateGroup_mem, updateGroup_same, updateGroup_other, updateGroup_memk, countActive_updateGroup, sumTasks_updateGroup, countActive_findGroup_le, sumTasks_findGroup_le, updateGroup_length, NoDupClosid_updateGroup, countActive_append, sumTasks_append, NoDupClosid_append, NoDupClosid_cat_closid, findGroup_gs, findGroup_gn, findFreeClosid_gs, findFreeClosid_gn, countActive_app_add, sumTasks_app_add, NoDupClosid_ap_id, NoDupClosid_updateGroup_id, countActive_findGroup_fle, sumTasks_findGroup_fle, cl, ca, c1, c2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepResctrl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findGroup, findFreeClosid, updateGroup, countActive, sumTasks, mkClosids, NoDupClosid, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_uniq, updateGroup_mem, updateGroup_same, updateGroup_other, updateGroup_memk, countActive_updateGroup, sumTasks_updateGroup, countActive_findGroup_le, sumTasks_findGroup_le, updateGroup_length, NoDupClosid_updateGroup, countActive_append, sumTasks_append, NoDupClosid_append, NoDupClosid_cat_closid, findGroup_gs, findGroup_gn, findFreeClosid_gs, findFreeClosid_gn, countActive_app_add, sumTasks_app_add, NoDupClosid_ap_id, NoDupClosid_updateGroup_id, countActive_findGroup_fle, sumTasks_findGroup_fle, cl, ca, c1, c2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepResctrl]) <;> (repeat' split) <;> first | rfl | grind [findGroup, findFreeClosid, updateGroup, countActive, sumTasks, mkClosids, NoDupClosid, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_uniq, updateGroup_mem, updateGroup_same, updateGroup_other, updateGroup_memk, countActive_updateGroup, sumTasks_updateGroup, countActive_findGroup_le, sumTasks_findGroup_le, updateGroup_length, NoDupClosid_updateGroup, countActive_append, sumTasks_append, NoDupClosid_append, NoDupClosid_cat_closid, findGroup_gs, findGroup_gn, findFreeClosid_gs, findFreeClosid_gn, countActive_app_add, sumTasks_app_add, NoDupClosid_ap_id, NoDupClosid_updateGroup_id, countActive_findGroup_fle, sumTasks_findGroup_fle, cl, ca, c1, c2]))
  · rfl
  · rfl
  · rfl
  · (simp_all [findGroup, findFreeClosid, updateGroup, countActive, sumTasks, mkClosids, initResctrl, stepResctrl, runResctrl, NoDupClosid, ValidResctrl, resctrlWitnessTrace, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_uniq, updateGroup_mem, updateGroup_same, updateGroup_other, updateGroup_memk, countActive_updateGroup, sumTasks_updateGroup, countActive_findGroup_le, sumTasks_findGroup_le, updateGroup_length, NoDupClosid_updateGroup, countActive_append, sumTasks_append, NoDupClosid_append, NoDupClosid_cat_closid, findGroup_gs, findGroup_gn, findFreeClosid_gs, findFreeClosid_gn, countActive_app_add, sumTasks_app_add, NoDupClosid_ap_id, NoDupClosid_updateGroup_id, countActive_findGroup_fle, sumTasks_findGroup_fle, cl, ca, c1, c2]; done)
  · (simp_all [findGroup, findFreeClosid, updateGroup, countActive, sumTasks, mkClosids, initResctrl, stepResctrl, runResctrl, NoDupClosid, ValidResctrl, resctrlWitnessTrace, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_uniq, updateGroup_mem, updateGroup_same, updateGroup_other, updateGroup_memk, countActive_updateGroup, sumTasks_updateGroup, countActive_findGroup_le, sumTasks_findGroup_le, updateGroup_length, NoDupClosid_updateGroup, countActive_append, sumTasks_append, NoDupClosid_append, NoDupClosid_cat_closid, findGroup_gs, findGroup_gn, findFreeClosid_gs, findFreeClosid_gn, countActive_app_add, sumTasks_app_add, NoDupClosid_ap_id, NoDupClosid_updateGroup_id, countActive_findGroup_fle, sumTasks_findGroup_fle, cl, ca, c1, c2]; done)
  · (simp_all [findGroup, findFreeClosid, updateGroup, countActive, sumTasks, mkClosids, initResctrl, stepResctrl, runResctrl, NoDupClosid, ValidResctrl, resctrlWitnessTrace, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_uniq, updateGroup_mem, updateGroup_same, updateGroup_other, updateGroup_memk, countActive_updateGroup, sumTasks_updateGroup, countActive_findGroup_le, sumTasks_findGroup_le, updateGroup_length, NoDupClosid_updateGroup, countActive_append, sumTasks_append, NoDupClosid_append, NoDupClosid_cat_closid, findGroup_gs, findGroup_gn, findFreeClosid_gs, findFreeClosid_gn, countActive_app_add, sumTasks_app_add, NoDupClosid_ap_id, NoDupClosid_updateGroup_id, countActive_findGroup_fle, sumTasks_findGroup_fle, cl, ca, c1, c2]; done)
  · grind [ValidResctrl, stepResctrl, findGroup, findFreeClosid, updateGroup, countActive, sumTasks, mkClosids, NoDupClosid, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_uniq, updateGroup_mem, updateGroup_same, updateGroup_other, updateGroup_memk, countActive_updateGroup, sumTasks_updateGroup, countActive_findGroup_le, sumTasks_findGroup_le, updateGroup_length, NoDupClosid_updateGroup, countActive_append, sumTasks_append, NoDupClosid_append, NoDupClosid_cat_closid, findGroup_gs, findGroup_gn, findFreeClosid_gs, findFreeClosid_gn, countActive_app_add, sumTasks_app_add, NoDupClosid_ap_id, NoDupClosid_updateGroup_id, countActive_findGroup_fle, sumTasks_findGroup_fle, cl, ca, c1, c2]
  · grind [ValidResctrl, stepResctrl, findGroup, findFreeClosid, updateGroup, countActive, sumTasks, mkClosids, NoDupClosid, findGroup_mem, findGroup_none, findGroup_isNone, findGroup_uniq, updateGroup_mem, updateGroup_same, updateGroup_other, updateGroup_memk, countActive_updateGroup, sumTasks_updateGroup, countActive_findGroup_le, sumTasks_findGroup_le, updateGroup_length, NoDupClosid_updateGroup, countActive_append, sumTasks_append, NoDupClosid_append, NoDupClosid_cat_closid, findGroup_gs, findGroup_gn, findFreeClosid_gs, findFreeClosid_gn, countActive_app_add, sumTasks_app_add, NoDupClosid_ap_id, NoDupClosid_updateGroup_id, countActive_findGroup_fle, sumTasks_findGroup_fle, cl, ca, c1, c2]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
