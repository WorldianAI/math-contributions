/-
  AutoPrize (autoprize.org), problem linux-drivers-nvme-ana-multipath-failover-fsm
  Accepted 2026-12-31, proof id 59969, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findPath_mem (k : Nat) (l : List NvmePath) (e : NvmePath) (h : findPath k l = some e) : e ∈ l ∧ e.pathId = k := by
  induction l <;> first | grind [findPath] | grind (splits := 20) [findPath, Option.isSome]
theorem findPath_none (k : Nat) (l : List NvmePath) (h : findPath k l = none) : ∀ e ∈ l, e.pathId ≠ k := by
  induction l <;> first | grind [findPath] | grind (splits := 20) [findPath, Option.isSome]
theorem findPath_isNone (k : Nat) (l : List NvmePath) (h : (findPath k l).isSome = false) : findPath k l = none := by
  induction l <;> first | grind [findPath, Option.isSome] | grind (splits := 20) [findPath, Option.isSome, Option.isSome]
theorem findPath_uniq (l : List NvmePath) (e : NvmePath) (hn : NoDupPathId l) (h : e ∈ l) : findPath e.pathId l = some e := by
  induction l <;> first | grind [findPath, NoDupPathId] | grind (splits := 20) [findPath, NoDupPathId, Option.isSome]
theorem updatePath_mem (k : Nat) (fn : NvmePath → NvmePath) (l : List NvmePath) (x : NvmePath) (h : x ∈ updatePath k fn l) : x ∈ l ∨ ∃ e, findPath k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findPath, updatePath] | grind (splits := 20) [findPath, updatePath, Option.isSome]
theorem updatePath_same (k : Nat) (fn : NvmePath → NvmePath) (l : List NvmePath) (hf : ∀ e, (fn e).pathId = e.pathId) : findPath k (updatePath k fn l) = (findPath k l).map fn := by
  induction l <;> first | grind [findPath, updatePath] | grind (splits := 20) [findPath, updatePath, Option.isSome]
theorem updatePath_other (k j : Nat) (fn : NvmePath → NvmePath) (l : List NvmePath) (hf : ∀ e, (fn e).pathId = e.pathId) (h : j ≠ k) : findPath j (updatePath k fn l) = findPath j l := by
  induction l <;> first | grind [findPath, updatePath] | grind (splits := 20) [findPath, updatePath, Option.isSome]
theorem updatePath_memk (k : Nat) (fn : NvmePath → NvmePath) (l : List NvmePath) (x : NvmePath) (hf : ∀ e, (fn e).pathId = e.pathId) (hn : NoDupPathId l) (h : x ∈ updatePath k fn l) : (x ∈ l ∧ x.pathId ≠ k) ∨ ∃ e, findPath k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findPath, updatePath, NoDupPathId, updatePath_mem, findPath_mem] | grind (splits := 20) [findPath, updatePath, NoDupPathId, updatePath_mem, findPath_mem, Option.isSome]
theorem sumInflight_updatePath (k : Nat) (fn : NvmePath → NvmePath) (l : List NvmePath) (e : NvmePath) (h : findPath k l = some e) : sumInflight (updatePath k fn l) + (e.inflight) = sumInflight l + ((fn e).inflight) := by
  induction l <;> first | grind [findPath, updatePath, sumInflight] | grind (splits := 20) [findPath, updatePath, sumInflight, Option.isSome]
theorem sumInflight_findPath_le (k : Nat) (l : List NvmePath) (e : NvmePath) (h : findPath k l = some e) : (e.inflight) ≤ sumInflight l := by
  induction l <;> first | grind [findPath, sumInflight] | grind (splits := 20) [findPath, sumInflight, Option.isSome]
theorem updatePath_length (k : Nat) (fn : NvmePath → NvmePath) (l : List NvmePath) : (updatePath k fn l).length = l.length := by
  induction l <;> first | grind [updatePath] | grind (splits := 20) [updatePath, Option.isSome]
theorem NoDupPathId_updatePath (k : Nat) (fn : NvmePath → NvmePath) (l : List NvmePath) (hf : ∀ e, (fn e).pathId = e.pathId) (h : NoDupPathId l) : NoDupPathId (updatePath k fn l) := by
  induction l <;> first | grind [updatePath, NoDupPathId, findPath_mem, updatePath_mem] | grind (splits := 20) [updatePath, NoDupPathId, findPath_mem, updatePath_mem, Option.isSome]
theorem sumInflight_append (l m : List NvmePath) : sumInflight (l ++ m) = sumInflight l + sumInflight m := by
  induction l <;> first | grind [sumInflight] | grind (splits := 20) [sumInflight, Option.isSome]
theorem NoDupPathId_append (l : List NvmePath) (a : NvmePath) (h : NoDupPathId l) (h2 : ∀ x ∈ l, x.pathId ≠ a.pathId) : NoDupPathId (l ++ [a]) := by
  induction l <;> first | grind [NoDupPathId] | grind (splits := 20) [NoDupPathId, Option.isSome]
theorem NoDupPathId_cat_pathId (l m : List NvmePath) : NoDupPathId (l ++ m) ↔ NoDupPathId l ∧ NoDupPathId m ∧ ∀ x ∈ l, ∀ y ∈ m, x.pathId ≠ y.pathId := by
  induction l <;> first | grind [NoDupPathId] | grind (splits := 20) [NoDupPathId, Option.isSome]
theorem findPath_gs (pid : Nat) (l : List NvmePath) (x : NvmePath) (h : findPath pid l = some x) : x ∈ l ∧ (x.pathId == pid) := by
  induction l <;> first | grind [findPath] | grind (splits := 20) [findPath, Option.isSome]
theorem findPath_gn (pid : Nat) (l : List NvmePath) (h : findPath pid l = none) : ∀ x ∈ l, ¬(x.pathId == pid) := by
  induction l <;> first | grind [findPath] | grind (splits := 20) [findPath, Option.isSome]
theorem findLiveByAna_gs (st : AnaState) (l : List NvmePath) (x : NvmePath) (h : findLiveByAna st l = some x) : x ∈ l ∧ (x.ctrlLive && x.anaState == st) := by
  induction l <;> first | grind [findLiveByAna] | grind (splits := 20) [findLiveByAna, Option.isSome]
theorem findLiveByAna_gn (st : AnaState) (l : List NvmePath) (h : findLiveByAna st l = none) : ∀ x ∈ l, ¬(x.ctrlLive && x.anaState == st) := by
  induction l <;> first | grind [findLiveByAna] | grind (splits := 20) [findLiveByAna, Option.isSome]
theorem sumInflight_app_add  (l m : List NvmePath) : sumInflight  (l ++ m) = sumInflight  l + sumInflight  m := by
  induction l <;> first | grind [sumInflight] | grind (splits := 20) [sumInflight, Option.isSome]
theorem NoDupPathId_n_hh (l : List NvmePath) : (NoDupPathId l) ↔ (l.map (·.pathId)).Nodup := by
  induction l with
  | nil => simp [NoDupPathId]
  | cons a0 t ih => simp only [NoDupPathId, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupPathId_ap_id (a : NvmePath) (l : List NvmePath) (h : NoDupPathId l) (h2 : ∀ x ∈ l, x.pathId ≠ a.pathId) : NoDupPathId (l ++ [a]) := by
  rw [NoDupPathId_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updatePath_pathId_s_hh (pid : Nat) (f : NvmePath → NvmePath) (l : List NvmePath) (hf_f : ∀ x, (f x).pathId = x.pathId) : ((updatePath pid f l).map (·.pathId)).Sublist (l.map (·.pathId)) := by
  induction l with
  | nil => simp [updatePath]
  | cons a0 t ih =>
    simp only [updatePath, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupPathId_updatePath_id (pid : Nat) (f : NvmePath → NvmePath) (l : List NvmePath) (hf_f : ∀ x, (f x).pathId = x.pathId) (h : NoDupPathId l) : NoDupPathId (updatePath pid f l) := by
  rw [NoDupPathId_n_hh] at h ⊢; exact h.sublist (updatePath_pathId_s_hh pid f l hf_f)
theorem sumInflight_findPath_fle  (k0 : Nat) (l0 : List NvmePath) (e0 : NvmePath) (h : findPath k0 l0 = some e0) : e0.inflight ≤ sumInflight l0 := by
  induction l0 with
  | nil => simp [findPath] at h
  | cons a0 t0 ih =>
    simp only [findPath] at h; split at h
    · cases h; simp only [sumInflight]; omega
    · have := ih h; simp only [sumInflight]; omega
--auto
theorem mkz : ∀ n, (∀ c ∈ mkNvmePaths n, c.pathId < n ∧ c.inflight = 0) ∧ NoDupPathId (mkNvmePaths n) ∧ (mkNvmePaths n).length = n := by
  have ap : ∀ (l : List NvmePath) (a : NvmePath), (∀ x ∈ l, x.pathId ≠ a.pathId) → NoDupPathId l → NoDupPathId (l ++ [a]) := by
    intro l a; induction l with
    | nil => intro _ _; exact ⟨by simp, trivial⟩
    | cons b t ih => intro h1 h2; refine ⟨fun x hx => ?_, ih (fun x hx => h1 x (by simp [hx])) h2.2⟩
                     rcases List.mem_append.1 hx with g | g
                     · exact h2.1 x g
                     · simp at g; rw [g]; exact h1 b (by simp)
  intro n; induction n with
  | zero => exact ⟨by simp [mkNvmePaths], trivial, rfl⟩
  | succ n ih => refine ⟨fun c hc => ?_, ap _ _ (fun x hx => Nat.ne_of_lt (ih.1 x hx).1) ih.2.1, by simp [mkNvmePaths, ih.2.2]⟩
                 rcases List.mem_append.1 hc with g | g
                 · have := ih.1 c g; exact ⟨by omega, this.2⟩
                 · simp only [List.mem_singleton] at g; rw [g]; exact ⟨by simp, rfl⟩
--nohint mkz

theorem siz (l : List NvmePath) (h : ∀ e ∈ l, e.inflight = 0) : sumInflight l = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [sumInflight]; have := h a (by simp); have := ih (fun e he => h e (by simp [he])); omega
theorem iz (n : Nat) : ValidNvmeMpath (initNvmeMpath n) := by
  obtain ⟨p, q, r⟩ := mkz (if n == 0 then 1 else n)
  refine ⟨?_, q, (siz _ (fun e he => (p e he).2)).symm, rfl⟩
  show 0 < (mkNvmePaths _).length; rw [r]; split <;> simp_all; omega
theorem flz (st : AnaState) (l : List NvmePath) : (∀ p, findLiveByAna st l = some p → p.anaState = st) ∧ (findLiveByAna st l = none → ∀ x ∈ l, x.ctrlLive = true → x.anaState ≠ st) := by
  induction l with
  | nil => simp [findLiveByAna]
  | cons a t ih => simp only [findLiveByAna]; split
                   · rename_i c; simp at c; exact ⟨fun p h => by cases h; exact c.2, by simp⟩
                   · rename_i c; refine ⟨ih.1, fun h x hx => ?_⟩; rcases List.mem_cons.1 hx with g | g
                     · subst g; simp at c; exact c
                     · exact ih.2 h x g
--nohint siz
--nohint iz
--nohint flz

theorem step_ok (s : NvmeMpathState) (op : NvmeMpathOp) (h : ValidNvmeMpath s) : ValidNvmeMpath (stepNvmeMpath s op) := by
  simp only [ValidNvmeMpath] at h
  cases op <;> (try simp only [stepNvmeMpath]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidNvmeMpath]); (repeat' apply And.intro) <;> first | omega | grind [ValidNvmeMpath, findPath, updatePath, findLiveByAna, nvmeFindPath, sumInflight, mkNvmePaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findLiveByAna_gs, findLiveByAna_gn, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle] | ((try have q0 := sumInflight_findPath_fle (h := by assumption) ..); first | omega | grind [ValidNvmeMpath, findPath, updatePath, findLiveByAna, nvmeFindPath, sumInflight, mkNvmePaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findLiveByAna_gs, findLiveByAna_gn, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle]) | grind (splits := 20) [ValidNvmeMpath, Option.isSome, findPath, updatePath, findLiveByAna, nvmeFindPath, sumInflight, mkNvmePaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findLiveByAna_gs, findLiveByAna_gn, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle, cases AnaState] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidNvmeMpath, findPath, updatePath, findLiveByAna, nvmeFindPath, sumInflight, mkNvmePaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findLiveByAna_gs, findLiveByAna_gn, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle, cases AnaState]) | ((skip) <;> grind [ValidNvmeMpath, Option.isSome, findPath, updatePath, findLiveByAna, nvmeFindPath, sumInflight, mkNvmePaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findLiveByAna_gs, findLiveByAna_gn, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle, cases AnaState]) | (simp_all [Option.isSome]; grind [findPath, updatePath, findLiveByAna, nvmeFindPath, sumInflight, mkNvmePaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findLiveByAna_gs, findLiveByAna_gn, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle]) | grind (splits := 25) (ematch := 10) [ValidNvmeMpath, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findPath, updatePath, findLiveByAna, nvmeFindPath, sumInflight, mkNvmePaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findLiveByAna_gs, findLiveByAna_gn, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle, cases AnaState]))
theorem run_ok (ops : List NvmeMpathOp) : ∀ s, ValidNvmeMpath s → ValidNvmeMpath (runNvmeMpath s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

theorem rz (ops : List NvmeMpathOp) : ∀ s : NvmeMpathState, ValidNvmeMpath s → ValidNvmeMpath (runNvmeMpath s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons o r ih => intro s h; exact ih _ (step_ok s o h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i n ops
    exact rz ops _ (iz n)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNvmeMpath]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPath, updatePath, findLiveByAna, nvmeFindPath, sumInflight, mkNvmePaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findLiveByAna_gs, findLiveByAna_gn, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNvmeMpath]) <;> (repeat' split) <;> first | rfl | grind [findPath, updatePath, findLiveByAna, nvmeFindPath, sumInflight, mkNvmePaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findLiveByAna_gs, findLiveByAna_gn, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNvmeMpath]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPath, updatePath, findLiveByAna, nvmeFindPath, sumInflight, mkNvmePaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findLiveByAna_gs, findLiveByAna_gn, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNvmeMpath]) <;> (repeat' split) <;> first | rfl | grind [findPath, updatePath, findLiveByAna, nvmeFindPath, sumInflight, mkNvmePaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findLiveByAna_gs, findLiveByAna_gn, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle]))
  · (simp_all [findPath, updatePath, findLiveByAna, nvmeFindPath, sumInflight, mkNvmePaths, initNvmeMpath, stepNvmeMpath, runNvmeMpath, NoDupPathId, ValidNvmeMpath, nvmeWitnessTrace, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findLiveByAna_gs, findLiveByAna_gn, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle]; done)
  · (simp_all [findPath, updatePath, findLiveByAna, nvmeFindPath, sumInflight, mkNvmePaths, initNvmeMpath, stepNvmeMpath, runNvmeMpath, NoDupPathId, ValidNvmeMpath, nvmeWitnessTrace, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findLiveByAna_gs, findLiveByAna_gn, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle]; done)
  · (simp_all [findPath, updatePath, findLiveByAna, nvmeFindPath, sumInflight, mkNvmePaths, initNvmeMpath, stepNvmeMpath, runNvmeMpath, NoDupPathId, ValidNvmeMpath, nvmeWitnessTrace, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findLiveByAna_gs, findLiveByAna_gn, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle]; done)
  · grind [ValidNvmeMpath, stepNvmeMpath, findPath, updatePath, findLiveByAna, nvmeFindPath, sumInflight, mkNvmePaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findLiveByAna_gs, findLiveByAna_gn, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle]
  · grind [ValidNvmeMpath, stepNvmeMpath, findPath, updatePath, findLiveByAna, nvmeFindPath, sumInflight, mkNvmePaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findLiveByAna_gs, findLiveByAna_gn, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle]
  · rename_i l p h
    simp only [nvmeFindPath] at h; split at h
    · rename_i e; cases h; exact Or.inl ((flz _ _).1 _ e)
    · exact Or.inr ((flz _ _).1 _ h)
  · rename_i l p h h1 q h2 h3 h4
    simp only [nvmeFindPath] at h; split at h
    · rename_i e; cases h; rw [(flz _ _).1 _ e] at h1; cases h1
    · rename_i e; exact (flz _ _).2 e q h2 h3 h4
  · grind [ValidNvmeMpath, stepNvmeMpath, findPath, updatePath, findLiveByAna, nvmeFindPath, sumInflight, mkNvmePaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findLiveByAna_gs, findLiveByAna_gn, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle]
  · grind [ValidNvmeMpath, stepNvmeMpath, findPath, updatePath, findLiveByAna, nvmeFindPath, sumInflight, mkNvmePaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findLiveByAna_gs, findLiveByAna_gn, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle]
  · grind [ValidNvmeMpath, stepNvmeMpath, findPath, updatePath, findLiveByAna, nvmeFindPath, sumInflight, mkNvmePaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findLiveByAna_gs, findLiveByAna_gn, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
