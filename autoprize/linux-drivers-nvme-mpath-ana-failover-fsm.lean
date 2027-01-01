/-
  AutoPrize (autoprize.org), problem linux-drivers-nvme-mpath-ana-failover-fsm
  Accepted 2026-12-31, proof id 59752, first solver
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
theorem findOptPath_gs  (l : List NvmePath) (x : NvmePath) (h : findOptPath  l = some x) : x ∈ l ∧ (x.live && x.ana == .optimized) := by
  induction l <;> first | grind [findOptPath] | grind (splits := 20) [findOptPath, Option.isSome]
theorem findOptPath_gn  (l : List NvmePath) (h : findOptPath  l = none) : ∀ x ∈ l, ¬(x.live && x.ana == .optimized) := by
  induction l <;> first | grind [findOptPath] | grind (splits := 20) [findOptPath, Option.isSome]
theorem findNonOptPath_gs  (l : List NvmePath) (x : NvmePath) (h : findNonOptPath  l = some x) : x ∈ l ∧ (x.live && x.ana == .nonOptimized) := by
  induction l <;> first | grind [findNonOptPath] | grind (splits := 20) [findNonOptPath, Option.isSome]
theorem findNonOptPath_gn  (l : List NvmePath) (h : findNonOptPath  l = none) : ∀ x ∈ l, ¬(x.live && x.ana == .nonOptimized) := by
  induction l <;> first | grind [findNonOptPath] | grind (splits := 20) [findNonOptPath, Option.isSome]
theorem hasRecoverablePath_gx  (l : List NvmePath) : hasRecoverablePath  l = true ↔ ∃ x ∈ l, ((x.ana != .persistentLoss)) := by
  induction l <;> first | grind [hasRecoverablePath] | grind (splits := 20) [hasRecoverablePath, Option.isSome]
theorem hasRecoverablePath_app_or  (l m : List NvmePath) : hasRecoverablePath  (l ++ m) = (hasRecoverablePath  l || hasRecoverablePath  m) := by
  induction l <;> first | grind [hasRecoverablePath] | grind (splits := 20) [hasRecoverablePath, Option.isSome]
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
--w100

theorem step_ok (s : NvmeMpathState) (op : NvmeMpathOp) (h : ValidNvmeMpath s) : ValidNvmeMpath (stepNvmeMpath s op) := by
  simp only [ValidNvmeMpath] at h
  cases op <;> (try simp only [stepNvmeMpath]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidNvmeMpath]); (repeat' apply And.intro) <;> first | omega | grind [ValidNvmeMpath, findPath, findOptPath, findNonOptPath, selectBestPath, hasRecoverablePath, updatePath, sumInflight, mkPaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findOptPath_gs, findOptPath_gn, findNonOptPath_gs, findNonOptPath_gn, hasRecoverablePath_gx, hasRecoverablePath_app_or, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle] | ((try have q0 := sumInflight_findPath_fle (h := by assumption) ..); first | omega | grind [ValidNvmeMpath, findPath, findOptPath, findNonOptPath, selectBestPath, hasRecoverablePath, updatePath, sumInflight, mkPaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findOptPath_gs, findOptPath_gn, findNonOptPath_gs, findNonOptPath_gn, hasRecoverablePath_gx, hasRecoverablePath_app_or, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle]) | grind (splits := 20) [ValidNvmeMpath, Option.isSome, findPath, findOptPath, findNonOptPath, selectBestPath, hasRecoverablePath, updatePath, sumInflight, mkPaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findOptPath_gs, findOptPath_gn, findNonOptPath_gs, findNonOptPath_gn, hasRecoverablePath_gx, hasRecoverablePath_app_or, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle, cases AnaState] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidNvmeMpath, findPath, findOptPath, findNonOptPath, selectBestPath, hasRecoverablePath, updatePath, sumInflight, mkPaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findOptPath_gs, findOptPath_gn, findNonOptPath_gs, findNonOptPath_gn, hasRecoverablePath_gx, hasRecoverablePath_app_or, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle, cases AnaState]) | ((skip) <;> grind [ValidNvmeMpath, Option.isSome, findPath, findOptPath, findNonOptPath, selectBestPath, hasRecoverablePath, updatePath, sumInflight, mkPaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findOptPath_gs, findOptPath_gn, findNonOptPath_gs, findNonOptPath_gn, hasRecoverablePath_gx, hasRecoverablePath_app_or, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle, cases AnaState]) | (simp_all [Option.isSome]; grind [findPath, findOptPath, findNonOptPath, selectBestPath, hasRecoverablePath, updatePath, sumInflight, mkPaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findOptPath_gs, findOptPath_gn, findNonOptPath_gs, findNonOptPath_gn, hasRecoverablePath_gx, hasRecoverablePath_app_or, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle]) | grind (splits := 25) (ematch := 10) [ValidNvmeMpath, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findPath, findOptPath, findNonOptPath, selectBestPath, hasRecoverablePath, updatePath, sumInflight, mkPaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findOptPath_gs, findOptPath_gn, findNonOptPath_gs, findNonOptPath_gn, hasRecoverablePath_gx, hasRecoverablePath_app_or, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle, cases AnaState]))
theorem run_ok (ops : List NvmeMpathOp) : ∀ s, ValidNvmeMpath s → ValidNvmeMpath (runNvmeMpath s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)


def VK (f e : NvmePath) : Prop := e.ana = AnaState.persistentLoss ∧ e.live = false ∧ f = f
theorem vmem (i : Nat) (l : List NvmePath) (e : NvmePath) (h : findPath i l = some e) : e ∈ l ∧ e.pathId = i := by
  induction l with
  | nil => simp [findPath] at h
  | cons a t ih => simp only [findPath] at h; split at h
                   · rename_i c; simp at c; cases h; exact ⟨by simp, c⟩
                   · have := ih h; exact ⟨by simp [this.1], this.2⟩
theorem vapp (i : Nat) (l m : List NvmePath) (e : NvmePath) (h : findPath i l = some e) : findPath i (l ++ m) = some e := by
  induction l with
  | nil => simp [findPath] at h
  | cons a t ih => simp only [findPath] at h; simp only [List.cons_append, findPath]; split at h
                   · rename_i c; rw [if_pos c]; exact h
                   · rename_i c; rw [if_neg c]; exact ih h
theorem vup (i j : Nat) (g : NvmePath → NvmePath) (hg : ∀ x, (g x).pathId = x.pathId) (l : List NvmePath) (f e : NvmePath) (h : findPath i l = some e) (hk : VK f e) (hc : i = j → VK f (g e)) : ∃ e', findPath i (updatePath j g l) = some e' ∧ VK f e' := by
  induction l with
  | nil => simp [findPath] at h
  | cons a t ih =>
    simp only [findPath] at h; simp only [updatePath]; split at h
    · rename_i c; cases h; split
      · rename_i d; simp at c d; exact ⟨g e, by simp [findPath, hg, c], hc (by omega)⟩
      · exact ⟨e, by simp only [findPath]; rw [if_pos c], hk⟩
    · rename_i c; split
      · refine ⟨e, ?_, hk⟩; simp only [findPath, hg]; rw [if_neg c]; exact h
      · simp only [findPath]; rw [if_neg c]; exact ih h
theorem vst (s : NvmeMpathState) (op : NvmeMpathOp) (hv : ValidNvmeMpath s) (k : Nat) (f : NvmePath) (h : ∃ e, findPath k s.paths = some e ∧ VK f e) : ∃ e, findPath k (stepNvmeMpath s op).paths = some e ∧ VK f e := by
  have h0 := h; obtain ⟨e, h, hk⟩ := h; have hm := vmem _ _ _ h
  cases op <;> simp only [stepNvmeMpath] <;> (repeat' split) <;> first
    | exact h0
    | (refine vup _ _ _ ?_ _ _ _ h hk ?_
       · intro x; rfl
       · intro q; first | exact hk | exact ⟨hk.1, hk.2.1, rfl⟩ | (have hz := hk.1; grind [VK]))
    | exact ⟨e, vapp _ _ _ _ h, hk⟩
    | (refine ⟨e, ?_, hk⟩; simp only [findPath]; split
       · rename_i c; simp at c; first | grind | (have := hv.2.1 e hm.1; omega)
       · exact h)
theorem vrn (ops : List NvmeMpathOp) (k : Nat) (f : NvmePath) : ∀ s, ValidNvmeMpath s → (∃ e, findPath k s.paths = some e ∧ VK f e) → ∃ e, findPath k (runNvmeMpath s ops).paths = some e ∧ VK f e := by
  induction ops with
  | nil => intro s _ h; exact h
  | cons o t ih => intro s hv h; exact ih _ (step_ok _ _ hv) (vst _ _ hv _ _ h)
--nohint vup
--nohint vst
--nohint vrn
--nohint vapp
--nohint vmem

theorem ndp (l : List NvmePath) (x : NvmePath) (h : NoDupPathId l) (hx : ∀ y ∈ l, y.pathId ≠ x.pathId) : NoDupPathId (l ++ [x]) := by
  induction l with
  | nil => exact ⟨by simp, trivial⟩
  | cons a t ih => refine ⟨fun y hy => ?_, ih h.2 (fun y hy => hx y (by simp [hy]))⟩; rcases List.mem_append.1 hy with q | q
                   · exact h.1 y q
                   · simp at q; subst q; exact hx a (by simp)
theorem sap (l : List NvmePath) (x : NvmePath) : sumInflight (l ++ [x]) = sumInflight l + x.inflight := by
  induction l with
  | nil => simp [sumInflight]
  | cons a t ih => simp only [List.cons_append, sumInflight, ih]; omega
theorem mkp (n : Nat) : (mkPaths n).length = n ∧ NoDupPathId (mkPaths n) ∧ sumInflight (mkPaths n) = 0 ∧ ∀ p ∈ mkPaths n, p.pathId < n ∧ p.ana ≠ AnaState.persistentLoss := by
  induction n with
  | zero => exact ⟨rfl, trivial, rfl, by simp [mkPaths]⟩
  | succ n ih =>
    obtain ⟨a, b, c, d⟩ := ih; simp only [mkPaths]
    refine ⟨by simp [a], ndp _ _ b (fun y hy => by have := (d y hy).1; simp only [ne_eq]; omega), by rw [sap, c]; rfl, fun p hp => ?_⟩
    rcases List.mem_append.1 hp with q | q
    · have := d p q; exact ⟨by omega, this.2⟩
    · simp at q; subst q; refine ⟨by simp, ?_⟩; dsimp only; split <;> simp
theorem inv (n : Nat) : ValidNvmeMpath (initNvmeMpath n) := by
  have q := mkp (if n == 0 then 1 else n)
  refine ⟨?_, q.2.1, fun p hp h => absurd h (q.2.2.2 p hp).2, ?_⟩
  · show 0 < (mkPaths (if n == 0 then 1 else n)).length
    rw [q.1]; split <;> simp_all <;> omega
  · show 0 = 0 + 0 + sumInflight (mkPaths (if n == 0 then 1 else n)) + 0
    rw [q.2.2.1]
--nohint ndp
--nohint sap
--nohint mkp
--nohint inv

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i n ops
    exact run_ok ops _ (inv n)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNvmeMpath]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPath, findOptPath, findNonOptPath, selectBestPath, hasRecoverablePath, updatePath, sumInflight, mkPaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findOptPath_gs, findOptPath_gn, findNonOptPath_gs, findNonOptPath_gn, hasRecoverablePath_gx, hasRecoverablePath_app_or, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNvmeMpath]) <;> (repeat' split) <;> first | rfl | grind [findPath, findOptPath, findNonOptPath, selectBestPath, hasRecoverablePath, updatePath, sumInflight, mkPaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findOptPath_gs, findOptPath_gn, findNonOptPath_gs, findNonOptPath_gn, hasRecoverablePath_gx, hasRecoverablePath_app_or, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNvmeMpath]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPath, findOptPath, findNonOptPath, selectBestPath, hasRecoverablePath, updatePath, sumInflight, mkPaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findOptPath_gs, findOptPath_gn, findNonOptPath_gs, findNonOptPath_gn, hasRecoverablePath_gx, hasRecoverablePath_app_or, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNvmeMpath]) <;> (repeat' split) <;> first | rfl | grind [findPath, findOptPath, findNonOptPath, selectBestPath, hasRecoverablePath, updatePath, sumInflight, mkPaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findOptPath_gs, findOptPath_gn, findNonOptPath_gs, findNonOptPath_gn, hasRecoverablePath_gx, hasRecoverablePath_app_or, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNvmeMpath]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPath, findOptPath, findNonOptPath, selectBestPath, hasRecoverablePath, updatePath, sumInflight, mkPaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findOptPath_gs, findOptPath_gn, findNonOptPath_gs, findNonOptPath_gn, hasRecoverablePath_gx, hasRecoverablePath_app_or, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNvmeMpath]) <;> (repeat' split) <;> first | rfl | grind [findPath, findOptPath, findNonOptPath, selectBestPath, hasRecoverablePath, updatePath, sumInflight, mkPaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findOptPath_gs, findOptPath_gn, findNonOptPath_gs, findNonOptPath_gn, hasRecoverablePath_gx, hasRecoverablePath_app_or, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNvmeMpath]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPath, findOptPath, findNonOptPath, selectBestPath, hasRecoverablePath, updatePath, sumInflight, mkPaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findOptPath_gs, findOptPath_gn, findNonOptPath_gs, findNonOptPath_gn, hasRecoverablePath_gx, hasRecoverablePath_app_or, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNvmeMpath]) <;> (repeat' split) <;> first | rfl | grind [findPath, findOptPath, findNonOptPath, selectBestPath, hasRecoverablePath, updatePath, sumInflight, mkPaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findOptPath_gs, findOptPath_gn, findNonOptPath_gs, findNonOptPath_gn, hasRecoverablePath_gx, hasRecoverablePath_app_or, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNvmeMpath]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPath, findOptPath, findNonOptPath, selectBestPath, hasRecoverablePath, updatePath, sumInflight, mkPaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findOptPath_gs, findOptPath_gn, findNonOptPath_gs, findNonOptPath_gn, hasRecoverablePath_gx, hasRecoverablePath_app_or, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNvmeMpath]) <;> (repeat' split) <;> first | rfl | grind [findPath, findOptPath, findNonOptPath, selectBestPath, hasRecoverablePath, updatePath, sumInflight, mkPaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findOptPath_gs, findOptPath_gn, findNonOptPath_gs, findNonOptPath_gn, hasRecoverablePath_gx, hasRecoverablePath_app_or, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNvmeMpath]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPath, findOptPath, findNonOptPath, selectBestPath, hasRecoverablePath, updatePath, sumInflight, mkPaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findOptPath_gs, findOptPath_gn, findNonOptPath_gs, findNonOptPath_gn, hasRecoverablePath_gx, hasRecoverablePath_app_or, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNvmeMpath]) <;> (repeat' split) <;> first | rfl | grind [findPath, findOptPath, findNonOptPath, selectBestPath, hasRecoverablePath, updatePath, sumInflight, mkPaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findOptPath_gs, findOptPath_gn, findNonOptPath_gs, findNonOptPath_gn, hasRecoverablePath_gx, hasRecoverablePath_app_or, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle]))
  · (simp_all [findPath, findOptPath, findNonOptPath, selectBestPath, hasRecoverablePath, updatePath, sumInflight, mkPaths, initNvmeMpath, stepNvmeMpath, runNvmeMpath, NoDupPathId, ValidNvmeMpath, nvmeWitnessTrace, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findOptPath_gs, findOptPath_gn, findNonOptPath_gs, findNonOptPath_gn, hasRecoverablePath_gx, hasRecoverablePath_app_or, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle]; done)
  · (simp_all [findPath, findOptPath, findNonOptPath, selectBestPath, hasRecoverablePath, updatePath, sumInflight, mkPaths, initNvmeMpath, stepNvmeMpath, runNvmeMpath, NoDupPathId, ValidNvmeMpath, nvmeWitnessTrace, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findOptPath_gs, findOptPath_gn, findNonOptPath_gs, findNonOptPath_gn, hasRecoverablePath_gx, hasRecoverablePath_app_or, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle]; done)
  · (simp_all [findPath, findOptPath, findNonOptPath, selectBestPath, hasRecoverablePath, updatePath, sumInflight, mkPaths, initNvmeMpath, stepNvmeMpath, runNvmeMpath, NoDupPathId, ValidNvmeMpath, nvmeWitnessTrace, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findOptPath_gs, findOptPath_gn, findNonOptPath_gs, findNonOptPath_gn, hasRecoverablePath_gx, hasRecoverablePath_app_or, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle]; done)
  · grind [ValidNvmeMpath, stepNvmeMpath, findPath, findOptPath, findNonOptPath, selectBestPath, hasRecoverablePath, updatePath, sumInflight, mkPaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findOptPath_gs, findOptPath_gn, findNonOptPath_gs, findNonOptPath_gn, hasRecoverablePath_gx, hasRecoverablePath_app_or, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle]
  · grind [ValidNvmeMpath, stepNvmeMpath, findPath, findOptPath, findNonOptPath, selectBestPath, hasRecoverablePath, updatePath, sumInflight, mkPaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findOptPath_gs, findOptPath_gn, findNonOptPath_gs, findNonOptPath_gn, hasRecoverablePath_gx, hasRecoverablePath_app_or, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle]
  · grind [ValidNvmeMpath, stepNvmeMpath, findPath, findOptPath, findNonOptPath, selectBestPath, hasRecoverablePath, updatePath, sumInflight, mkPaths, NoDupPathId, findPath_mem, findPath_none, findPath_isNone, findPath_uniq, updatePath_mem, updatePath_same, updatePath_other, updatePath_memk, sumInflight_updatePath, sumInflight_findPath_le, updatePath_length, NoDupPathId_updatePath, sumInflight_append, NoDupPathId_append, NoDupPathId_cat_pathId, findPath_gs, findPath_gn, findOptPath_gs, findOptPath_gn, findNonOptPath_gs, findNonOptPath_gn, hasRecoverablePath_gx, hasRecoverablePath_app_or, sumInflight_app_add, NoDupPathId_ap_id, NoDupPathId_updatePath_id, sumInflight_findPath_fle]
  · rename_i s ops k f hv h h1
    obtain ⟨e, p, q, r, _⟩ := vrn ops k f s hv ⟨f, h, h1, hv.2.2.1 f (vmem _ _ _ h).1 h1, rfl⟩
    exact ⟨e, p, q, r⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
