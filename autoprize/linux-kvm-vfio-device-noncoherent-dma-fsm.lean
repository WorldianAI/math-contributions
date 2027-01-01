/-
  AutoPrize (autoprize.org), problem linux-kvm-vfio-device-noncoherent-dma-fsm
  Accepted 2026-12-31, proof id 59811, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findDev_mem (k : Nat) (l : List VfioDev) (e : VfioDev) (h : findDev k l = some e) : e ∈ l ∧ e.devId = k := by
  induction l <;> first | grind [findDev] | grind (splits := 20) [findDev, Option.isSome]
theorem findDev_none (k : Nat) (l : List VfioDev) (h : findDev k l = none) : ∀ e ∈ l, e.devId ≠ k := by
  induction l <;> first | grind [findDev] | grind (splits := 20) [findDev, Option.isSome]
theorem findDev_isNone (k : Nat) (l : List VfioDev) (h : (findDev k l).isSome = false) : findDev k l = none := by
  induction l <;> first | grind [findDev, Option.isSome] | grind (splits := 20) [findDev, Option.isSome, Option.isSome]
theorem countNonCoherent_findDev_le (k : Nat) (l : List VfioDev) (e : VfioDev) (h : findDev k l = some e) : ((if e.coherent then 0 else 1)) ≤ countNonCoherent l := by
  induction l <;> first | grind [findDev, countNonCoherent] | grind (splits := 20) [findDev, countNonCoherent, Option.isSome]
theorem AllPosDevIds_findDev (k : Nat) (l : List VfioDev) (e : VfioDev) (hl : AllPosDevIds l) (h : findDev k l = some e) : 0 < e.devId := by
  induction l <;> first | grind [findDev, AllPosDevIds] | grind (splits := 20) [findDev, AllPosDevIds, Option.isSome]
theorem countNonCoherent_removeDev (k : Nat) (l : List VfioDev) (e : VfioDev) (h : findDev k l = some e) : countNonCoherent (removeDev k l) + ((if e.coherent then 0 else 1)) = countNonCoherent l := by
  induction l <;> first | grind [findDev, removeDev, countNonCoherent] | grind (splits := 20) [findDev, removeDev, countNonCoherent, Option.isSome]
theorem removeDev_len (k : Nat) (l : List VfioDev) (e : VfioDev) (h : findDev k l = some e) : (removeDev k l).length + 1 = l.length := by
  induction l <;> first | grind [findDev, removeDev] | grind (splits := 20) [findDev, removeDev, Option.isSome]
theorem removeDev_mem (k : Nat) (l : List VfioDev) (x : VfioDev) (h : x ∈ removeDev k l) : x ∈ l := by
  induction l <;> first | grind [removeDev] | grind (splits := 20) [removeDev, Option.isSome]
theorem AllPosDevIds_removeDev (k : Nat) (l : List VfioDev) (h : AllPosDevIds l) : AllPosDevIds (removeDev k l) := by
  induction l <;> first | grind [removeDev, AllPosDevIds] | grind (splits := 20) [removeDev, AllPosDevIds, Option.isSome]
theorem AllPosDevIds_mem (l : List VfioDev) (e : VfioDev) (h : AllPosDevIds l) (hm : e ∈ l) : 0 < e.devId := by
  induction l <;> first | grind [AllPosDevIds] | grind (splits := 20) [AllPosDevIds, Option.isSome]
theorem countNonCoherent_append (l m : List VfioDev) : countNonCoherent (l ++ m) = countNonCoherent l + countNonCoherent m := by
  induction l <;> first | grind [countNonCoherent] | grind (splits := 20) [countNonCoherent, Option.isSome]
theorem AllPosDevIds_append (l m : List VfioDev) : AllPosDevIds (l ++ m) ↔ AllPosDevIds l ∧ AllPosDevIds m := by
  induction l <;> first | grind [AllPosDevIds] | grind (splits := 20) [AllPosDevIds, Option.isSome]
theorem updateDevCoh_len_le (id : Nat) (coh : Bool) (l : List VfioDev) : (updateDevCoh id coh l).length ≤ l.length := by
  induction l <;> first | grind [updateDevCoh] | grind (splits := 20) [updateDevCoh, Option.isSome]
theorem updateDevCoh_len_eq (id : Nat) (coh : Bool) (l : List VfioDev) : (updateDevCoh id coh l).length = l.length := by
  induction l <;> first | grind [updateDevCoh] | grind (splits := 20) [updateDevCoh, Option.isSome]
theorem AllPosDevIds_updateDevCoh_p (id : Nat) (coh : Bool) (l : List VfioDev) (h : AllPosDevIds l) : AllPosDevIds (updateDevCoh id coh l) := by
  induction l <;> first | grind [updateDevCoh, AllPosDevIds] | grind (splits := 20) [updateDevCoh, AllPosDevIds, Option.isSome]
theorem AllPosDevIds_cat (l m : List VfioDev) : AllPosDevIds (l ++ m) ↔ AllPosDevIds l ∧ AllPosDevIds m := by
  induction l <;> first | grind [AllPosDevIds] | grind (splits := 20) [AllPosDevIds, Option.isSome]
theorem findDev_gs (id : Nat) (l : List VfioDev) (x : VfioDev) (h : findDev id l = some x) : x ∈ l ∧ (x.devId == id) := by
  induction l <;> first | grind [findDev] | grind (splits := 20) [findDev, Option.isSome]
theorem findDev_gn (id : Nat) (l : List VfioDev) (h : findDev id l = none) : ∀ x ∈ l, ¬(x.devId == id) := by
  induction l <;> first | grind [findDev] | grind (splits := 20) [findDev, Option.isSome]
theorem removeDev_gm (id : Nat) (l : List VfioDev) (x : VfioDev) (h : x ∈ removeDev id l) : x ∈ l := by
  induction l <;> first | grind [removeDev] | grind (splits := 20) [removeDev, Option.isSome]
theorem removeDev_gk (id : Nat) (l : List VfioDev) (x : VfioDev) (h : x ∈ l) (hc : ¬(x.devId == id)) : x ∈ removeDev id l := by
  induction l <;> first | grind [removeDev] | grind (splits := 20) [removeDev, Option.isSome]
theorem removeDev_findDev_gl (id : Nat) (l : List VfioDev) (h : (findDev id l).isSome = true) : (removeDev id l).length + 1 = l.length := by
  induction l <;> first | grind [removeDev, findDev, Option.isSome] | grind (splits := 20) [removeDev, findDev, Option.isSome, Option.isSome]
theorem AllPosDevIds_gp  (l : List VfioDev) (x : VfioDev) (h : AllPosDevIds l) (hm : x ∈ l) : (0 < x.devId) := by
  induction l <;> first | grind [AllPosDevIds] | grind (splits := 20) [AllPosDevIds, Option.isSome]
theorem countNonCoherent_app_add  (l m : List VfioDev) : countNonCoherent  (l ++ m) = countNonCoherent  l + countNonCoherent  m := by
  induction l <;> first | grind [countNonCoherent] | grind (splits := 20) [countNonCoherent, Option.isSome]
theorem findDev_m_hh (k : Nat) (l : List VfioDev) : findDev k l = none ↔ ∀ e ∈ l, e.devId ≠ k := by
  induction l with
  | nil => simp [findDev]
  | cons a0 t ih => simp only [findDev]; first | grind | (split <;> grind)
theorem UniqueDevIds_n_hh (l : List VfioDev) : (UniqueDevIds l) ↔ (l.map (·.devId)).Nodup := by
  induction l with
  | nil => simp [UniqueDevIds]
  | cons a0 t ih => simp only [UniqueDevIds, List.map_cons, List.nodup_cons, List.mem_map, ih, findDev_m_hh]; first | done | grind
theorem UniqueDevIds_ap_id (a : VfioDev) (l : List VfioDev) (h : UniqueDevIds l) (h2 : ∀ x ∈ l, x.devId ≠ a.devId) : UniqueDevIds (l ++ [a]) := by
  rw [UniqueDevIds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeDev_devId_s_hh (id : Nat) (l : List VfioDev) : ((removeDev id l).map (·.devId)).Sublist (l.map (·.devId)) := by
  induction l with
  | nil => simp [removeDev]
  | cons a0 t ih =>
    simp only [removeDev, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem UniqueDevIds_removeDev_id (id : Nat) (l : List VfioDev) (h : UniqueDevIds l) : UniqueDevIds (removeDev id l) := by
  rw [UniqueDevIds_n_hh] at h ⊢; exact h.sublist (removeDev_devId_s_hh id l)
theorem updateDevCoh_devId_s_hh (id : Nat) (coh : Bool) (l : List VfioDev) : ((updateDevCoh id coh l).map (·.devId)).Sublist (l.map (·.devId)) := by
  induction l with
  | nil => simp [updateDevCoh]
  | cons a0 t ih =>
    simp only [updateDevCoh, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem UniqueDevIds_updateDevCoh_id (id : Nat) (coh : Bool) (l : List VfioDev) (h : UniqueDevIds l) : UniqueDevIds (updateDevCoh id coh l) := by
  rw [UniqueDevIds_n_hh] at h ⊢; exact h.sublist (updateDevCoh_devId_s_hh id coh l)
theorem countNonCoherent_findDev_fle  (k0 : Nat) (l0 : List VfioDev) (e0 : VfioDev) (h : findDev k0 l0 = some e0) : (if e0.coherent then 0 else 1) ≤ countNonCoherent l0 := by
  induction l0 with
  | nil => simp [findDev] at h
  | cons a0 t0 ih =>
    simp only [findDev] at h; split at h
    · cases h; simp only [countNonCoherent]; omega
    · have := ih h; simp only [countNonCoherent]; omega
theorem countNonCoherent_removeDev_frm  (k0 : Nat) (l0 : List VfioDev) (e0 : VfioDev) (h : findDev k0 l0 = some e0) : countNonCoherent (removeDev k0 l0) + (if e0.coherent then 0 else 1) = countNonCoherent l0 := by
  induction l0 with
  | nil => simp [findDev] at h
  | cons a0 t0 ih =>
    simp only [findDev] at h; simp only [removeDev]; split at h
    · rename_i c; cases h; simp only [c, if_true, countNonCoherent]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, countNonCoherent]; omega
--w93
theorem fr (j k : Nat) (l : List VfioDev) (h : findDev j l = none) : findDev j (removeDev k l) = none := by
  induction l with
  | nil => exact h
  | cons a t ih => simp only [findDev] at h; split at h
                   · cases h
                   · rename_i c; simp only [removeDev]; split
                     · exact h
                     · simp only [findDev, c, Bool.false_eq_true, if_false]; exact ih h
theorem ur (k : Nat) (l : List VfioDev) (h : UniqueDevIds l) : UniqueDevIds (removeDev k l) := by
  induction l with
  | nil => exact h
  | cons a t ih => simp only [removeDev]; split
                   · exact h.2
                   · exact ⟨fr _ _ _ h.1, ih h.2⟩
theorem ln (k : Nat) (l : List VfioDev) (h : ¬ findDev k l = none) : l.length = (removeDev k l).length + 1 := by
  induction l with
  | nil => simp [findDev] at h
  | cons a t ih => simp only [findDev] at h; simp only [removeDev]; split at h
                   · rename_i c; simp only [c, if_true, List.length_cons]
                   · rename_i c; simp only [c, Bool.false_eq_true, if_false, List.length_cons, ← ih h]
theorem sy (s : KvmVfioState) (l : List VfioDev) : (syncArchCoh s l).attached = l ∧ (syncArchCoh s l).maxDevs = s.maxDevs ∧ (syncArchCoh s l).devsAdded = s.devsAdded ∧ (syncArchCoh s l).devsRemoved = s.devsRemoved := ⟨rfl, rfl, rfl, rfl⟩
--nohint fr

theorem step_ok (s : KvmVfioState) (op : KvmVfioOp) (h : ValidKvmVfio s) : ValidKvmVfio (stepKvmVfio s op) := by
  simp only [ValidKvmVfio] at h
  cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidKvmVfio]); (repeat' apply And.intro) <;> first | omega | grind [ValidKvmVfio, findDev, removeDev, updateDevCoh, countNonCoherent, UniqueDevIds, AllPosDevIds, syncArchCoh, findDev_mem, findDev_none, findDev_isNone, countNonCoherent_findDev_le, AllPosDevIds_findDev, countNonCoherent_removeDev, removeDev_len, removeDev_mem, AllPosDevIds_removeDev, AllPosDevIds_mem, countNonCoherent_append, AllPosDevIds_append, updateDevCoh_len_le, updateDevCoh_len_eq, AllPosDevIds_updateDevCoh_p, AllPosDevIds_cat, findDev_gs, findDev_gn, removeDev_gm, removeDev_gk, removeDev_findDev_gl, AllPosDevIds_gp, countNonCoherent_app_add, UniqueDevIds_ap_id, UniqueDevIds_removeDev_id, UniqueDevIds_updateDevCoh_id, countNonCoherent_findDev_fle, countNonCoherent_removeDev_frm, ur, ln, sy] | ((try have q0 := countNonCoherent_findDev_fle (h := by assumption) ..); first | omega | grind [ValidKvmVfio, findDev, removeDev, updateDevCoh, countNonCoherent, UniqueDevIds, AllPosDevIds, syncArchCoh, findDev_mem, findDev_none, findDev_isNone, countNonCoherent_findDev_le, AllPosDevIds_findDev, countNonCoherent_removeDev, removeDev_len, removeDev_mem, AllPosDevIds_removeDev, AllPosDevIds_mem, countNonCoherent_append, AllPosDevIds_append, updateDevCoh_len_le, updateDevCoh_len_eq, AllPosDevIds_updateDevCoh_p, AllPosDevIds_cat, findDev_gs, findDev_gn, removeDev_gm, removeDev_gk, removeDev_findDev_gl, AllPosDevIds_gp, countNonCoherent_app_add, UniqueDevIds_ap_id, UniqueDevIds_removeDev_id, UniqueDevIds_updateDevCoh_id, countNonCoherent_findDev_fle, countNonCoherent_removeDev_frm, ur, ln, sy]) | grind (splits := 20) [ValidKvmVfio, Option.isSome, findDev, removeDev, updateDevCoh, countNonCoherent, UniqueDevIds, AllPosDevIds, syncArchCoh, findDev_mem, findDev_none, findDev_isNone, countNonCoherent_findDev_le, AllPosDevIds_findDev, countNonCoherent_removeDev, removeDev_len, removeDev_mem, AllPosDevIds_removeDev, AllPosDevIds_mem, countNonCoherent_append, AllPosDevIds_append, updateDevCoh_len_le, updateDevCoh_len_eq, AllPosDevIds_updateDevCoh_p, AllPosDevIds_cat, findDev_gs, findDev_gn, removeDev_gm, removeDev_gk, removeDev_findDev_gl, AllPosDevIds_gp, countNonCoherent_app_add, UniqueDevIds_ap_id, UniqueDevIds_removeDev_id, UniqueDevIds_updateDevCoh_id, countNonCoherent_findDev_fle, countNonCoherent_removeDev_frm, ur, ln, sy] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidKvmVfio, findDev, removeDev, updateDevCoh, countNonCoherent, UniqueDevIds, AllPosDevIds, syncArchCoh, findDev_mem, findDev_none, findDev_isNone, countNonCoherent_findDev_le, AllPosDevIds_findDev, countNonCoherent_removeDev, removeDev_len, removeDev_mem, AllPosDevIds_removeDev, AllPosDevIds_mem, countNonCoherent_append, AllPosDevIds_append, updateDevCoh_len_le, updateDevCoh_len_eq, AllPosDevIds_updateDevCoh_p, AllPosDevIds_cat, findDev_gs, findDev_gn, removeDev_gm, removeDev_gk, removeDev_findDev_gl, AllPosDevIds_gp, countNonCoherent_app_add, UniqueDevIds_ap_id, UniqueDevIds_removeDev_id, UniqueDevIds_updateDevCoh_id, countNonCoherent_findDev_fle, countNonCoherent_removeDev_frm, ur, ln, sy]) | ((skip) <;> grind [ValidKvmVfio, Option.isSome, findDev, removeDev, updateDevCoh, countNonCoherent, UniqueDevIds, AllPosDevIds, syncArchCoh, findDev_mem, findDev_none, findDev_isNone, countNonCoherent_findDev_le, AllPosDevIds_findDev, countNonCoherent_removeDev, removeDev_len, removeDev_mem, AllPosDevIds_removeDev, AllPosDevIds_mem, countNonCoherent_append, AllPosDevIds_append, updateDevCoh_len_le, updateDevCoh_len_eq, AllPosDevIds_updateDevCoh_p, AllPosDevIds_cat, findDev_gs, findDev_gn, removeDev_gm, removeDev_gk, removeDev_findDev_gl, AllPosDevIds_gp, countNonCoherent_app_add, UniqueDevIds_ap_id, UniqueDevIds_removeDev_id, UniqueDevIds_updateDevCoh_id, countNonCoherent_findDev_fle, countNonCoherent_removeDev_frm, ur, ln, sy]) | (simp_all [Option.isSome]; grind [findDev, removeDev, updateDevCoh, countNonCoherent, UniqueDevIds, AllPosDevIds, syncArchCoh, findDev_mem, findDev_none, findDev_isNone, countNonCoherent_findDev_le, AllPosDevIds_findDev, countNonCoherent_removeDev, removeDev_len, removeDev_mem, AllPosDevIds_removeDev, AllPosDevIds_mem, countNonCoherent_append, AllPosDevIds_append, updateDevCoh_len_le, updateDevCoh_len_eq, AllPosDevIds_updateDevCoh_p, AllPosDevIds_cat, findDev_gs, findDev_gn, removeDev_gm, removeDev_gk, removeDev_findDev_gl, AllPosDevIds_gp, countNonCoherent_app_add, UniqueDevIds_ap_id, UniqueDevIds_removeDev_id, UniqueDevIds_updateDevCoh_id, countNonCoherent_findDev_fle, countNonCoherent_removeDev_frm, ur, ln, sy]) | grind (splits := 25) (ematch := 10) [ValidKvmVfio, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findDev, removeDev, updateDevCoh, countNonCoherent, UniqueDevIds, AllPosDevIds, syncArchCoh, findDev_mem, findDev_none, findDev_isNone, countNonCoherent_findDev_le, AllPosDevIds_findDev, countNonCoherent_removeDev, removeDev_len, removeDev_mem, AllPosDevIds_removeDev, AllPosDevIds_mem, countNonCoherent_append, AllPosDevIds_append, updateDevCoh_len_le, updateDevCoh_len_eq, AllPosDevIds_updateDevCoh_p, AllPosDevIds_cat, findDev_gs, findDev_gn, removeDev_gm, removeDev_gk, removeDev_findDev_gl, AllPosDevIds_gp, countNonCoherent_app_add, UniqueDevIds_ap_id, UniqueDevIds_removeDev_id, UniqueDevIds_updateDevCoh_id, countNonCoherent_findDev_fle, countNonCoherent_removeDev_frm, ur, ln, sy]))
theorem run_ok (ops : List KvmVfioOp) : ∀ s, ValidKvmVfio s → ValidKvmVfio (runKvmVfio s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (md : Nat) : ValidKvmVfio (initKvmVfio md) := by
  first | (simp [ValidKvmVfio, initKvmVfio, findDev, removeDev, updateDevCoh, countNonCoherent, UniqueDevIds, AllPosDevIds, syncArchCoh, findDev_mem, findDev_none, findDev_isNone, countNonCoherent_findDev_le, AllPosDevIds_findDev, countNonCoherent_removeDev, removeDev_len, removeDev_mem, AllPosDevIds_removeDev, AllPosDevIds_mem, countNonCoherent_append, AllPosDevIds_append, updateDevCoh_len_le, updateDevCoh_len_eq, AllPosDevIds_updateDevCoh_p, AllPosDevIds_cat, findDev_gs, findDev_gn, removeDev_gm, removeDev_gk, removeDev_findDev_gl, AllPosDevIds_gp, countNonCoherent_app_add, UniqueDevIds_ap_id, UniqueDevIds_removeDev_id, UniqueDevIds_updateDevCoh_id, countNonCoherent_findDev_fle, countNonCoherent_removeDev_frm, ur, ln, sy]; done) | grind [ValidKvmVfio, initKvmVfio, findDev, removeDev, updateDevCoh, countNonCoherent, UniqueDevIds, AllPosDevIds, syncArchCoh, findDev_mem, findDev_none, findDev_isNone, countNonCoherent_findDev_le, AllPosDevIds_findDev, countNonCoherent_removeDev, removeDev_len, removeDev_mem, AllPosDevIds_removeDev, AllPosDevIds_mem, countNonCoherent_append, AllPosDevIds_append, updateDevCoh_len_le, updateDevCoh_len_eq, AllPosDevIds_updateDevCoh_p, AllPosDevIds_cat, findDev_gs, findDev_gn, removeDev_gm, removeDev_gk, removeDev_findDev_gl, AllPosDevIds_gp, countNonCoherent_app_add, UniqueDevIds_ap_id, UniqueDevIds_removeDev_id, UniqueDevIds_updateDevCoh_id, countNonCoherent_findDev_fle, countNonCoherent_removeDev_frm, ur, ln, sy] | (simp [ValidKvmVfio, initKvmVfio, findDev, removeDev, updateDevCoh, countNonCoherent, UniqueDevIds, AllPosDevIds, syncArchCoh, findDev_mem, findDev_none, findDev_isNone, countNonCoherent_findDev_le, AllPosDevIds_findDev, countNonCoherent_removeDev, removeDev_len, removeDev_mem, AllPosDevIds_removeDev, AllPosDevIds_mem, countNonCoherent_append, AllPosDevIds_append, updateDevCoh_len_le, updateDevCoh_len_eq, AllPosDevIds_updateDevCoh_p, AllPosDevIds_cat, findDev_gs, findDev_gn, removeDev_gm, removeDev_gk, removeDev_findDev_gl, AllPosDevIds_gp, countNonCoherent_app_add, UniqueDevIds_ap_id, UniqueDevIds_removeDev_id, UniqueDevIds_updateDevCoh_id, countNonCoherent_findDev_fle, countNonCoherent_removeDev_frm, ur, ln, sy]; omega)
theorem reach_ok (md : Nat) (ops : List KvmVfioOp) : ValidKvmVfio (runKvmVfio (initKvmVfio md) ops) := run_ok ops _ (init_ok md)
grind_pattern reach_ok => runKvmVfio (initKvmVfio md) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidKvmVfio, initKvmVfio, findDev, removeDev, updateDevCoh, countNonCoherent, UniqueDevIds, AllPosDevIds, syncArchCoh, findDev_mem, findDev_none, findDev_isNone, countNonCoherent_findDev_le, AllPosDevIds_findDev, countNonCoherent_removeDev, removeDev_len, removeDev_mem, AllPosDevIds_removeDev, AllPosDevIds_mem, countNonCoherent_append, AllPosDevIds_append, updateDevCoh_len_le, updateDevCoh_len_eq, AllPosDevIds_updateDevCoh_p, AllPosDevIds_cat, findDev_gs, findDev_gn, removeDev_gm, removeDev_gk, removeDev_findDev_gl, AllPosDevIds_gp, countNonCoherent_app_add, UniqueDevIds_ap_id, UniqueDevIds_removeDev_id, UniqueDevIds_updateDevCoh_id, countNonCoherent_findDev_fle, countNonCoherent_removeDev_frm, ur, ln, sy]; done) | grind [ValidKvmVfio, initKvmVfio, findDev, removeDev, updateDevCoh, countNonCoherent, UniqueDevIds, AllPosDevIds, syncArchCoh, findDev_mem, findDev_none, findDev_isNone, countNonCoherent_findDev_le, AllPosDevIds_findDev, countNonCoherent_removeDev, removeDev_len, removeDev_mem, AllPosDevIds_removeDev, AllPosDevIds_mem, countNonCoherent_append, AllPosDevIds_append, updateDevCoh_len_le, updateDevCoh_len_eq, AllPosDevIds_updateDevCoh_p, AllPosDevIds_cat, findDev_gs, findDev_gn, removeDev_gm, removeDev_gk, removeDev_findDev_gl, AllPosDevIds_gp, countNonCoherent_app_add, UniqueDevIds_ap_id, UniqueDevIds_removeDev_id, UniqueDevIds_updateDevCoh_id, countNonCoherent_findDev_fle, countNonCoherent_removeDev_frm, ur, ln, sy] | (simp [ValidKvmVfio, initKvmVfio, findDev, removeDev, updateDevCoh, countNonCoherent, UniqueDevIds, AllPosDevIds, syncArchCoh, findDev_mem, findDev_none, findDev_isNone, countNonCoherent_findDev_le, AllPosDevIds_findDev, countNonCoherent_removeDev, removeDev_len, removeDev_mem, AllPosDevIds_removeDev, AllPosDevIds_mem, countNonCoherent_append, AllPosDevIds_append, updateDevCoh_len_le, updateDevCoh_len_eq, AllPosDevIds_updateDevCoh_p, AllPosDevIds_cat, findDev_gs, findDev_gn, removeDev_gm, removeDev_gk, removeDev_findDev_gl, AllPosDevIds_gp, countNonCoherent_app_add, UniqueDevIds_ap_id, UniqueDevIds_removeDev_id, UniqueDevIds_updateDevCoh_id, countNonCoherent_findDev_fle, countNonCoherent_removeDev_frm, ur, ln, sy]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDev, removeDev, updateDevCoh, countNonCoherent, UniqueDevIds, AllPosDevIds, syncArchCoh, findDev_mem, findDev_none, findDev_isNone, countNonCoherent_findDev_le, AllPosDevIds_findDev, countNonCoherent_removeDev, removeDev_len, removeDev_mem, AllPosDevIds_removeDev, AllPosDevIds_mem, countNonCoherent_append, AllPosDevIds_append, updateDevCoh_len_le, updateDevCoh_len_eq, AllPosDevIds_updateDevCoh_p, AllPosDevIds_cat, findDev_gs, findDev_gn, removeDev_gm, removeDev_gk, removeDev_findDev_gl, AllPosDevIds_gp, countNonCoherent_app_add, UniqueDevIds_ap_id, UniqueDevIds_removeDev_id, UniqueDevIds_updateDevCoh_id, countNonCoherent_findDev_fle, countNonCoherent_removeDev_frm, ur, ln, sy])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | rfl | grind [findDev, removeDev, updateDevCoh, countNonCoherent, UniqueDevIds, AllPosDevIds, syncArchCoh, findDev_mem, findDev_none, findDev_isNone, countNonCoherent_findDev_le, AllPosDevIds_findDev, countNonCoherent_removeDev, removeDev_len, removeDev_mem, AllPosDevIds_removeDev, AllPosDevIds_mem, countNonCoherent_append, AllPosDevIds_append, updateDevCoh_len_le, updateDevCoh_len_eq, AllPosDevIds_updateDevCoh_p, AllPosDevIds_cat, findDev_gs, findDev_gn, removeDev_gm, removeDev_gk, removeDev_findDev_gl, AllPosDevIds_gp, countNonCoherent_app_add, UniqueDevIds_ap_id, UniqueDevIds_removeDev_id, UniqueDevIds_updateDevCoh_id, countNonCoherent_findDev_fle, countNonCoherent_removeDev_frm, ur, ln, sy]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDev, removeDev, updateDevCoh, countNonCoherent, UniqueDevIds, AllPosDevIds, syncArchCoh, findDev_mem, findDev_none, findDev_isNone, countNonCoherent_findDev_le, AllPosDevIds_findDev, countNonCoherent_removeDev, removeDev_len, removeDev_mem, AllPosDevIds_removeDev, AllPosDevIds_mem, countNonCoherent_append, AllPosDevIds_append, updateDevCoh_len_le, updateDevCoh_len_eq, AllPosDevIds_updateDevCoh_p, AllPosDevIds_cat, findDev_gs, findDev_gn, removeDev_gm, removeDev_gk, removeDev_findDev_gl, AllPosDevIds_gp, countNonCoherent_app_add, UniqueDevIds_ap_id, UniqueDevIds_removeDev_id, UniqueDevIds_updateDevCoh_id, countNonCoherent_findDev_fle, countNonCoherent_removeDev_frm, ur, ln, sy])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | rfl | grind [findDev, removeDev, updateDevCoh, countNonCoherent, UniqueDevIds, AllPosDevIds, syncArchCoh, findDev_mem, findDev_none, findDev_isNone, countNonCoherent_findDev_le, AllPosDevIds_findDev, countNonCoherent_removeDev, removeDev_len, removeDev_mem, AllPosDevIds_removeDev, AllPosDevIds_mem, countNonCoherent_append, AllPosDevIds_append, updateDevCoh_len_le, updateDevCoh_len_eq, AllPosDevIds_updateDevCoh_p, AllPosDevIds_cat, findDev_gs, findDev_gn, removeDev_gm, removeDev_gk, removeDev_findDev_gl, AllPosDevIds_gp, countNonCoherent_app_add, UniqueDevIds_ap_id, UniqueDevIds_removeDev_id, UniqueDevIds_updateDevCoh_id, countNonCoherent_findDev_fle, countNonCoherent_removeDev_frm, ur, ln, sy]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDev, removeDev, updateDevCoh, countNonCoherent, UniqueDevIds, AllPosDevIds, syncArchCoh, findDev_mem, findDev_none, findDev_isNone, countNonCoherent_findDev_le, AllPosDevIds_findDev, countNonCoherent_removeDev, removeDev_len, removeDev_mem, AllPosDevIds_removeDev, AllPosDevIds_mem, countNonCoherent_append, AllPosDevIds_append, updateDevCoh_len_le, updateDevCoh_len_eq, AllPosDevIds_updateDevCoh_p, AllPosDevIds_cat, findDev_gs, findDev_gn, removeDev_gm, removeDev_gk, removeDev_findDev_gl, AllPosDevIds_gp, countNonCoherent_app_add, UniqueDevIds_ap_id, UniqueDevIds_removeDev_id, UniqueDevIds_updateDevCoh_id, countNonCoherent_findDev_fle, countNonCoherent_removeDev_frm, ur, ln, sy])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | rfl | grind [findDev, removeDev, updateDevCoh, countNonCoherent, UniqueDevIds, AllPosDevIds, syncArchCoh, findDev_mem, findDev_none, findDev_isNone, countNonCoherent_findDev_le, AllPosDevIds_findDev, countNonCoherent_removeDev, removeDev_len, removeDev_mem, AllPosDevIds_removeDev, AllPosDevIds_mem, countNonCoherent_append, AllPosDevIds_append, updateDevCoh_len_le, updateDevCoh_len_eq, AllPosDevIds_updateDevCoh_p, AllPosDevIds_cat, findDev_gs, findDev_gn, removeDev_gm, removeDev_gk, removeDev_findDev_gl, AllPosDevIds_gp, countNonCoherent_app_add, UniqueDevIds_ap_id, UniqueDevIds_removeDev_id, UniqueDevIds_updateDevCoh_id, countNonCoherent_findDev_fle, countNonCoherent_removeDev_frm, ur, ln, sy]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDev, removeDev, updateDevCoh, countNonCoherent, UniqueDevIds, AllPosDevIds, syncArchCoh, findDev_mem, findDev_none, findDev_isNone, countNonCoherent_findDev_le, AllPosDevIds_findDev, countNonCoherent_removeDev, removeDev_len, removeDev_mem, AllPosDevIds_removeDev, AllPosDevIds_mem, countNonCoherent_append, AllPosDevIds_append, updateDevCoh_len_le, updateDevCoh_len_eq, AllPosDevIds_updateDevCoh_p, AllPosDevIds_cat, findDev_gs, findDev_gn, removeDev_gm, removeDev_gk, removeDev_findDev_gl, AllPosDevIds_gp, countNonCoherent_app_add, UniqueDevIds_ap_id, UniqueDevIds_removeDev_id, UniqueDevIds_updateDevCoh_id, countNonCoherent_findDev_fle, countNonCoherent_removeDev_frm, ur, ln, sy])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | rfl | grind [findDev, removeDev, updateDevCoh, countNonCoherent, UniqueDevIds, AllPosDevIds, syncArchCoh, findDev_mem, findDev_none, findDev_isNone, countNonCoherent_findDev_le, AllPosDevIds_findDev, countNonCoherent_removeDev, removeDev_len, removeDev_mem, AllPosDevIds_removeDev, AllPosDevIds_mem, countNonCoherent_append, AllPosDevIds_append, updateDevCoh_len_le, updateDevCoh_len_eq, AllPosDevIds_updateDevCoh_p, AllPosDevIds_cat, findDev_gs, findDev_gn, removeDev_gm, removeDev_gk, removeDev_findDev_gl, AllPosDevIds_gp, countNonCoherent_app_add, UniqueDevIds_ap_id, UniqueDevIds_removeDev_id, UniqueDevIds_updateDevCoh_id, countNonCoherent_findDev_fle, countNonCoherent_removeDev_frm, ur, ln, sy]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDev, removeDev, updateDevCoh, countNonCoherent, UniqueDevIds, AllPosDevIds, syncArchCoh, findDev_mem, findDev_none, findDev_isNone, countNonCoherent_findDev_le, AllPosDevIds_findDev, countNonCoherent_removeDev, removeDev_len, removeDev_mem, AllPosDevIds_removeDev, AllPosDevIds_mem, countNonCoherent_append, AllPosDevIds_append, updateDevCoh_len_le, updateDevCoh_len_eq, AllPosDevIds_updateDevCoh_p, AllPosDevIds_cat, findDev_gs, findDev_gn, removeDev_gm, removeDev_gk, removeDev_findDev_gl, AllPosDevIds_gp, countNonCoherent_app_add, UniqueDevIds_ap_id, UniqueDevIds_removeDev_id, UniqueDevIds_updateDevCoh_id, countNonCoherent_findDev_fle, countNonCoherent_removeDev_frm, ur, ln, sy])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | rfl | grind [findDev, removeDev, updateDevCoh, countNonCoherent, UniqueDevIds, AllPosDevIds, syncArchCoh, findDev_mem, findDev_none, findDev_isNone, countNonCoherent_findDev_le, AllPosDevIds_findDev, countNonCoherent_removeDev, removeDev_len, removeDev_mem, AllPosDevIds_removeDev, AllPosDevIds_mem, countNonCoherent_append, AllPosDevIds_append, updateDevCoh_len_le, updateDevCoh_len_eq, AllPosDevIds_updateDevCoh_p, AllPosDevIds_cat, findDev_gs, findDev_gn, removeDev_gm, removeDev_gk, removeDev_findDev_gl, AllPosDevIds_gp, countNonCoherent_app_add, UniqueDevIds_ap_id, UniqueDevIds_removeDev_id, UniqueDevIds_updateDevCoh_id, countNonCoherent_findDev_fle, countNonCoherent_removeDev_frm, ur, ln, sy]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDev, removeDev, updateDevCoh, countNonCoherent, UniqueDevIds, AllPosDevIds, syncArchCoh, findDev_mem, findDev_none, findDev_isNone, countNonCoherent_findDev_le, AllPosDevIds_findDev, countNonCoherent_removeDev, removeDev_len, removeDev_mem, AllPosDevIds_removeDev, AllPosDevIds_mem, countNonCoherent_append, AllPosDevIds_append, updateDevCoh_len_le, updateDevCoh_len_eq, AllPosDevIds_updateDevCoh_p, AllPosDevIds_cat, findDev_gs, findDev_gn, removeDev_gm, removeDev_gk, removeDev_findDev_gl, AllPosDevIds_gp, countNonCoherent_app_add, UniqueDevIds_ap_id, UniqueDevIds_removeDev_id, UniqueDevIds_updateDevCoh_id, countNonCoherent_findDev_fle, countNonCoherent_removeDev_frm, ur, ln, sy])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | rfl | grind [findDev, removeDev, updateDevCoh, countNonCoherent, UniqueDevIds, AllPosDevIds, syncArchCoh, findDev_mem, findDev_none, findDev_isNone, countNonCoherent_findDev_le, AllPosDevIds_findDev, countNonCoherent_removeDev, removeDev_len, removeDev_mem, AllPosDevIds_removeDev, AllPosDevIds_mem, countNonCoherent_append, AllPosDevIds_append, updateDevCoh_len_le, updateDevCoh_len_eq, AllPosDevIds_updateDevCoh_p, AllPosDevIds_cat, findDev_gs, findDev_gn, removeDev_gm, removeDev_gk, removeDev_findDev_gl, AllPosDevIds_gp, countNonCoherent_app_add, UniqueDevIds_ap_id, UniqueDevIds_removeDev_id, UniqueDevIds_updateDevCoh_id, countNonCoherent_findDev_fle, countNonCoherent_removeDev_frm, ur, ln, sy]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDev, removeDev, updateDevCoh, countNonCoherent, UniqueDevIds, AllPosDevIds, syncArchCoh, findDev_mem, findDev_none, findDev_isNone, countNonCoherent_findDev_le, AllPosDevIds_findDev, countNonCoherent_removeDev, removeDev_len, removeDev_mem, AllPosDevIds_removeDev, AllPosDevIds_mem, countNonCoherent_append, AllPosDevIds_append, updateDevCoh_len_le, updateDevCoh_len_eq, AllPosDevIds_updateDevCoh_p, AllPosDevIds_cat, findDev_gs, findDev_gn, removeDev_gm, removeDev_gk, removeDev_findDev_gl, AllPosDevIds_gp, countNonCoherent_app_add, UniqueDevIds_ap_id, UniqueDevIds_removeDev_id, UniqueDevIds_updateDevCoh_id, countNonCoherent_findDev_fle, countNonCoherent_removeDev_frm, ur, ln, sy])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | rfl | grind [findDev, removeDev, updateDevCoh, countNonCoherent, UniqueDevIds, AllPosDevIds, syncArchCoh, findDev_mem, findDev_none, findDev_isNone, countNonCoherent_findDev_le, AllPosDevIds_findDev, countNonCoherent_removeDev, removeDev_len, removeDev_mem, AllPosDevIds_removeDev, AllPosDevIds_mem, countNonCoherent_append, AllPosDevIds_append, updateDevCoh_len_le, updateDevCoh_len_eq, AllPosDevIds_updateDevCoh_p, AllPosDevIds_cat, findDev_gs, findDev_gn, removeDev_gm, removeDev_gk, removeDev_findDev_gl, AllPosDevIds_gp, countNonCoherent_app_add, UniqueDevIds_ap_id, UniqueDevIds_removeDev_id, UniqueDevIds_updateDevCoh_id, countNonCoherent_findDev_fle, countNonCoherent_removeDev_frm, ur, ln, sy]))
  · (simp_all [findDev, removeDev, updateDevCoh, countNonCoherent, UniqueDevIds, AllPosDevIds, initKvmVfio, syncArchCoh, stepKvmVfio, runKvmVfio, ValidKvmVfio, kvmVfioWitnessTrace, findDev_mem, findDev_none, findDev_isNone, countNonCoherent_findDev_le, AllPosDevIds_findDev, countNonCoherent_removeDev, removeDev_len, removeDev_mem, AllPosDevIds_removeDev, AllPosDevIds_mem, countNonCoherent_append, AllPosDevIds_append, updateDevCoh_len_le, updateDevCoh_len_eq, AllPosDevIds_updateDevCoh_p, AllPosDevIds_cat, findDev_gs, findDev_gn, removeDev_gm, removeDev_gk, removeDev_findDev_gl, AllPosDevIds_gp, countNonCoherent_app_add, UniqueDevIds_ap_id, UniqueDevIds_removeDev_id, UniqueDevIds_updateDevCoh_id, countNonCoherent_findDev_fle, countNonCoherent_removeDev_frm, ur, ln, sy]; done)
  · (simp_all [findDev, removeDev, updateDevCoh, countNonCoherent, UniqueDevIds, AllPosDevIds, initKvmVfio, syncArchCoh, stepKvmVfio, runKvmVfio, ValidKvmVfio, kvmVfioWitnessTrace, findDev_mem, findDev_none, findDev_isNone, countNonCoherent_findDev_le, AllPosDevIds_findDev, countNonCoherent_removeDev, removeDev_len, removeDev_mem, AllPosDevIds_removeDev, AllPosDevIds_mem, countNonCoherent_append, AllPosDevIds_append, updateDevCoh_len_le, updateDevCoh_len_eq, AllPosDevIds_updateDevCoh_p, AllPosDevIds_cat, findDev_gs, findDev_gn, removeDev_gm, removeDev_gk, removeDev_findDev_gl, AllPosDevIds_gp, countNonCoherent_app_add, UniqueDevIds_ap_id, UniqueDevIds_removeDev_id, UniqueDevIds_updateDevCoh_id, countNonCoherent_findDev_fle, countNonCoherent_removeDev_frm, ur, ln, sy]; done)
  · grind [ValidKvmVfio, stepKvmVfio, findDev, removeDev, updateDevCoh, countNonCoherent, UniqueDevIds, AllPosDevIds, syncArchCoh, findDev_mem, findDev_none, findDev_isNone, countNonCoherent_findDev_le, AllPosDevIds_findDev, countNonCoherent_removeDev, removeDev_len, removeDev_mem, AllPosDevIds_removeDev, AllPosDevIds_mem, countNonCoherent_append, AllPosDevIds_append, updateDevCoh_len_le, updateDevCoh_len_eq, AllPosDevIds_updateDevCoh_p, AllPosDevIds_cat, findDev_gs, findDev_gn, removeDev_gm, removeDev_gk, removeDev_findDev_gl, AllPosDevIds_gp, countNonCoherent_app_add, UniqueDevIds_ap_id, UniqueDevIds_removeDev_id, UniqueDevIds_updateDevCoh_id, countNonCoherent_findDev_fle, countNonCoherent_removeDev_frm, ur, ln, sy]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
