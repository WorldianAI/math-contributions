/-
  AutoPrize (autoprize.org), problem linux-drivers-hid-bpf-rdesc-attach-fsm
  Accepted 2026-12-31, proof id 59954, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findProg_mem (k : Nat) (l : List HidProg) (e : HidProg) (h : findProg k l = some e) : e ∈ l ∧ e.progId = k := by
  induction l <;> first | grind [findProg] | grind (splits := 20) [findProg, Option.isSome]
theorem findProg_none (k : Nat) (l : List HidProg) (h : findProg k l = none) : ∀ e ∈ l, e.progId ≠ k := by
  induction l <;> first | grind [findProg] | grind (splits := 20) [findProg, Option.isSome]
theorem findProg_isNone (k : Nat) (l : List HidProg) (h : (findProg k l).isSome = false) : findProg k l = none := by
  induction l <;> first | grind [findProg, Option.isSome] | grind (splits := 20) [findProg, Option.isSome, Option.isSome]
theorem findProg_uniq (l : List HidProg) (e : HidProg) (hn : NoDupProgId l) (h : e ∈ l) : findProg e.progId l = some e := by
  induction l <;> first | grind [findProg, NoDupProgId] | grind (splits := 20) [findProg, NoDupProgId, Option.isSome]
theorem countRdesc_findProg_le (k : Nat) (l : List HidProg) (e : HidProg) (h : findProg k l = some e) : ((if e.ptype == .rdescFixup then 1 else 0)) ≤ countRdesc l := by
  induction l <;> first | grind [findProg, countRdesc] | grind (splits := 20) [findProg, countRdesc, Option.isSome]
theorem countRdesc_removeProg (k : Nat) (l : List HidProg) (e : HidProg) (h : findProg k l = some e) : countRdesc (removeProg k l) + ((if e.ptype == .rdescFixup then 1 else 0)) = countRdesc l := by
  induction l <;> first | grind [findProg, removeProg, countRdesc] | grind (splits := 20) [findProg, removeProg, countRdesc, Option.isSome]
theorem removeProg_len (k : Nat) (l : List HidProg) (e : HidProg) (h : findProg k l = some e) : (removeProg k l).length + 1 = l.length := by
  induction l <;> first | grind [findProg, removeProg] | grind (splits := 20) [findProg, removeProg, Option.isSome]
theorem removeProg_mem (k : Nat) (l : List HidProg) (x : HidProg) (h : x ∈ removeProg k l) : x ∈ l := by
  induction l <;> first | grind [removeProg] | grind (splits := 20) [removeProg, Option.isSome]
theorem NoDupProgId_removeProg (k : Nat) (l : List HidProg) (h : NoDupProgId l) : NoDupProgId (removeProg k l) := by
  induction l <;> first | grind [removeProg, NoDupProgId, removeProg_mem] | grind (splits := 20) [removeProg, NoDupProgId, removeProg_mem, Option.isSome]
theorem removeProg_ne (k : Nat) (l : List HidProg) (x : HidProg) (hn : NoDupProgId l) (h : x ∈ removeProg k l) : x.progId ≠ k := by
  induction l <;> first | grind [removeProg, NoDupProgId, removeProg_mem] | grind (splits := 20) [removeProg, NoDupProgId, removeProg_mem, Option.isSome]
theorem countRdesc_append (l m : List HidProg) : countRdesc (l ++ m) = countRdesc l + countRdesc m := by
  induction l <;> first | grind [countRdesc] | grind (splits := 20) [countRdesc, Option.isSome]
theorem NoDupProgId_append (l : List HidProg) (a : HidProg) (h : NoDupProgId l) (h2 : ∀ x ∈ l, x.progId ≠ a.progId) : NoDupProgId (l ++ [a]) := by
  induction l <;> first | grind [NoDupProgId] | grind (splits := 20) [NoDupProgId, Option.isSome]
theorem NoDupProgId_cat_progId (l m : List HidProg) : NoDupProgId (l ++ m) ↔ NoDupProgId l ∧ NoDupProgId m ∧ ∀ x ∈ l, ∀ y ∈ m, x.progId ≠ y.progId := by
  induction l <;> first | grind [NoDupProgId] | grind (splits := 20) [NoDupProgId, Option.isSome]
theorem findProg_gs (progId : Nat) (l : List HidProg) (x : HidProg) (h : findProg progId l = some x) : x ∈ l ∧ (x.progId == progId) := by
  induction l <;> first | grind [findProg] | grind (splits := 20) [findProg, Option.isSome]
theorem findProg_gn (progId : Nat) (l : List HidProg) (h : findProg progId l = none) : ∀ x ∈ l, ¬(x.progId == progId) := by
  induction l <;> first | grind [findProg] | grind (splits := 20) [findProg, Option.isSome]
theorem removeProg_gm (progId : Nat) (l : List HidProg) (x : HidProg) (h : x ∈ removeProg progId l) : x ∈ l := by
  induction l <;> first | grind [removeProg] | grind (splits := 20) [removeProg, Option.isSome]
theorem removeProg_gk (progId : Nat) (l : List HidProg) (x : HidProg) (h : x ∈ l) (hc : ¬(x.progId == progId)) : x ∈ removeProg progId l := by
  induction l <;> first | grind [removeProg] | grind (splits := 20) [removeProg, Option.isSome]
theorem removeProg_findProg_gl (progId : Nat) (l : List HidProg) (h : (findProg progId l).isSome = true) : (removeProg progId l).length + 1 = l.length := by
  induction l <;> first | grind [removeProg, findProg, Option.isSome] | grind (splits := 20) [removeProg, findProg, Option.isSome, Option.isSome]
theorem countRdesc_app_add  (l m : List HidProg) : countRdesc  (l ++ m) = countRdesc  l + countRdesc  m := by
  induction l <;> first | grind [countRdesc] | grind (splits := 20) [countRdesc, Option.isSome]
theorem removeProg_idn (k : Nat) (l : List HidProg) (h : ∀ e ∈ l, e.progId ≠ k) : removeProg k l = l := by
  induction l <;> first | grind [removeProg] | grind (splits := 20) [removeProg, Option.isSome]
theorem removeProg_findProg_l (k : Nat) (l : List HidProg) (e : HidProg) (h : NoDupProgId l) (h2 : findProg k l = some e) : (removeProg k l).length + 1 = l.length := by
  induction l <;> first | grind [NoDupProgId, removeProg, findProg, removeProg_idn] | grind (splits := 20) [NoDupProgId, removeProg, findProg, removeProg_idn, Option.isSome]
theorem NoDupProgId_n_hh (l : List HidProg) : (NoDupProgId l) ↔ (l.map (·.progId)).Nodup := by
  induction l with
  | nil => simp [NoDupProgId]
  | cons a0 t ih => simp only [NoDupProgId, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupProgId_ap_id (a : HidProg) (l : List HidProg) (h : NoDupProgId l) (h2 : ∀ x ∈ l, x.progId ≠ a.progId) : NoDupProgId (l ++ [a]) := by
  rw [NoDupProgId_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeProg_progId_s_hh (progId : Nat) (l : List HidProg) : ((removeProg progId l).map (·.progId)).Sublist (l.map (·.progId)) := by
  induction l with
  | nil => simp [removeProg]
  | cons a0 t ih =>
    simp only [removeProg, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupProgId_removeProg_id (progId : Nat) (l : List HidProg) (h : NoDupProgId l) : NoDupProgId (removeProg progId l) := by
  rw [NoDupProgId_n_hh] at h ⊢; exact h.sublist (removeProg_progId_s_hh progId l)
theorem countRdesc_findProg_fle  (k0 : Nat) (l0 : List HidProg) (e0 : HidProg) (h : findProg k0 l0 = some e0) : (if e0.ptype == .rdescFixup then 1 else 0) ≤ countRdesc l0 := by
  induction l0 with
  | nil => simp [findProg] at h
  | cons a0 t0 ih =>
    simp only [findProg] at h; split at h
    · cases h; simp only [countRdesc]; omega
    · have := ih h; simp only [countRdesc]; omega
theorem countRdesc_removeProg_frm  (k0 : Nat) (l0 : List HidProg) (e0 : HidProg) (h : findProg k0 l0 = some e0) : countRdesc (removeProg k0 l0) + (if e0.ptype == .rdescFixup then 1 else 0) = countRdesc l0 := by
  induction l0 with
  | nil => simp [findProg] at h
  | cons a0 t0 ih =>
    simp only [findProg] at h; simp only [removeProg]; split at h
    · rename_i c; cases h; simp only [c, if_true, countRdesc]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, countRdesc]; omega
theorem rk (k : Nat) (l : List HidProg) (x : HidProg) (h : x ∈ l) (hn : ¬x.progId = k) : x ∈ removeProg k l := by
  induction l <;> grind [removeProg]
theorem fk (k : Nat) (l : List HidProg) (p x : HidProg) (h0 : NoDupProgId l) (h : findProg k l = some p) (hx : x ∈ l) (hk : x.progId = k) : x = p := by
  induction l <;> grind [findProg, NoDupProgId, findProg_mem]
theorem dz (s : HidBpfState) (op : HidBpfOp) (h : s.deviceDisconnected = true) : (stepHidBpf s op).deviceDisconnected = true := by
  cases op <;> simp only [stepHidBpf] <;> (repeat' split) <;> simp_all
--nohint dz

theorem step_ok (s : HidBpfState) (op : HidBpfOp) (h : ValidHidBpf s) : ValidHidBpf (stepHidBpf s op) := by
  simp only [ValidHidBpf] at h
  cases op <;> (try simp only [stepHidBpf]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidHidBpf]); (repeat' apply And.intro) <;> first | omega | grind [ValidHidBpf, findProg, removeProg, countRdesc, NoDupProgId, findProg_mem, findProg_none, findProg_isNone, findProg_uniq, countRdesc_findProg_le, countRdesc_removeProg, removeProg_len, removeProg_mem, NoDupProgId_removeProg, removeProg_ne, countRdesc_append, NoDupProgId_append, NoDupProgId_cat_progId, findProg_gs, findProg_gn, removeProg_gm, removeProg_gk, removeProg_findProg_gl, countRdesc_app_add, removeProg_idn, removeProg_findProg_l, NoDupProgId_ap_id, NoDupProgId_removeProg_id, countRdesc_findProg_fle, countRdesc_removeProg_frm, rk, fk] | ((try have q0 := countRdesc_findProg_fle (h := by assumption) ..); first | omega | grind [ValidHidBpf, findProg, removeProg, countRdesc, NoDupProgId, findProg_mem, findProg_none, findProg_isNone, findProg_uniq, countRdesc_findProg_le, countRdesc_removeProg, removeProg_len, removeProg_mem, NoDupProgId_removeProg, removeProg_ne, countRdesc_append, NoDupProgId_append, NoDupProgId_cat_progId, findProg_gs, findProg_gn, removeProg_gm, removeProg_gk, removeProg_findProg_gl, countRdesc_app_add, removeProg_idn, removeProg_findProg_l, NoDupProgId_ap_id, NoDupProgId_removeProg_id, countRdesc_findProg_fle, countRdesc_removeProg_frm, rk, fk]) | grind (splits := 20) [ValidHidBpf, Option.isSome, findProg, removeProg, countRdesc, NoDupProgId, findProg_mem, findProg_none, findProg_isNone, findProg_uniq, countRdesc_findProg_le, countRdesc_removeProg, removeProg_len, removeProg_mem, NoDupProgId_removeProg, removeProg_ne, countRdesc_append, NoDupProgId_append, NoDupProgId_cat_progId, findProg_gs, findProg_gn, removeProg_gm, removeProg_gk, removeProg_findProg_gl, countRdesc_app_add, removeProg_idn, removeProg_findProg_l, NoDupProgId_ap_id, NoDupProgId_removeProg_id, countRdesc_findProg_fle, countRdesc_removeProg_frm, rk, fk, cases HidProgType] | (simp_all; done) | ((cases hq0 : s.rdescOwner) <;> simp_all [Option.isSome] <;> grind [ValidHidBpf, findProg, removeProg, countRdesc, NoDupProgId, findProg_mem, findProg_none, findProg_isNone, findProg_uniq, countRdesc_findProg_le, countRdesc_removeProg, removeProg_len, removeProg_mem, NoDupProgId_removeProg, removeProg_ne, countRdesc_append, NoDupProgId_append, NoDupProgId_cat_progId, findProg_gs, findProg_gn, removeProg_gm, removeProg_gk, removeProg_findProg_gl, countRdesc_app_add, removeProg_idn, removeProg_findProg_l, NoDupProgId_ap_id, NoDupProgId_removeProg_id, countRdesc_findProg_fle, countRdesc_removeProg_frm, rk, fk, cases HidProgType]) | ((cases hq0 : s.rdescOwner) <;> grind [ValidHidBpf, Option.isSome, findProg, removeProg, countRdesc, NoDupProgId, findProg_mem, findProg_none, findProg_isNone, findProg_uniq, countRdesc_findProg_le, countRdesc_removeProg, removeProg_len, removeProg_mem, NoDupProgId_removeProg, removeProg_ne, countRdesc_append, NoDupProgId_append, NoDupProgId_cat_progId, findProg_gs, findProg_gn, removeProg_gm, removeProg_gk, removeProg_findProg_gl, countRdesc_app_add, removeProg_idn, removeProg_findProg_l, NoDupProgId_ap_id, NoDupProgId_removeProg_id, countRdesc_findProg_fle, countRdesc_removeProg_frm, rk, fk, cases HidProgType]) | (simp_all [Option.isSome]; grind [findProg, removeProg, countRdesc, NoDupProgId, findProg_mem, findProg_none, findProg_isNone, findProg_uniq, countRdesc_findProg_le, countRdesc_removeProg, removeProg_len, removeProg_mem, NoDupProgId_removeProg, removeProg_ne, countRdesc_append, NoDupProgId_append, NoDupProgId_cat_progId, findProg_gs, findProg_gn, removeProg_gm, removeProg_gk, removeProg_findProg_gl, countRdesc_app_add, removeProg_idn, removeProg_findProg_l, NoDupProgId_ap_id, NoDupProgId_removeProg_id, countRdesc_findProg_fle, countRdesc_removeProg_frm, rk, fk]) | grind (splits := 25) (ematch := 10) [ValidHidBpf, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findProg, removeProg, countRdesc, NoDupProgId, findProg_mem, findProg_none, findProg_isNone, findProg_uniq, countRdesc_findProg_le, countRdesc_removeProg, removeProg_len, removeProg_mem, NoDupProgId_removeProg, removeProg_ne, countRdesc_append, NoDupProgId_append, NoDupProgId_cat_progId, findProg_gs, findProg_gn, removeProg_gm, removeProg_gk, removeProg_findProg_gl, countRdesc_app_add, removeProg_idn, removeProg_findProg_l, NoDupProgId_ap_id, NoDupProgId_removeProg_id, countRdesc_findProg_fle, countRdesc_removeProg_frm, rk, fk, cases HidProgType]))
theorem run_ok (ops : List HidBpfOp) : ∀ s, ValidHidBpf s → ValidHidBpf (runHidBpf s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (maxProgs : Nat) : ValidHidBpf (initHidBpf maxProgs) := by
  first | (simp [ValidHidBpf, initHidBpf, findProg, removeProg, countRdesc, NoDupProgId, findProg_mem, findProg_none, findProg_isNone, findProg_uniq, countRdesc_findProg_le, countRdesc_removeProg, removeProg_len, removeProg_mem, NoDupProgId_removeProg, removeProg_ne, countRdesc_append, NoDupProgId_append, NoDupProgId_cat_progId, findProg_gs, findProg_gn, removeProg_gm, removeProg_gk, removeProg_findProg_gl, countRdesc_app_add, removeProg_idn, removeProg_findProg_l, NoDupProgId_ap_id, NoDupProgId_removeProg_id, countRdesc_findProg_fle, countRdesc_removeProg_frm, rk, fk]; done) | grind [ValidHidBpf, initHidBpf, findProg, removeProg, countRdesc, NoDupProgId, findProg_mem, findProg_none, findProg_isNone, findProg_uniq, countRdesc_findProg_le, countRdesc_removeProg, removeProg_len, removeProg_mem, NoDupProgId_removeProg, removeProg_ne, countRdesc_append, NoDupProgId_append, NoDupProgId_cat_progId, findProg_gs, findProg_gn, removeProg_gm, removeProg_gk, removeProg_findProg_gl, countRdesc_app_add, removeProg_idn, removeProg_findProg_l, NoDupProgId_ap_id, NoDupProgId_removeProg_id, countRdesc_findProg_fle, countRdesc_removeProg_frm, rk, fk] | (simp [ValidHidBpf, initHidBpf, findProg, removeProg, countRdesc, NoDupProgId, findProg_mem, findProg_none, findProg_isNone, findProg_uniq, countRdesc_findProg_le, countRdesc_removeProg, removeProg_len, removeProg_mem, NoDupProgId_removeProg, removeProg_ne, countRdesc_append, NoDupProgId_append, NoDupProgId_cat_progId, findProg_gs, findProg_gn, removeProg_gm, removeProg_gk, removeProg_findProg_gl, countRdesc_app_add, removeProg_idn, removeProg_findProg_l, NoDupProgId_ap_id, NoDupProgId_removeProg_id, countRdesc_findProg_fle, countRdesc_removeProg_frm, rk, fk]; omega)
theorem reach_ok (maxProgs : Nat) (ops : List HidBpfOp) : ValidHidBpf (runHidBpf (initHidBpf maxProgs) ops) := run_ok ops _ (init_ok maxProgs)
grind_pattern reach_ok => runHidBpf (initHidBpf maxProgs) ops

theorem rz (ops : List HidBpfOp) : ∀ s : HidBpfState, ValidHidBpf s → ValidHidBpf (runHidBpf s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons o r ih => intro s h; exact ih _ (step_ok s o h)
theorem dr (ops : List HidBpfOp) : ∀ s : HidBpfState, s.deviceDisconnected = true → (runHidBpf s ops).deviceDisconnected = true := by
  induction ops with
  | nil => intro s h; exact h
  | cons o r ih => intro s h; exact ih _ (dz s o h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidHidBpf, initHidBpf, findProg, removeProg, countRdesc, NoDupProgId, findProg_mem, findProg_none, findProg_isNone, findProg_uniq, countRdesc_findProg_le, countRdesc_removeProg, removeProg_len, removeProg_mem, NoDupProgId_removeProg, removeProg_ne, countRdesc_append, NoDupProgId_append, NoDupProgId_cat_progId, findProg_gs, findProg_gn, removeProg_gm, removeProg_gk, removeProg_findProg_gl, countRdesc_app_add, removeProg_idn, removeProg_findProg_l, NoDupProgId_ap_id, NoDupProgId_removeProg_id, countRdesc_findProg_fle, countRdesc_removeProg_frm, rk, fk]; done) | grind [ValidHidBpf, initHidBpf, findProg, removeProg, countRdesc, NoDupProgId, findProg_mem, findProg_none, findProg_isNone, findProg_uniq, countRdesc_findProg_le, countRdesc_removeProg, removeProg_len, removeProg_mem, NoDupProgId_removeProg, removeProg_ne, countRdesc_append, NoDupProgId_append, NoDupProgId_cat_progId, findProg_gs, findProg_gn, removeProg_gm, removeProg_gk, removeProg_findProg_gl, countRdesc_app_add, removeProg_idn, removeProg_findProg_l, NoDupProgId_ap_id, NoDupProgId_removeProg_id, countRdesc_findProg_fle, countRdesc_removeProg_frm, rk, fk] | (simp [ValidHidBpf, initHidBpf, findProg, removeProg, countRdesc, NoDupProgId, findProg_mem, findProg_none, findProg_isNone, findProg_uniq, countRdesc_findProg_le, countRdesc_removeProg, removeProg_len, removeProg_mem, NoDupProgId_removeProg, removeProg_ne, countRdesc_append, NoDupProgId_append, NoDupProgId_cat_progId, findProg_gs, findProg_gn, removeProg_gm, removeProg_gk, removeProg_findProg_gl, countRdesc_app_add, removeProg_idn, removeProg_findProg_l, NoDupProgId_ap_id, NoDupProgId_removeProg_id, countRdesc_findProg_fle, countRdesc_removeProg_frm, rk, fk]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHidBpf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findProg, removeProg, countRdesc, NoDupProgId, findProg_mem, findProg_none, findProg_isNone, findProg_uniq, countRdesc_findProg_le, countRdesc_removeProg, removeProg_len, removeProg_mem, NoDupProgId_removeProg, removeProg_ne, countRdesc_append, NoDupProgId_append, NoDupProgId_cat_progId, findProg_gs, findProg_gn, removeProg_gm, removeProg_gk, removeProg_findProg_gl, countRdesc_app_add, removeProg_idn, removeProg_findProg_l, NoDupProgId_ap_id, NoDupProgId_removeProg_id, countRdesc_findProg_fle, countRdesc_removeProg_frm, rk, fk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHidBpf]) <;> (repeat' split) <;> first | rfl | grind [findProg, removeProg, countRdesc, NoDupProgId, findProg_mem, findProg_none, findProg_isNone, findProg_uniq, countRdesc_findProg_le, countRdesc_removeProg, removeProg_len, removeProg_mem, NoDupProgId_removeProg, removeProg_ne, countRdesc_append, NoDupProgId_append, NoDupProgId_cat_progId, findProg_gs, findProg_gn, removeProg_gm, removeProg_gk, removeProg_findProg_gl, countRdesc_app_add, removeProg_idn, removeProg_findProg_l, NoDupProgId_ap_id, NoDupProgId_removeProg_id, countRdesc_findProg_fle, countRdesc_removeProg_frm, rk, fk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHidBpf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findProg, removeProg, countRdesc, NoDupProgId, findProg_mem, findProg_none, findProg_isNone, findProg_uniq, countRdesc_findProg_le, countRdesc_removeProg, removeProg_len, removeProg_mem, NoDupProgId_removeProg, removeProg_ne, countRdesc_append, NoDupProgId_append, NoDupProgId_cat_progId, findProg_gs, findProg_gn, removeProg_gm, removeProg_gk, removeProg_findProg_gl, countRdesc_app_add, removeProg_idn, removeProg_findProg_l, NoDupProgId_ap_id, NoDupProgId_removeProg_id, countRdesc_findProg_fle, countRdesc_removeProg_frm, rk, fk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHidBpf]) <;> (repeat' split) <;> first | rfl | grind [findProg, removeProg, countRdesc, NoDupProgId, findProg_mem, findProg_none, findProg_isNone, findProg_uniq, countRdesc_findProg_le, countRdesc_removeProg, removeProg_len, removeProg_mem, NoDupProgId_removeProg, removeProg_ne, countRdesc_append, NoDupProgId_append, NoDupProgId_cat_progId, findProg_gs, findProg_gn, removeProg_gm, removeProg_gk, removeProg_findProg_gl, countRdesc_app_add, removeProg_idn, removeProg_findProg_l, NoDupProgId_ap_id, NoDupProgId_removeProg_id, countRdesc_findProg_fle, countRdesc_removeProg_frm, rk, fk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHidBpf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findProg, removeProg, countRdesc, NoDupProgId, findProg_mem, findProg_none, findProg_isNone, findProg_uniq, countRdesc_findProg_le, countRdesc_removeProg, removeProg_len, removeProg_mem, NoDupProgId_removeProg, removeProg_ne, countRdesc_append, NoDupProgId_append, NoDupProgId_cat_progId, findProg_gs, findProg_gn, removeProg_gm, removeProg_gk, removeProg_findProg_gl, countRdesc_app_add, removeProg_idn, removeProg_findProg_l, NoDupProgId_ap_id, NoDupProgId_removeProg_id, countRdesc_findProg_fle, countRdesc_removeProg_frm, rk, fk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHidBpf]) <;> (repeat' split) <;> first | rfl | grind [findProg, removeProg, countRdesc, NoDupProgId, findProg_mem, findProg_none, findProg_isNone, findProg_uniq, countRdesc_findProg_le, countRdesc_removeProg, removeProg_len, removeProg_mem, NoDupProgId_removeProg, removeProg_ne, countRdesc_append, NoDupProgId_append, NoDupProgId_cat_progId, findProg_gs, findProg_gn, removeProg_gm, removeProg_gk, removeProg_findProg_gl, countRdesc_app_add, removeProg_idn, removeProg_findProg_l, NoDupProgId_ap_id, NoDupProgId_removeProg_id, countRdesc_findProg_fle, countRdesc_removeProg_frm, rk, fk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHidBpf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findProg, removeProg, countRdesc, NoDupProgId, findProg_mem, findProg_none, findProg_isNone, findProg_uniq, countRdesc_findProg_le, countRdesc_removeProg, removeProg_len, removeProg_mem, NoDupProgId_removeProg, removeProg_ne, countRdesc_append, NoDupProgId_append, NoDupProgId_cat_progId, findProg_gs, findProg_gn, removeProg_gm, removeProg_gk, removeProg_findProg_gl, countRdesc_app_add, removeProg_idn, removeProg_findProg_l, NoDupProgId_ap_id, NoDupProgId_removeProg_id, countRdesc_findProg_fle, countRdesc_removeProg_frm, rk, fk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHidBpf]) <;> (repeat' split) <;> first | rfl | grind [findProg, removeProg, countRdesc, NoDupProgId, findProg_mem, findProg_none, findProg_isNone, findProg_uniq, countRdesc_findProg_le, countRdesc_removeProg, removeProg_len, removeProg_mem, NoDupProgId_removeProg, removeProg_ne, countRdesc_append, NoDupProgId_append, NoDupProgId_cat_progId, findProg_gs, findProg_gn, removeProg_gm, removeProg_gk, removeProg_findProg_gl, countRdesc_app_add, removeProg_idn, removeProg_findProg_l, NoDupProgId_ap_id, NoDupProgId_removeProg_id, countRdesc_findProg_fle, countRdesc_removeProg_frm, rk, fk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHidBpf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findProg, removeProg, countRdesc, NoDupProgId, findProg_mem, findProg_none, findProg_isNone, findProg_uniq, countRdesc_findProg_le, countRdesc_removeProg, removeProg_len, removeProg_mem, NoDupProgId_removeProg, removeProg_ne, countRdesc_append, NoDupProgId_append, NoDupProgId_cat_progId, findProg_gs, findProg_gn, removeProg_gm, removeProg_gk, removeProg_findProg_gl, countRdesc_app_add, removeProg_idn, removeProg_findProg_l, NoDupProgId_ap_id, NoDupProgId_removeProg_id, countRdesc_findProg_fle, countRdesc_removeProg_frm, rk, fk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHidBpf]) <;> (repeat' split) <;> first | rfl | grind [findProg, removeProg, countRdesc, NoDupProgId, findProg_mem, findProg_none, findProg_isNone, findProg_uniq, countRdesc_findProg_le, countRdesc_removeProg, removeProg_len, removeProg_mem, NoDupProgId_removeProg, removeProg_ne, countRdesc_append, NoDupProgId_append, NoDupProgId_cat_progId, findProg_gs, findProg_gn, removeProg_gm, removeProg_gk, removeProg_findProg_gl, countRdesc_app_add, removeProg_idn, removeProg_findProg_l, NoDupProgId_ap_id, NoDupProgId_removeProg_id, countRdesc_findProg_fle, countRdesc_removeProg_frm, rk, fk]))
  · grind [ValidHidBpf, stepHidBpf, findProg, removeProg, countRdesc, NoDupProgId, findProg_mem, findProg_none, findProg_isNone, findProg_uniq, countRdesc_findProg_le, countRdesc_removeProg, removeProg_len, removeProg_mem, NoDupProgId_removeProg, removeProg_ne, countRdesc_append, NoDupProgId_append, NoDupProgId_cat_progId, findProg_gs, findProg_gn, removeProg_gm, removeProg_gk, removeProg_findProg_gl, countRdesc_app_add, removeProg_idn, removeProg_findProg_l, NoDupProgId_ap_id, NoDupProgId_removeProg_id, countRdesc_findProg_fle, countRdesc_removeProg_frm, rk, fk]
  · grind [ValidHidBpf, stepHidBpf, findProg, removeProg, countRdesc, NoDupProgId, findProg_mem, findProg_none, findProg_isNone, findProg_uniq, countRdesc_findProg_le, countRdesc_removeProg, removeProg_len, removeProg_mem, NoDupProgId_removeProg, removeProg_ne, countRdesc_append, NoDupProgId_append, NoDupProgId_cat_progId, findProg_gs, findProg_gn, removeProg_gm, removeProg_gk, removeProg_findProg_gl, countRdesc_app_add, removeProg_idn, removeProg_findProg_l, NoDupProgId_ap_id, NoDupProgId_removeProg_id, countRdesc_findProg_fle, countRdesc_removeProg_frm, rk, fk]
  · grind [ValidHidBpf, stepHidBpf, findProg, removeProg, countRdesc, NoDupProgId, findProg_mem, findProg_none, findProg_isNone, findProg_uniq, countRdesc_findProg_le, countRdesc_removeProg, removeProg_len, removeProg_mem, NoDupProgId_removeProg, removeProg_ne, countRdesc_append, NoDupProgId_append, NoDupProgId_cat_progId, findProg_gs, findProg_gn, removeProg_gm, removeProg_gk, removeProg_findProg_gl, countRdesc_app_add, removeProg_idn, removeProg_findProg_l, NoDupProgId_ap_id, NoDupProgId_removeProg_id, countRdesc_findProg_fle, countRdesc_removeProg_frm, rk, fk]
  · grind [ValidHidBpf, stepHidBpf, findProg, removeProg, countRdesc, NoDupProgId, findProg_mem, findProg_none, findProg_isNone, findProg_uniq, countRdesc_findProg_le, countRdesc_removeProg, removeProg_len, removeProg_mem, NoDupProgId_removeProg, removeProg_ne, countRdesc_append, NoDupProgId_append, NoDupProgId_cat_progId, findProg_gs, findProg_gn, removeProg_gm, removeProg_gk, removeProg_findProg_gl, countRdesc_app_add, removeProg_idn, removeProg_findProg_l, NoDupProgId_ap_id, NoDupProgId_removeProg_id, countRdesc_findProg_fle, countRdesc_removeProg_frm, rk, fk]
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | (simp_all [runHidBpf]; done)
       | cons op t ih =>
         simp only [runHidBpf] at *
         apply ih <;> (cases op <;> (try simp only [stepHidBpf]) <;> (repeat' split) <;> first | assumption | omega | (simp_all; done) | grind [ValidHidBpf, Option.isSome, findProg, removeProg, countRdesc, NoDupProgId, findProg_mem, findProg_none, findProg_isNone, findProg_uniq, countRdesc_findProg_le, countRdesc_removeProg, removeProg_len, removeProg_mem, NoDupProgId_removeProg, removeProg_ne, countRdesc_append, NoDupProgId_append, NoDupProgId_cat_progId, findProg_gs, findProg_gn, removeProg_gm, removeProg_gk, removeProg_findProg_gl, countRdesc_app_add, removeProg_idn, removeProg_findProg_l, NoDupProgId_ap_id, NoDupProgId_removeProg_id, countRdesc_findProg_fle, countRdesc_removeProg_frm, rk, fk]))
  · rename_i s ops h1 h2
    exact ((rz ops s h1).2.2.2.2.2.1 (dr ops s h2)).1
  · rename_i s ops h1 h2
    exact ((rz ops s h1).2.2.2.2.2.1 (dr ops s h2)).2
  · grind [ValidHidBpf, stepHidBpf, findProg, removeProg, countRdesc, NoDupProgId, findProg_mem, findProg_none, findProg_isNone, findProg_uniq, countRdesc_findProg_le, countRdesc_removeProg, removeProg_len, removeProg_mem, NoDupProgId_removeProg, removeProg_ne, countRdesc_append, NoDupProgId_append, NoDupProgId_cat_progId, findProg_gs, findProg_gn, removeProg_gm, removeProg_gk, removeProg_findProg_gl, countRdesc_app_add, removeProg_idn, removeProg_findProg_l, NoDupProgId_ap_id, NoDupProgId_removeProg_id, countRdesc_findProg_fle, countRdesc_removeProg_frm, rk, fk]
  · grind [ValidHidBpf, stepHidBpf, findProg, removeProg, countRdesc, NoDupProgId, findProg_mem, findProg_none, findProg_isNone, findProg_uniq, countRdesc_findProg_le, countRdesc_removeProg, removeProg_len, removeProg_mem, NoDupProgId_removeProg, removeProg_ne, countRdesc_append, NoDupProgId_append, NoDupProgId_cat_progId, findProg_gs, findProg_gn, removeProg_gm, removeProg_gk, removeProg_findProg_gl, countRdesc_app_add, removeProg_idn, removeProg_findProg_l, NoDupProgId_ap_id, NoDupProgId_removeProg_id, countRdesc_findProg_fle, countRdesc_removeProg_frm, rk, fk]
  · grind [ValidHidBpf, stepHidBpf, findProg, removeProg, countRdesc, NoDupProgId, findProg_mem, findProg_none, findProg_isNone, findProg_uniq, countRdesc_findProg_le, countRdesc_removeProg, removeProg_len, removeProg_mem, NoDupProgId_removeProg, removeProg_ne, countRdesc_append, NoDupProgId_append, NoDupProgId_cat_progId, findProg_gs, findProg_gn, removeProg_gm, removeProg_gk, removeProg_findProg_gl, countRdesc_app_add, removeProg_idn, removeProg_findProg_l, NoDupProgId_ap_id, NoDupProgId_removeProg_id, countRdesc_findProg_fle, countRdesc_removeProg_frm, rk, fk]
  · (simp_all [findProg, removeProg, countRdesc, NoDupProgId, initHidBpf, stepHidBpf, runHidBpf, ValidHidBpf, hidBpfWitnessTrace, findProg_mem, findProg_none, findProg_isNone, findProg_uniq, countRdesc_findProg_le, countRdesc_removeProg, removeProg_len, removeProg_mem, NoDupProgId_removeProg, removeProg_ne, countRdesc_append, NoDupProgId_append, NoDupProgId_cat_progId, findProg_gs, findProg_gn, removeProg_gm, removeProg_gk, removeProg_findProg_gl, countRdesc_app_add, removeProg_idn, removeProg_findProg_l, NoDupProgId_ap_id, NoDupProgId_removeProg_id, countRdesc_findProg_fle, countRdesc_removeProg_frm, rk, fk]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
