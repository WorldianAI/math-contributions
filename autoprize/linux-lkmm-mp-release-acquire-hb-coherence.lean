/-
  AutoPrize (autoprize.org), problem linux-lkmm-mp-release-acquire-hb-coherence
  Accepted 2026-12-31, proof id 60034, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasTs_ex_ts (k : Nat) (l : List WriteEv) : hasTs k l = true ↔ ∃ e ∈ l, e.ts = k := by
  induction l <;> first | grind [hasTs] | grind (splits := 20) [hasTs, Option.isSome]
theorem hasTs_gx (t : Nat) (l : List WriteEv) : hasTs t l = true ↔ ∃ x ∈ l, ((x.ts == t)) := by
  induction l <;> first | grind [hasTs] | grind (splits := 20) [hasTs, Option.isSome]
theorem hasTs_app_or (t : Nat) (l m : List WriteEv) : hasTs t (l ++ m) = (hasTs t l || hasTs t m) := by
  induction l <;> first | grind [hasTs] | grind (splits := 20) [hasTs, Option.isSome]
theorem hasTs_m_hh (k : Nat) (l : List WriteEv) : hasTs k l = false ↔ ∀ e ∈ l, e.ts ≠ k := by
  induction l with
  | nil => simp [hasTs]
  | cons a0 t ih => simp only [hasTs]; first | grind | (split <;> grind)
theorem NoDupTs_n_hh (l : List WriteEv) : (NoDupTs l) ↔ (l.map (·.ts)).Nodup := by
  induction l with
  | nil => simp [NoDupTs]
  | cons a0 t ih => simp only [NoDupTs, List.map_cons, List.nodup_cons, List.mem_map, ih, hasTs_m_hh]; first | done | grind
theorem NoDupTs_ap_id (a : WriteEv) (l : List WriteEv) (h : NoDupTs l) (h2 : ∀ x ∈ l, x.ts ≠ a.ts) : NoDupTs (l ++ [a]) := by
  rw [NoDupTs_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem sm (s : LkmmState) (c : CpuId) (v : View) : (setCpuView s c v).mem = s.mem ∧ (setCpuView s c v).nextTs = s.nextTs := by
  cases c <;> exact ⟨rfl, rfl⟩
theorem hz (x : Nat) (l : List WriteEv) (h : ∀ w ∈ l, w.ts ≠ x) : hasTs x l = false := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [hasTs, ih (fun w hw => h w (by simp [hw])), Bool.or_false]; simpa using h a (by simp)
theorem hy (x : Nat) (l : List WriteEv) (h : hasTs x l = false) (w : WriteEv) (hw : w ∈ l) : w.ts ≠ x := by
  induction l with
  | nil => simp at hw
  | cons a t ih => simp only [hasTs, Bool.or_eq_false_iff] at h; rcases List.mem_cons.1 hw with rfl | hw; simpa using h.1; exact ih h.2 hw
theorem nn (n : Nat) (l : List WriteEv) (a : WriteEv) (h : NoDupTs l) (h2 : ∀ w ∈ l, w.ts < n) (h3 : a.ts = n) : NoDupTs (l ++ [a]) := by
  induction l with
  | nil => exact ⟨rfl, trivial⟩
  | cons b t ih =>
    refine ⟨hz _ _ (fun w hw => ?_), ih h.2 (fun w hw => h2 w (by simp [hw]))⟩
    have hw : w ∈ t ++ [a] := hw
    rcases List.mem_append.1 hw with hw | hw
    · exact hy _ _ h.1 w hw
    · rw [List.mem_singleton.1 hw]; have := h2 b (by simp); omega
theorem ns (s : LkmmState) (c : CpuId) (v : View) (a : WriteEv) (x y : Nat) (h : NoDupTs s.mem) (h2 : ∀ w ∈ s.mem, w.ts < s.nextTs) (h3 : a.ts = s.nextTs) : NoDupTs (setCpuView { s with mem := s.mem ++ [a], nextTs := s.nextTs + 1, writeTotal := x, releaseTotal := y } c v).mem := by
  rw [(sm _ _ _).1]; exact nn _ _ _ h h2 h3
--nohint hz
--nohint hy
--nohint nn
theorem mv (v : View) (l m : Loc) (n : Nat) (h : getView v l ≤ n) : getView v m ≤ getView (setView v l n) m := by
  cases l <;> cases m <;> simp only [getView, setView] at h ⊢ <;> omega
theorem jv (a b : View) (m : Loc) : getView a m ≤ getView (joinView a b) m := by
  cases m <;> simp only [getView, joinView] <;> omega
theorem sv (s t : LkmmState) (c d : CpuId) (m : Loc) (v : View) (h0 : t.view0 = s.view0) (h1 : t.view1 = s.view1) (hv : ∀ l, getView (getCpuView s c) l ≤ getView v l) : getView (getCpuView s d) m ≤ getView (getCpuView (setCpuView t c v) d) m := by
  cases c <;> cases d <;> first | exact hv m | (show getView s.view0 m ≤ getView t.view0 m; rw [h0]; exact Nat.le_refl _) | (show getView s.view1 m ≤ getView t.view1 m; rw [h1]; exact Nat.le_refl _) | exact Nat.le_of_eq (by simp only [getCpuView, setCpuView, h0]) | exact Nat.le_of_eq (by simp only [getCpuView, setCpuView, h1])
theorem lv (s : LkmmState) (h : ValidLkmm s) (c : CpuId) (l : Loc) : getView (getCpuView s c) l ≤ s.nextTs := by
  obtain ⟨_, _, _, a, b, d, e, _⟩ := h; cases c <;> cases l <;> simp only [getView, getCpuView] <;> omega
theorem vs (s : LkmmState) (h : ValidLkmm s) (op : LkmmOp) (d : CpuId) (m : Loc) : getView (getCpuView s d) m ≤ getView (getCpuView (stepLkmm s op) d) m := by
  cases op with
  | writeOnce c l n => exact sv s _ c d m _ rfl rfl (fun x => mv _ _ _ _ (lv s h c l))
  | storeRelease c l n => exact sv s _ c d m _ rfl rfl (fun x => mv _ _ _ _ (lv s h c l))
  | readOnce c l n => simp only [stepLkmm]; split
                      · cases d <;> exact Nat.le_refl _
                      · split
                        · rename_i g; exact sv s _ c d m _ rfl rfl (fun x => mv _ _ _ _ (of_decide_eq_true g))
                        · cases d <;> exact Nat.le_refl _
  | loadAcquire c l n => simp only [stepLkmm]; split
                         · cases d <;> exact Nat.le_refl _
                         · split
                           · rename_i g; refine sv s _ c d m _ rfl rfl (fun x => ?_); split
                             · exact Nat.le_trans (mv _ _ _ _ (of_decide_eq_true g)) (jv _ _ _)
                             · exact mv _ _ _ _ (of_decide_eq_true g)
                           · cases d <;> exact Nat.le_refl _
def Mo (s t : LkmmState) : Prop := s.writeTotal ≤ t.writeTotal ∧ s.releaseTotal ≤ t.releaseTotal ∧ s.readTotal ≤ t.readTotal ∧ s.acquireTotal ≤ t.acquireTotal ∧ s.cohRejectTotal ≤ t.cohRejectTotal
theorem mm (s t : LkmmState) (c : CpuId) (v : View) (h : Mo s t) : Mo s (setCpuView t c v) := by cases c <;> exact h
theorem ms (s : LkmmState) (op : LkmmOp) : Mo s (stepLkmm s op) := by
  cases op <;> simp only [stepLkmm] <;> (repeat' split) <;> first | (apply mm; simp [Mo]; done) | (simp [Mo]; done)
theorem mrr (ops : List LkmmOp) : ∀ s, Mo s (runLkmm s ops) := by
  induction ops with
  | nil => intro s; simp [runLkmm, Mo]
  | cons o r ih => intro s; have a := ms s o; have b := ih (stepLkmm s o); simp only [runLkmm]; unfold Mo at a b ⊢; omega

theorem step_ok (s : LkmmState) (op : LkmmOp) (h : ValidLkmm s) : ValidLkmm (stepLkmm s op) := by
  have hv0 := h
  simp only [ValidLkmm] at h
  cases op <;> (try simp only [stepLkmm]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidLkmm]); (repeat' apply And.intro) <;> first | omega | grind [ValidLkmm, zeroView, getView, setView, joinView, hasTs, NoDupTs, lookupWrite, getCpuView, setCpuView, hasTs_ex_ts, hasTs_gx, hasTs_app_or, NoDupTs_ap_id, sm, ns, mv, jv, sv, lv, vs, mm, ms, mrr] | grind (splits := 20) [ValidLkmm, Option.isSome, zeroView, getView, setView, joinView, hasTs, NoDupTs, lookupWrite, getCpuView, setCpuView, hasTs_ex_ts, hasTs_gx, hasTs_app_or, NoDupTs_ap_id, sm, ns, mv, jv, sv, lv, vs, mm, ms, mrr, cases CpuId, cases Loc] | (simp_all; done) | ((cases hq0 : s.lastRead) <;> simp_all [Option.isSome] <;> grind [ValidLkmm, zeroView, getView, setView, joinView, hasTs, NoDupTs, lookupWrite, getCpuView, setCpuView, hasTs_ex_ts, hasTs_gx, hasTs_app_or, NoDupTs_ap_id, sm, ns, mv, jv, sv, lv, vs, mm, ms, mrr, cases CpuId, cases Loc]) | ((cases hq0 : s.lastRead) <;> grind [ValidLkmm, Option.isSome, zeroView, getView, setView, joinView, hasTs, NoDupTs, lookupWrite, getCpuView, setCpuView, hasTs_ex_ts, hasTs_gx, hasTs_app_or, NoDupTs_ap_id, sm, ns, mv, jv, sv, lv, vs, mm, ms, mrr, cases CpuId, cases Loc]) | (simp_all [Option.isSome]; grind [zeroView, getView, setView, joinView, hasTs, NoDupTs, lookupWrite, getCpuView, setCpuView, hasTs_ex_ts, hasTs_gx, hasTs_app_or, NoDupTs_ap_id, sm, ns, mv, jv, sv, lv, vs, mm, ms, mrr]) | grind (splits := 25) (ematch := 10) [ValidLkmm, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, zeroView, getView, setView, joinView, hasTs, NoDupTs, lookupWrite, getCpuView, setCpuView, hasTs_ex_ts, hasTs_gx, hasTs_app_or, NoDupTs_ap_id, sm, ns, mv, jv, sv, lv, vs, mm, ms, mrr, cases CpuId, cases Loc]))
theorem run_ok (ops : List LkmmOp) : ∀ s, ValidLkmm s → ValidLkmm (runLkmm s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidLkmm (initLkmm ) := by
  first | (simp [ValidLkmm, initLkmm, zeroView, getView, setView, joinView, hasTs, NoDupTs, lookupWrite, getCpuView, setCpuView, hasTs_ex_ts, hasTs_gx, hasTs_app_or, NoDupTs_ap_id, sm, ns, mv, jv, sv, lv, vs, mm, ms, mrr]; done) | grind [ValidLkmm, initLkmm, zeroView, getView, setView, joinView, hasTs, NoDupTs, lookupWrite, getCpuView, setCpuView, hasTs_ex_ts, hasTs_gx, hasTs_app_or, NoDupTs_ap_id, sm, ns, mv, jv, sv, lv, vs, mm, ms, mrr] | (simp [ValidLkmm, initLkmm, zeroView, getView, setView, joinView, hasTs, NoDupTs, lookupWrite, getCpuView, setCpuView, hasTs_ex_ts, hasTs_gx, hasTs_app_or, NoDupTs_ap_id, sm, ns, mv, jv, sv, lv, vs, mm, ms, mrr]; omega)
theorem reach_ok  (ops : List LkmmOp) : ValidLkmm (runLkmm (initLkmm ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runLkmm (initLkmm ) ops

theorem vr (ops : List LkmmOp) (d : CpuId) (m : Loc) : ∀ s, ValidLkmm s → getView (getCpuView s d) m ≤ getView (getCpuView (runLkmm s ops) d) m := by
  induction ops with
  | nil => intro s _; exact Nat.le_refl _
  | cons o r ih => intro s h; exact Nat.le_trans (vs s h o d m) (ih _ (step_ok s o h))

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidLkmm, initLkmm, zeroView, getView, setView, joinView, hasTs, NoDupTs, lookupWrite, getCpuView, setCpuView, hasTs_ex_ts, hasTs_gx, hasTs_app_or, NoDupTs_ap_id, sm, ns, mv, jv, sv, lv, vs, mm, ms, mrr]; done) | grind [ValidLkmm, initLkmm, zeroView, getView, setView, joinView, hasTs, NoDupTs, lookupWrite, getCpuView, setCpuView, hasTs_ex_ts, hasTs_gx, hasTs_app_or, NoDupTs_ap_id, sm, ns, mv, jv, sv, lv, vs, mm, ms, mrr] | (simp [ValidLkmm, initLkmm, zeroView, getView, setView, joinView, hasTs, NoDupTs, lookupWrite, getCpuView, setCpuView, hasTs_ex_ts, hasTs_gx, hasTs_app_or, NoDupTs_ap_id, sm, ns, mv, jv, sv, lv, vs, mm, ms, mrr]; omega))
  · rename_i s ops c l h
    exact vr ops c l s h
  · grind [ValidLkmm, stepLkmm, zeroView, getView, setView, joinView, hasTs, NoDupTs, lookupWrite, getCpuView, setCpuView, hasTs_ex_ts, hasTs_gx, hasTs_app_or, NoDupTs_ap_id, sm, ns, mv, jv, sv, lv, vs, mm, ms, mrr]
  · ((try simp only [ValidLkmm, stepLkmm] at *); (repeat' split) <;> grind [Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, zeroView, getView, setView, joinView, hasTs, NoDupTs, lookupWrite, getCpuView, setCpuView, hasTs_ex_ts, hasTs_gx, hasTs_app_or, NoDupTs_ap_id, sm, ns, mv, jv, sv, lv, vs, mm, ms, mrr, cases CpuId, cases Loc])
  · grind [ValidLkmm, stepLkmm, zeroView, getView, setView, joinView, hasTs, NoDupTs, lookupWrite, getCpuView, setCpuView, hasTs_ex_ts, hasTs_gx, hasTs_app_or, NoDupTs_ap_id, sm, ns, mv, jv, sv, lv, vs, mm, ms, mrr]
  · grind [ValidLkmm, stepLkmm, zeroView, getView, setView, joinView, hasTs, NoDupTs, lookupWrite, getCpuView, setCpuView, hasTs_ex_ts, hasTs_gx, hasTs_app_or, NoDupTs_ap_id, sm, ns, mv, jv, sv, lv, vs, mm, ms, mrr]
  · grind [ValidLkmm, stepLkmm, zeroView, getView, setView, joinView, hasTs, NoDupTs, lookupWrite, getCpuView, setCpuView, hasTs_ex_ts, hasTs_gx, hasTs_app_or, NoDupTs_ap_id, sm, ns, mv, jv, sv, lv, vs, mm, ms, mrr]
  · rename_i s ops
    exact (mrr ops s).1
  · rename_i s ops
    exact (mrr ops s).2.1
  · rename_i s ops
    exact (mrr ops s).2.2.1
  · rename_i s ops
    exact (mrr ops s).2.2.2.1
  · rename_i s ops
    exact (mrr ops s).2.2.2.2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
