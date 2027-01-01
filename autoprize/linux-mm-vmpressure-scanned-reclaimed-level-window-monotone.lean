/-
  AutoPrize (autoprize.org), problem linux-mm-vmpressure-scanned-reclaimed-level-window-monotone
  Accepted 2026-12-31, proof id 61187, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findListener_mem (k : Nat) (l : List VmpListener) (e : VmpListener) (h : findListener k l = some e) : e ∈ l ∧ e.lid = k := by
  induction l <;> first | grind [findListener] | grind (splits := 20) [findListener, Option.isSome]
theorem findListener_none (k : Nat) (l : List VmpListener) (h : findListener k l = none) : ∀ e ∈ l, e.lid ≠ k := by
  induction l <;> first | grind [findListener] | grind (splits := 20) [findListener, Option.isSome]
theorem findListener_isNone (k : Nat) (l : List VmpListener) (h : (findListener k l).isSome = false) : findListener k l = none := by
  induction l <;> first | grind [findListener, Option.isSome] | grind (splits := 20) [findListener, Option.isSome, Option.isSome]
theorem sumEventScanned_append (l m : List VmpEvent) : sumEventScanned (l ++ m) = sumEventScanned l + sumEventScanned m := by
  induction l <;> first | grind [sumEventScanned] | grind (splits := 20) [sumEventScanned, Option.isSome]
theorem sumEventReclaimed_append (l m : List VmpEvent) : sumEventReclaimed (l ++ m) = sumEventReclaimed l + sumEventReclaimed m := by
  induction l <;> first | grind [sumEventReclaimed] | grind (splits := 20) [sumEventReclaimed, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem notifyListeners_len_le (lvl : VmpLevel) (l : List VmpListener) : (notifyListeners lvl l).length ≤ l.length := by
  induction l <;> first | grind [notifyListeners] | grind (splits := 20) [notifyListeners, Option.isSome]
theorem notifyListeners_len_eq (lvl : VmpLevel) (l : List VmpListener) : (notifyListeners lvl l).length = l.length := by
  induction l <;> first | grind [notifyListeners] | grind (splits := 20) [notifyListeners, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findListener_gs (lid : Nat) (l : List VmpListener) (x : VmpListener) (h : findListener lid l = some x) : x ∈ l ∧ (x.lid == lid) := by
  induction l <;> first | grind [findListener] | grind (splits := 20) [findListener, Option.isSome]
theorem findListener_gn (lid : Nat) (l : List VmpListener) (h : findListener lid l = none) : ∀ x ∈ l, ¬(x.lid == lid) := by
  induction l <;> first | grind [findListener] | grind (splits := 20) [findListener, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem sumEventScanned_app_add  (l m : List VmpEvent) : sumEventScanned  (l ++ m) = sumEventScanned  l + sumEventScanned  m := by
  induction l <;> first | grind [sumEventScanned] | grind (splits := 20) [sumEventScanned, Option.isSome]
theorem sumEventReclaimed_app_add  (l m : List VmpEvent) : sumEventReclaimed  (l ++ m) = sumEventReclaimed  l + sumEventReclaimed  m := by
  induction l <;> first | grind [sumEventReclaimed] | grind (splits := 20) [sumEventReclaimed, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_lid_ap_id (a : VmpListener) (l : List VmpListener) (h : NoDupNat (l.map (·.lid))) (h2 : ∀ x ∈ l, x.lid ≠ a.lid) : NoDupNat ((l ++ [a]).map (·.lid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem notifyListeners_lid_s_hh (lvl : VmpLevel) (l : List VmpListener) : ((notifyListeners lvl l).map (·.lid)).Sublist (l.map (·.lid)) := by
  induction l with
  | nil => simp [notifyListeners]
  | cons a0 t ih =>
    simp only [notifyListeners, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_lid_notifyListeners_id (lvl : VmpLevel) (l : List VmpListener) (h : NoDupNat (l.map (·.lid))) : NoDupNat ((notifyListeners lvl l).map (·.lid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (notifyListeners_lid_s_hh lvl l)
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
theorem NoDupNat_VmpListener_lid_uq_hh (l : List VmpListener) (hn : NoDupNat (l.map (·.lid))) (x y : VmpListener) (hx : x ∈ l) (hy : y ∈ l) (e : x.lid = y.lid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_VmpListener_lid_ax_hh (l : List VmpListener) (a : VmpListener) (hn : NoDupNat (l.map (·.lid))) (h : ∀ y ∈ l, y.lid ≠ a.lid) : NoDupNat ((l ++ [a]).map (·.lid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem findListener_pk_hh (lid0 : Nat) (l : List VmpListener) (e : VmpListener) (h : findListener lid0 l = some e) : e ∈ l ∧ (e.lid == lid0) := by
  induction l generalizing e with
  | nil => simp [findListener] at h
  | cons a0 t ih => first | grind [findListener] | (simp only [findListener] at h; (repeat' split at h) <;> grind)
grind_pattern findListener_pk_hh => findListener lid0 l, some e
theorem findListener_pk (lid0 : Nat) (l : List VmpListener) (e : VmpListener) (h : findListener lid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findListener] at h
  | cons a0 t ih => first | grind [findListener] | (simp only [findListener] at h; (repeat' split at h) <;> grind)
theorem sumEventScanned_ml_hh  (l : List VmpEvent) (e : VmpEvent) (h : e ∈ l) : sumEventScanned  [e] ≤ sumEventScanned  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumEventScanned]; omega
                    · have := ih g; simp only [sumEventScanned] at *; omega
grind_pattern sumEventScanned_ml_hh => sumEventScanned  l, e ∈ l
theorem sumEventReclaimed_ml_hh  (l : List VmpEvent) (e : VmpEvent) (h : e ∈ l) : sumEventReclaimed  [e] ≤ sumEventReclaimed  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumEventReclaimed]; omega
                    · have := ih g; simp only [sumEventReclaimed] at *; omega
grind_pattern sumEventReclaimed_ml_hh => sumEventReclaimed  l, e ∈ l
--auto
theorem nd (l : List Nat) : NoDupNat l ↔ l.Pairwise (· ≠ ·) := by
  induction l with
  | nil => exact ⟨fun _ => List.Pairwise.nil, fun _ => trivial⟩
  | cons a r ih => exact ⟨fun h => List.Pairwise.cons (fun x m e => h.1 (by rw [e]; exact m)) (ih.1 h.2), fun h => by cases h with | cons a b => exact ⟨fun m => a _ m rfl, ih.2 b⟩⟩
theorem na (l : List Nat) (k : Nat) (h : NoDupNat l) (g : k ∉ l) : NoDupNat (l ++ [k]) :=
  (nd _).2 (List.pairwise_append.2 ⟨(nd _).1 h, List.pairwise_singleton _ _, fun a m b n e => g (by rw [← List.mem_singleton.1 n, ← e]; exact m)⟩)
theorem ns (l r : List Nat) (h : NoDupNat l) (g : r.Sublist l) : NoDupNat r := (nd _).2 (((nd _).1 h).sublist g)
theorem oi {α : Type} (o : Option α) (h : o.isSome = false) : o = none := by
  cases o with
  | none => rfl
  | some x => cases h
theorem gn (i : Nat) (l : List VmpListener) (h : findListener i l = none) : ∀ r ∈ l, r.lid ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [findListener] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List VmpListener) (h : findListener i l = none) : i ∉ l.map (·.lid) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem p1 (s a b : Nat) (h : 0 < s) (g : a ≤ b) : calcPressure s b ≤ calcPressure s a := by
  simp only [calcPressure]; rw [if_neg (by simp; omega)]; split
  · exact Nat.zero_le _
  · rw [if_neg (by simp; omega), if_neg (by omega)]; have : a * 100 / s ≤ b * 100 / s := Nat.div_le_div_right (Nat.mul_le_mul_right _ g); omega
theorem p2 (s t r : Nat) (h : 0 < s) (g : s ≤ t) : calcPressure s r ≤ calcPressure t r := by
  simp only [calcPressure]; rw [if_neg (by simp; omega)]; split
  · exact Nat.zero_le _
  · rw [if_neg (by simp; omega), if_neg (by omega)]; have : r * 100 / t ≤ r * 100 / s := Nat.div_le_div_left g h; omega
theorem lr (a b c d : Nat) (h : calcPressure a b ≤ calcPressure c d) : levelRank (calcLevel a b) ≤ levelRank (calcLevel c d) := by
  have e1 : vmpLevelCritical = 95 := rfl
  have e2 : vmpLevelMed = 60 := rfl
  have K : ∀ x y, levelRank (calcLevel x y) = if calcPressure x y ≥ 95 then levelRank .critical else if calcPressure x y ≥ 60 then levelRank .medium else levelRank .low := fun x y => by
    simp only [calcLevel, e1, e2]; by_cases p : calcPressure x y ≥ 95
    · simp only [p, if_true]
    · by_cases q : calcPressure x y ≥ 60 <;> simp only [p, q, if_true, if_false]
  rw [K, K]; generalize calcPressure a b = p at *; generalize calcPressure c d = q at *
  have r1 : levelRank .low ≤ levelRank .medium := by decide
  have r2 : levelRank .medium ≤ levelRank .critical := by decide
  repeat' split
  all_goals omega
def N (v : VmpLevel) (l : VmpListener) : VmpListener := if levelRank l.threshold ≤ levelRank v then { l with notifiedCount := l.notifiedCount + 1, lastLevel := some v } else l
theorem nm (v : VmpLevel) (l : List VmpListener) : notifyListeners v l = l.map (N v) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [notifyListeners, List.map_cons, ih]; rfl
theorem nl (v : VmpLevel) (x : VmpListener) : (N v x).lid = x.lid := by unfold N; split <;> rfl
theorem mf (l : List VmpListener) (h : NoDupNat (l.map (·.lid))) (d : VmpListener) (m : d ∈ l) : findListener d.lid l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [findListener]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
theorem nd2 (v : VmpLevel) (l : List VmpListener) (h : NoDupNat (l.map (·.lid))) : NoDupNat ((notifyListeners v l).map (·.lid)) := by
  rw [nm, List.map_map, show (fun x : VmpListener => x.lid) ∘ N v = (fun x => x.lid) from funext (nl v)]; exact h
theorem cp (a b : Nat) : calcPressure a b ≤ 100 := by unfold calcPressure; split <;> (try split) <;> first | exact Nat.sub_le _ _ | omega
theorem step_ok (s : VmpState) (o : VmpOp) (h : ValidVmp s) : ValidVmp (stepVmp s o) := by
  have ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases o with
  | registerListener i t =>
    simp only [stepVmp]; split
    · exact h
    · rename_i z; refine ⟨h1, ⟨gk _ _ (oi _ (Bool.eq_false_iff.2 z)), h2⟩, h3, h4, h5, fun l m => ?_⟩; rcases List.mem_cons.1 m with m | m
      · rw [m]; exact ⟨Nat.zero_le _, fun v e => (by cases e)⟩
      · exact h6 l m
  | recordScan a b =>
    simp only [stepVmp]; split
    · exact h
    · exact ⟨h1, h2, by dsimp only; omega, by dsimp only; omega, h5, h6⟩
  | workFn =>
    simp only [stepVmp]; split
    · exact h
    · refine ⟨h1, nd2 _ _ h2, by simp only [sumEventScanned]; omega, by simp only [sumEventReclaimed]; omega, fun e m => ?_, fun l m => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact ⟨by dsimp only; omega, cp _ _, rfl, rfl⟩
        · exact h5 e m
      · dsimp only at m; rw [nm] at m; obtain ⟨x, m, q⟩ := List.mem_map.1 m; have w := h6 x m; rw [← q]; unfold N; split
        · rename_i z; exact ⟨Nat.succ_le_succ w.1, fun v e => by cases e; exact z⟩
        · exact ⟨Nat.le_succ_of_le w.1, w.2⟩
theorem c11 (s : VmpState) (l : VmpListener) (h : ValidVmp s) (a : s.curScanned ≥ s.winSize) (m : l ∈ s.listeners) : findListener l.lid (stepVmp s .workFn).listeners = some (N (calcLevel s.curScanned s.curReclaimed) l) := by
  simp only [stepVmp]; rw [if_neg (by omega)]; dsimp only; rw [← nl (calcLevel s.curScanned s.curReclaimed) l]; exact mf _ (nd2 _ _ h.2.1) _ (by rw [nm]; exact List.mem_map.2 ⟨l, m, rfl⟩)
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint gn
--nohint gk
--nohint p1
--nohint p2
--nohint lr
--nohint N
--nohint nm
--nohint nl
--nohint mf
--nohint nd2
--nohint cp
--nohint c11



theorem run_ok (ops : List VmpOp) : ∀ s, ValidVmp s → ValidVmp (runVmp s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidVmp, initVmp, NoDupNat, levelRank, vmpLevelMed, vmpLevelCritical, calcPressure, calcLevel, findListener, sumEventScanned, sumEventReclaimed, notifyListeners, findListener_mem, findListener_none, findListener_isNone, sumEventScanned_append, sumEventReclaimed_append, NoDupNat_append, notifyListeners_len_le, notifyListeners_len_eq, NoDupNat_app, NoDupNat_cat, findListener_gs, findListener_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumEventScanned_app_add, sumEventReclaimed_app_add, NoDupNat_lid_ap_id, NoDupNat_lid_notifyListeners_id, findListener_pk]; done) | grind [ValidVmp, initVmp, NoDupNat, levelRank, vmpLevelMed, vmpLevelCritical, calcPressure, calcLevel, findListener, sumEventScanned, sumEventReclaimed, notifyListeners, findListener_mem, findListener_none, findListener_isNone, sumEventScanned_append, sumEventReclaimed_append, NoDupNat_append, notifyListeners_len_le, notifyListeners_len_eq, NoDupNat_app, NoDupNat_cat, findListener_gs, findListener_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumEventScanned_app_add, sumEventReclaimed_app_add, NoDupNat_lid_ap_id, NoDupNat_lid_notifyListeners_id, findListener_pk] | (simp [ValidVmp, initVmp, NoDupNat, levelRank, vmpLevelMed, vmpLevelCritical, calcPressure, calcLevel, findListener, sumEventScanned, sumEventReclaimed, notifyListeners, findListener_mem, findListener_none, findListener_isNone, sumEventScanned_append, sumEventReclaimed_append, NoDupNat_append, notifyListeners_len_le, notifyListeners_len_eq, NoDupNat_app, NoDupNat_cat, findListener_gs, findListener_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumEventScanned_app_add, sumEventReclaimed_app_add, NoDupNat_lid_ap_id, NoDupNat_lid_notifyListeners_id, findListener_pk]; omega))
  · rename_i a b; exact p1 _ _ _ a b
  · rename_i a b; exact lr _ _ _ _ (p1 _ _ _ a b)
  · rename_i a b; exact p2 _ _ _ a b
  · rename_i a b; exact lr _ _ _ _ (p2 _ _ _ a b)
  · (simp_all [NoDupNat, levelRank, vmpLevelMed, vmpLevelCritical, calcPressure, calcLevel, findListener, sumEventScanned, sumEventReclaimed, notifyListeners, initVmp, stepVmp, runVmp, ValidVmp, vmpWitness, findListener_mem, findListener_none, findListener_isNone, sumEventScanned_append, sumEventReclaimed_append, NoDupNat_append, notifyListeners_len_le, notifyListeners_len_eq, NoDupNat_app, NoDupNat_cat, findListener_gs, findListener_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumEventScanned_app_add, sumEventReclaimed_app_add, NoDupNat_lid_ap_id, NoDupNat_lid_notifyListeners_id, findListener_pk]; done)
  · (simp_all [NoDupNat, levelRank, vmpLevelMed, vmpLevelCritical, calcPressure, calcLevel, findListener, sumEventScanned, sumEventReclaimed, notifyListeners, initVmp, stepVmp, runVmp, ValidVmp, vmpWitness, findListener_mem, findListener_none, findListener_isNone, sumEventScanned_append, sumEventReclaimed_append, NoDupNat_append, notifyListeners_len_le, notifyListeners_len_eq, NoDupNat_app, NoDupNat_cat, findListener_gs, findListener_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumEventScanned_app_add, sumEventReclaimed_app_add, NoDupNat_lid_ap_id, NoDupNat_lid_notifyListeners_id, findListener_pk]; done)
  · (simp_all [NoDupNat, levelRank, vmpLevelMed, vmpLevelCritical, calcPressure, calcLevel, findListener, sumEventScanned, sumEventReclaimed, notifyListeners, initVmp, stepVmp, runVmp, ValidVmp, vmpWitness, findListener_mem, findListener_none, findListener_isNone, sumEventScanned_append, sumEventReclaimed_append, NoDupNat_append, notifyListeners_len_le, notifyListeners_len_eq, NoDupNat_app, NoDupNat_cat, findListener_gs, findListener_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumEventScanned_app_add, sumEventReclaimed_app_add, NoDupNat_lid_ap_id, NoDupNat_lid_notifyListeners_id, findListener_pk]; done)
  · grind [ValidVmp, stepVmp, NoDupNat, levelRank, vmpLevelMed, vmpLevelCritical, calcPressure, calcLevel, findListener, sumEventScanned, sumEventReclaimed, notifyListeners, findListener_mem, findListener_none, findListener_isNone, sumEventScanned_append, sumEventReclaimed_append, NoDupNat_append, notifyListeners_len_le, notifyListeners_len_eq, NoDupNat_app, NoDupNat_cat, findListener_gs, findListener_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumEventScanned_app_add, sumEventReclaimed_app_add, NoDupNat_lid_ap_id, NoDupNat_lid_notifyListeners_id, findListener_pk]
  · grind [ValidVmp, stepVmp, NoDupNat, levelRank, vmpLevelMed, vmpLevelCritical, calcPressure, calcLevel, findListener, sumEventScanned, sumEventReclaimed, notifyListeners, findListener_mem, findListener_none, findListener_isNone, sumEventScanned_append, sumEventReclaimed_append, NoDupNat_append, notifyListeners_len_le, notifyListeners_len_eq, NoDupNat_app, NoDupNat_cat, findListener_gs, findListener_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumEventScanned_app_add, sumEventReclaimed_app_add, NoDupNat_lid_ap_id, NoDupNat_lid_notifyListeners_id, findListener_pk]
  · grind [ValidVmp, stepVmp, NoDupNat, levelRank, vmpLevelMed, vmpLevelCritical, calcPressure, calcLevel, findListener, sumEventScanned, sumEventReclaimed, notifyListeners, findListener_mem, findListener_none, findListener_isNone, sumEventScanned_append, sumEventReclaimed_append, NoDupNat_append, notifyListeners_len_le, notifyListeners_len_eq, NoDupNat_app, NoDupNat_cat, findListener_gs, findListener_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumEventScanned_app_add, sumEventReclaimed_app_add, NoDupNat_lid_ap_id, NoDupNat_lid_notifyListeners_id, findListener_pk]
  · rename_i a b c; refine ⟨_, c11 _ _ a b c, fun k => ?_, fun k => ?_⟩
    · unfold N; rw [if_pos k]; exact ⟨rfl, rfl⟩
    · unfold N; rw [if_neg (Nat.not_le.2 k)]; exact ⟨rfl, rfl⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
