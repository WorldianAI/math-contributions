/-
  AutoPrize (autoprize.org), problem linux-net-kcm-psock-reserve-unattach-fsm
  Accepted 2026-12-31, proof id 59801, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem noDup_append (l : List Nat) (a : Nat) (h : noDup l) (h2 : a ∉ l) : noDup (l ++ [a]) := by
  induction l <;> first | grind [noDup] | grind (splits := 20) [noDup, Option.isSome]
theorem noDup_app (l : List Nat) (m : List Nat) (h : noDup (l ++ m)) : noDup l := by
  induction l <;> first | grind [noDup] | grind (splits := 20) [noDup, Option.isSome]
theorem noDup_cat (l m : List Nat) : noDup (l ++ m) ↔ noDup l ∧ noDup m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDup] | grind (splits := 20) [noDup, Option.isSome]
theorem noDup_nap (l m : List Nat) : noDup (l ++ m) ↔ noDup l ∧ noDup m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [noDup] | grind (splits := 20) [noDup, Option.isSome]
theorem noDup_nfi (p : Nat → Bool) (l : List Nat) (h : noDup l) : noDup (l.filter p) := by
  induction l <;> first | grind [noDup, List.mem_filter, List.filter_cons] | grind (splits := 20) [noDup, List.mem_filter, List.filter_cons, Option.isSome]
theorem noDup_ner (x : Nat) (l : List Nat) (h : noDup l) : noDup (l.erase x) := by
  induction l <;> first | grind [noDup, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [noDup, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem noDup_nfl (k : Nat) (l : List Nat) (h : noDup l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [noDup, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [noDup, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem noDup_n_hh (l : List Nat) : (noDup l) ↔ l.Nodup := by
  induction l with
  | nil => simp [noDup]
  | cons a0 t ih => first | (simp only [noDup, List.nodup_cons, ih]; done) | grind [noDup, List.nodup_cons]
--w131
theorem nd (l : List Nat) : noDup l ↔ l.Nodup := by
  induction l with
  | nil => simp [noDup]
  | cons a t ih => rw [List.nodup_cons, ← ih]; exact Iff.rfl
theorem am (l m : List Nat) : allMem l m ↔ ∀ x ∈ l, x ∈ m := by
  induction l with
  | nil => simp [allMem]
  | cons a t ih => simp only [allMem, ih, List.forall_mem_cons]
theorem sl (l m : List Nat) (h : l.Nodup) (h1 : ∀ x ∈ l, x ∈ m) : l.length ≤ m.length := by
  induction l generalizing m with
  | nil => exact Nat.zero_le _
  | cons a t ih => rw [List.nodup_cons] at h; have ha := h1 a (by simp)
                   have q := ih (m.erase a) h.2 (fun x hx => (List.mem_erase_of_ne (fun (e : x = a) => h.1 (e ▸ hx))).2 (h1 x (by simp [hx])))
                   rw [List.length_erase_of_mem ha] at q; have := List.length_pos_of_mem ha; simp only [List.length_cons]; omega
theorem mkv (s t : KcmState) (h1 : 1 ≤ t.maxPsocks) (h2 : t.maxPsocks ≤ 256) (h3 : t.psocks.length ≤ t.maxPsocks) (h4 : t.psocks.Nodup) (h5 : t.reserved.Nodup) (h6 : ∀ x ∈ t.reserved, x ∈ t.psocks) (h7 : t.psocksAttached = t.psocks.length + t.psocksUnattached) (h8 : t.txReservedTotal = t.reserved.length + t.txCompletedTotal) : ValidKcm t :=
  ⟨h1, h2, h3, (nd _).2 h4, (nd _).2 h5, (am _ _).2 h6, sl _ _ h5 h6, h7, h8⟩
theorem v1 (s : KcmState) (k : Nat) (h : ValidKcm s) (e : ¬ (!s.muxAlive || s.psocks.contains k) = true) (e1 : ¬ s.maxPsocks ≤ s.psocks.length) : ValidKcm { s with psocks := k :: s.psocks, psocksAttached := s.psocksAttached + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h; simp at e; rw [nd] at b4 b5; rw [am] at b6
  exact mkv s _ b1 b2 (by simp only [List.length_cons]; omega) (List.nodup_cons.2 ⟨e.2, b4⟩) b5 (fun x hx => by simp [b6 x hx]) (by simp only [List.length_cons]; omega) b9
theorem v2 (s : KcmState) (k : Nat) (h : ValidKcm s) (e : ¬ (!s.psocks.contains k) = true) (e1 : ¬ s.reserved.contains k = true) : ValidKcm { s with psocks := s.psocks.erase k, psocksUnattached := s.psocksUnattached + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h; simp at e e1; rw [nd] at b4 b5; rw [am] at b6
  have q := List.length_erase_of_mem e; have := List.length_pos_of_mem e
  exact mkv s _ b1 b2 (by dsimp only; omega) (b4.erase k) b5 (fun x hx => (List.mem_erase_of_ne (fun (g : x = k) => e1 (g ▸ hx))).2 (b6 x hx)) (by dsimp only; omega) b9
theorem v3 (s : KcmState) (k : Nat) (h : ValidKcm s) (e : ¬ (!s.muxAlive || !s.psocks.contains k) = true) (e1 : ¬ s.reserved.contains k = true) : ValidKcm { s with reserved := k :: s.reserved, txReservedTotal := s.txReservedTotal + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h; simp at e e1; rw [nd] at b4 b5; rw [am] at b6
  exact mkv s _ b1 b2 b3 b4 (List.nodup_cons.2 ⟨e1, b5⟩) (fun x hx => (List.mem_cons.1 hx).elim (fun g => g ▸ e.2) (b6 x)) b8 (by simp only [List.length_cons]; omega)
theorem v4 (s : KcmState) (k : Nat) (h : ValidKcm s) (e : ¬ (!s.reserved.contains k) = true) : ValidKcm { s with reserved := s.reserved.erase k, txCompletedTotal := s.txCompletedTotal + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h; simp at e; rw [nd] at b4 b5; rw [am] at b6
  have q := List.length_erase_of_mem e; have := List.length_pos_of_mem e
  exact mkv s _ b1 b2 b3 b4 (b5.erase k) (fun x hx => b6 x (List.mem_of_mem_erase hx)) b8 (by dsimp only; omega)
--stepalt have q := v1 s _ hv0 (by assumption) (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v2 s _ hv0 (by assumption) (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v3 s _ hv0 (by assumption) (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v4 s _ hv0 (by assumption); first | exact q.1 | exact q.2

--nohint nd
--nohint am
--nohint sl
--nohint mkv
--nohint v1
--nohint v2
--nohint v3
--nohint v4
--genstep
theorem step_ok (s : KcmState) (op : KcmOp) (h : ValidKcm s) : ValidKcm (stepKcm s op) := by
  have hv0 := h
  cases op <;> (try simp only [stepKcm]) <;> (repeat' split) <;> first | exact hv0 | (exact v1 s _ hv0 (by assumption) (by assumption)) | (exact v2 s _ hv0 (by assumption) (by assumption)) | (exact v3 s _ hv0 (by assumption) (by assumption)) | (exact v4 s _ hv0 (by assumption)) | (simp only [ValidKcm] at h ⊢; (repeat' (with_reducible apply And.intro)) <;> first | (assumption) | omega | (simp_all; done) | (simp_all; omega) | grind [noDup, allMem] | simp_all [noDup, allMem] | skip)
--endgenstep


theorem run_ok (ops : List KcmOp) : ∀ s, ValidKcm s → ValidKcm (runKcm s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) : ValidKcm (initKcm cap) := by
  first | (simp [ValidKcm, initKcm, noDup, allMem, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]; done) | grind [ValidKcm, initKcm, noDup, allMem, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl] | (simp [ValidKcm, initKcm, noDup, allMem, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]; omega)
theorem reach_ok (cap : Nat) (ops : List KcmOp) : ValidKcm (runKcm (initKcm cap) ops) := run_ok ops _ (init_ok cap)
grind_pattern reach_ok => runKcm (initKcm cap) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidKcm, initKcm, noDup, allMem, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]; done) | grind [ValidKcm, initKcm, noDup, allMem, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl] | (simp [ValidKcm, initKcm, noDup, allMem, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]; omega))
  · (simp_all [noDup, allMem, initKcm, stepKcm, runKcm, ValidKcm, kcmWitnessOps, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]; done)
  · (simp_all [noDup, allMem, initKcm, stepKcm, runKcm, ValidKcm, kcmWitnessOps, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]; done)
  · (simp_all [noDup, allMem, initKcm, stepKcm, runKcm, ValidKcm, kcmWitnessOps, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]; done)
  · (simp_all [noDup, allMem, initKcm, stepKcm, runKcm, ValidKcm, kcmWitnessOps, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]; done)
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runKcm, noDup, allMem, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]
       | cons op t ih =>
         simp only [runKcm] at *
         have h1 := ih (stepKcm s op)
         cases op <;> simp only [stepKcm] at * <;> (repeat' split at *) <;> first | omega | grind [ValidKcm, noDup, allMem, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runKcm, noDup, allMem, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]
       | cons op t ih =>
         simp only [runKcm] at *
         have h1 := ih (stepKcm s op)
         cases op <;> simp only [stepKcm] at * <;> (repeat' split at *) <;> first | omega | grind [ValidKcm, noDup, allMem, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runKcm, noDup, allMem, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]
       | cons op t ih =>
         simp only [runKcm] at *
         have h1 := ih (stepKcm s op)
         cases op <;> simp only [stepKcm] at * <;> (repeat' split at *) <;> first | omega | grind [ValidKcm, noDup, allMem, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl])
  · (simp_all [noDup, allMem, initKcm, stepKcm, runKcm, ValidKcm, kcmWitnessOps, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]; done)
  · (simp_all [noDup, allMem, initKcm, stepKcm, runKcm, ValidKcm, kcmWitnessOps, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKcm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [noDup, allMem, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKcm]) <;> (repeat' split) <;> first | rfl | grind [noDup, allMem, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKcm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [noDup, allMem, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKcm]) <;> (repeat' split) <;> first | rfl | grind [noDup, allMem, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKcm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [noDup, allMem, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKcm]) <;> (repeat' split) <;> first | rfl | grind [noDup, allMem, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKcm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [noDup, allMem, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKcm]) <;> (repeat' split) <;> first | rfl | grind [noDup, allMem, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKcm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [noDup, allMem, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKcm]) <;> (repeat' split) <;> first | rfl | grind [noDup, allMem, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKcm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [noDup, allMem, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKcm]) <;> (repeat' split) <;> first | rfl | grind [noDup, allMem, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKcm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [noDup, allMem, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKcm]) <;> (repeat' split) <;> first | rfl | grind [noDup, allMem, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]))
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
