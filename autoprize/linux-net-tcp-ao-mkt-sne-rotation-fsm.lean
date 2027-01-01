/-
  AutoPrize (autoprize.org), problem linux-net-tcp-ao-mkt-sne-rotation-fsm
  Accepted 2026-12-31, proof id 60168, first solver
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
--auto
theorem er_nd (x : Nat) (l : List Nat) (h : noDup l) : noDup (l.erase x) := by
  induction l <;> grind [noDup, List.erase_cons, List.mem_of_mem_erase]
theorem two (x y : Nat) (l : List Nat) (h : x ∈ l) (h2 : y ∈ l) (h3 : ¬x = y) : 2 ≤ l.length := by
  cases l with
  | nil => simp at h
  | cons a t => cases t <;> simp_all
theorem erm (x y : Nat) (l : List Nat) (h : y ∈ l) (h3 : ¬x = y) : y ∈ l.erase x :=
  (List.mem_erase_of_ne (Ne.symm h3)).2 h

theorem ncon (k : Nat) (l : List Nat) (h : ¬ l.contains k = true) : k ∉ l := by simpa using h
theorem ycon (k : Nat) (l : List Nat) (h : ¬ (!l.contains k) = true) : k ∈ l := by simpa using h
theorem adv (a d : Nat) (h : a < seqMod) (c : seqMod ≤ a + d % seqHalf) : a + d % seqHalf - seqMod < seqMod := by
  have b : d % seqHalf < seqHalf := Nat.mod_lt _ (by unfold seqHalf; exact Nat.two_pow_pos 31)
  have e : seqMod = seqHalf + seqHalf := by decide
  rw [e] at h c ⊢; omega
theorem step_ok (s : TcpAoState) (op : TcpAoOp) (h : ValidTcpAo s) : ValidTcpAo (stepTcpAo s op) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  cases op with
  | addKey k =>
    unfold stepTcpAo; dsimp only; split
    · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    · rename_i c; split
      · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      · rename_i d; exact ⟨h1, h2, Nat.succ_le_succ (Nat.zero_le _), Nat.lt_of_not_le c, ⟨ncon _ _ d, h5⟩, List.mem_cons_of_mem _ h6, List.mem_cons_of_mem _ h7, by show s.keysAdded + 1 = s.keys.length + 1 + s.keysDeleted; omega, h9⟩
  | delKey k =>
    unfold stepTcpAo; dsimp only; split
    · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    · rename_i c; split
      · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      · rename_i d; have m := ycon _ _ c; have e := List.length_erase_of_mem m; have d1 : ¬ k = s.currentKey := fun q => d (by simp [q]); have d2 : ¬ k = s.rnextKey := fun q => d (by simp [q])
        have t := two k _ _ m h6 d1
        exact ⟨h1, h2, by show 1 ≤ (s.keys.erase k).length; omega, by show (s.keys.erase k).length ≤ s.maxKeys; omega, er_nd _ _ h5, erm _ _ _ h6 d1, erm _ _ _ h7 d2, by show s.keysAdded = (s.keys.erase k).length + (s.keysDeleted + 1); omega, h9⟩
  | setEstablished => unfold stepTcpAo; dsimp only; split <;> exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  | rotateRnext k =>
    unfold stepTcpAo; dsimp only; split
    · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    · rename_i c; exact ⟨h1, h2, h3, h4, h5, h6, ycon _ _ c, h8, h9⟩
  | peerSwitchToRnext =>
    unfold stepTcpAo; dsimp only; split
    · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    · exact ⟨h1, h2, h3, h4, h5, h7, h7, h8, h9⟩
  | advanceSndUna d =>
    unfold stepTcpAo; dsimp only; split
    · rename_i c; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, adv _ _ h9 c⟩
    · rename_i c; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, Nat.lt_of_not_le c⟩

theorem exq (s : TcpAoState) (d : Nat) : extSeq (stepTcpAo s (.advanceSndUna d)).sne (stepTcpAo s (.advanceSndUna d)).sndUna = extSeq s.sne s.sndUna + d % seqHalf := by
  simp only [stepTcpAo]; split
  · simp only [extSeq, Nat.add_mul, Nat.one_mul]; omega
  · simp only [extSeq]; omega
theorem exm (ops : List TcpAoOp) : ∀ s : TcpAoState, extSeq s.sne s.sndUna ≤ extSeq (runTcpAo s ops).sne (runTcpAo s ops).sndUna := by
  induction ops with
  | nil => intro s; exact Nat.le_refl _
  | cons a t ih =>
    intro s; refine Nat.le_trans ?_ (ih _); cases a with
    | advanceSndUna d => rw [exq]; exact Nat.le_add_right _ _
    | _ => simp only [stepTcpAo] <;> (repeat' split) <;> exact Nat.le_refl _
--nohint exq
--nohint exm



theorem run_ok (ops : List TcpAoOp) : ∀ s, ValidTcpAo s → ValidTcpAo (runTcpAo s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap initKey : Nat) : ValidTcpAo (initTcpAo cap initKey) := by
  first | (simp [ValidTcpAo, initTcpAo, seqMod, seqHalf, noDup, extSeq, tcpAoComputeSne, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, two, erm, ncon, ycon, adv]; done) | grind [ValidTcpAo, initTcpAo, seqMod, seqHalf, noDup, extSeq, tcpAoComputeSne, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, two, erm, ncon, ycon, adv] | (simp [ValidTcpAo, initTcpAo, seqMod, seqHalf, noDup, extSeq, tcpAoComputeSne, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, two, erm, ncon, ycon, adv]; omega)
theorem reach_ok (cap initKey : Nat) (ops : List TcpAoOp) : ValidTcpAo (runTcpAo (initTcpAo cap initKey) ops) := run_ok ops _ (init_ok cap initKey)
grind_pattern reach_ok => runTcpAo (initTcpAo cap initKey) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTcpAo, initTcpAo, seqMod, seqHalf, noDup, extSeq, tcpAoComputeSne, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, two, erm, ncon, ycon, adv]; done) | grind [ValidTcpAo, initTcpAo, seqMod, seqHalf, noDup, extSeq, tcpAoComputeSne, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, two, erm, ncon, ycon, adv] | (simp [ValidTcpAo, initTcpAo, seqMod, seqHalf, noDup, extSeq, tcpAoComputeSne, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, two, erm, ncon, ycon, adv]; omega))
  · grind [ValidTcpAo, stepTcpAo, seqMod, seqHalf, noDup, extSeq, tcpAoComputeSne, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, two, erm, ncon, ycon, adv]
  · (simp_all [seqMod, seqHalf, noDup, extSeq, tcpAoComputeSne, initTcpAo, stepTcpAo, runTcpAo, ValidTcpAo, tcpAoWitnessOps, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, two, erm, ncon, ycon, adv]; done)
  · grind [ValidTcpAo, stepTcpAo, seqMod, seqHalf, noDup, extSeq, tcpAoComputeSne, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, two, erm, ncon, ycon, adv]
  · grind [ValidTcpAo, stepTcpAo, seqMod, seqHalf, noDup, extSeq, tcpAoComputeSne, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, two, erm, ncon, ycon, adv]
  · grind [ValidTcpAo, stepTcpAo, seqMod, seqHalf, noDup, extSeq, tcpAoComputeSne, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, two, erm, ncon, ycon, adv]
  · grind [ValidTcpAo, stepTcpAo, seqMod, seqHalf, noDup, extSeq, tcpAoComputeSne, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, two, erm, ncon, ycon, adv]
  · exact exq _ _
  · (simp_all [seqMod, seqHalf, noDup, extSeq, tcpAoComputeSne, initTcpAo, stepTcpAo, runTcpAo, ValidTcpAo, tcpAoWitnessOps, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, two, erm, ncon, ycon, adv]; done)
  · (simp_all [seqMod, seqHalf, noDup, extSeq, tcpAoComputeSne, initTcpAo, stepTcpAo, runTcpAo, ValidTcpAo, tcpAoWitnessOps, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, two, erm, ncon, ycon, adv]; done)
  · (simp_all [seqMod, seqHalf, noDup, extSeq, tcpAoComputeSne, initTcpAo, stepTcpAo, runTcpAo, ValidTcpAo, tcpAoWitnessOps, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, two, erm, ncon, ycon, adv]; done)
  · exact exm _ _
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runTcpAo, seqMod, seqHalf, noDup, extSeq, tcpAoComputeSne, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, two, erm, ncon, ycon, adv]
       | cons op t ih =>
         simp only [runTcpAo] at *
         have h1 := ih (stepTcpAo s op)
         cases op <;> simp only [stepTcpAo] at * <;> (repeat' split at *) <;> first | omega | grind [ValidTcpAo, seqMod, seqHalf, noDup, extSeq, tcpAoComputeSne, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, two, erm, ncon, ycon, adv])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runTcpAo, seqMod, seqHalf, noDup, extSeq, tcpAoComputeSne, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, two, erm, ncon, ycon, adv]
       | cons op t ih =>
         simp only [runTcpAo] at *
         have h1 := ih (stepTcpAo s op)
         cases op <;> simp only [stepTcpAo] at * <;> (repeat' split at *) <;> first | omega | grind [ValidTcpAo, seqMod, seqHalf, noDup, extSeq, tcpAoComputeSne, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, two, erm, ncon, ycon, adv])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runTcpAo, seqMod, seqHalf, noDup, extSeq, tcpAoComputeSne, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, two, erm, ncon, ycon, adv]
       | cons op t ih =>
         simp only [runTcpAo] at *
         have h1 := ih (stepTcpAo s op)
         cases op <;> simp only [stepTcpAo] at * <;> (repeat' split at *) <;> first | omega | grind [ValidTcpAo, seqMod, seqHalf, noDup, extSeq, tcpAoComputeSne, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, two, erm, ncon, ycon, adv])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runTcpAo, seqMod, seqHalf, noDup, extSeq, tcpAoComputeSne, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, two, erm, ncon, ycon, adv]
       | cons op t ih =>
         simp only [runTcpAo] at *
         have h1 := ih (stepTcpAo s op)
         cases op <;> simp only [stepTcpAo] at * <;> (repeat' split at *) <;> first | omega | grind [ValidTcpAo, seqMod, seqHalf, noDup, extSeq, tcpAoComputeSne, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, two, erm, ncon, ycon, adv])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runTcpAo, seqMod, seqHalf, noDup, extSeq, tcpAoComputeSne, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, two, erm, ncon, ycon, adv]
       | cons op t ih =>
         simp only [runTcpAo] at *
         have h1 := ih (stepTcpAo s op)
         cases op <;> simp only [stepTcpAo] at * <;> (repeat' split at *) <;> first | omega | grind [ValidTcpAo, seqMod, seqHalf, noDup, extSeq, tcpAoComputeSne, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, two, erm, ncon, ycon, adv])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runTcpAo, seqMod, seqHalf, noDup, extSeq, tcpAoComputeSne, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, two, erm, ncon, ycon, adv]
       | cons op t ih =>
         simp only [runTcpAo] at *
         have h1 := ih (stepTcpAo s op)
         cases op <;> simp only [stepTcpAo] at * <;> (repeat' split at *) <;> first | omega | grind [ValidTcpAo, seqMod, seqHalf, noDup, extSeq, tcpAoComputeSne, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, two, erm, ncon, ycon, adv])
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
  · decide +kernel
