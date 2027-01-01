/-
  AutoPrize (autoprize.org), problem linux-signal-sigkill-unmaskable-rt-queue-order
  Accepted 2026-12-31, proof id 59798, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem removeFirstNat_pm (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ (removeFirstNat k l).1) : x ∈ l := by
  induction l <;> first | grind [removeFirstNat] | grind (splits := 20) [removeFirstNat, Option.isSome]
theorem removeFirstNat_pl (k : Nat) (l : List Nat) (h : (removeFirstNat k l).2 = true) : (removeFirstNat k l).1.length + 1 = l.length := by
  induction l <;> first | grind [removeFirstNat] | grind (splits := 20) [removeFirstNat, Option.isSome]
theorem removeFirstNat_pf (k : Nat) (l : List Nat) (h : (removeFirstNat k l).2 = false) : (removeFirstNat k l).1 = l := by
  induction l <;> first | grind [removeFirstNat] | grind (splits := 20) [removeFirstNat, Option.isSome]
theorem NoDupNat_removeFirstNat_pp (k : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (removeFirstNat k l).1 := by
  induction l <;> first | grind [removeFirstNat, NoDupNat, removeFirstNat_pm] | grind (splits := 20) [removeFirstNat, NoDupNat, removeFirstNat_pm, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
--w120
theorem ndi (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => rw [List.nodup_cons, ← ih]; exact Iff.rfl
theorem nds (l m : List Nat) (p : l.Sublist m) (h : NoDupNat m) : NoDupNat l := by rw [ndi] at *; exact h.sublist p
theorem nda (l : List Nat) (x : Nat) (h : NoDupNat l) (hx : x ∉ l) : NoDupNat (l ++ [x]) := by
  rw [ndi] at *; rw [List.nodup_append]; exact ⟨h, by simp, fun a ha b hb e => hx (by simp at hb; rw [← hb, ← e]; exact ha)⟩

theorem mu (m l : List Nat) : ∀ b x, minUnblocked m b l = some x → b = some x ∨ x ∈ l := by
  induction l with
  | nil => intro b x h; exact Or.inl h
  | cons a t ih => intro b x h; simp only [minUnblocked] at h; (repeat' split at h) <;> rcases ih _ _ h with g | g <;> simp_all
theorem mn (m l : List Nat) (x : Nat) (h : minUnblocked m none l = some x) : x ∈ l := (mu m l none x h).resolve_left (by simp)
theorem rf (x : Nat) (l : List Nat) : (removeFirstNat x l).1.Sublist l ∧ (x ∈ l → (removeFirstNat x l).1.length + 1 = l.length) := by
  induction l with
  | nil => simp [removeFirstNat]
  | cons a t ih => simp only [removeFirstNat]; split
                   · exact ⟨List.sublist_cons_self _ _, fun _ => rfl⟩
                   · rename_i c; simp at c; refine ⟨ih.1.cons_cons a, fun h => ?_⟩; have := ih.2 ((List.mem_cons.1 h).resolve_left (fun e => c e.symm)); simp only [List.length_cons]; omega
theorem v1 (s : SigState) (x : Nat) (b : Bool) (o : Option Nat) (h : ValidSig s) (h1 : minUnblocked s.sigmask none s.stdPending = some x) : ValidSig { s with stdPending := (removeFirstNat x s.stdPending).1, lastDelivered := o, alive := b, delivStdTotal := s.delivStdTotal + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h; have q := rf x s.stdPending; have r := q.2 (mn _ _ _ h1)
  exact ⟨b1, b2, nds _ _ q.1 b3, fun y hy => b4 y (q.1.subset hy), b5, b6, by dsimp only; omega, b8⟩
theorem v2 (s : SigState) (x : Nat) (o : Option Nat) (h : ValidSig s) (h1 : minUnblocked s.sigmask none s.rtQueue = some x) : ValidSig { s with rtQueue := (removeFirstNat x s.rtQueue).1, lastDelivered := o, delivRtTotal := s.delivRtTotal + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h; have q := rf x s.rtQueue; have r := q.2 (mn _ _ _ h1)
  exact ⟨b1, b2, b3, b4, fun y hy => b5 y (q.1.subset hy), by dsimp only; omega, b7, by dsimp only; omega⟩
theorem v3 (s : SigState) (x : Nat) (h : ValidSig s) (h1 : (decide (1 ≤ x) && decide (x ≤ 31)) = true) (h2 : ¬ s.stdPending.contains x = true) : ValidSig { s with stdPending := s.stdPending ++ [x], enqStdTotal := s.enqStdTotal + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h; simp at h1 h2
  refine ⟨b1, b2, nda _ _ b3 h2, fun y hy => ?_, b5, b6, by simp only [List.length_append, List.length_singleton]; omega, b8⟩
  rcases List.mem_append.1 hy with g | g
  · exact b4 y g
  · simp at g; rw [g]; exact h1
--stepalt have q := v1 s _ _ _ hv0 (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2
--stepalt have q := v2 s _ _ hv0 (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2
--stepalt have q := v3 s _ hv0 (by assumption) (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2

--nohint ndi
--nohint nds
--nohint nda
--nohint mu
--nohint mn
--nohint rf
--nohint v1
--nohint v2
--nohint v3
theorem mk9 (m l : List Nat) (hm : sigKill ∉ m) : ∀ b, (∀ x ∈ l, x ∉ m → sigKill ≤ x) → (∀ y, b = some y → sigKill ≤ y) → (sigKill ∈ l ∨ b = some sigKill) → minUnblocked m b l = some sigKill := by
  induction l with
  | nil => intro b _ _ h; exact h.resolve_left (by simp)
  | cons a t ih => intro b h1 h2 h3; have h1' : ∀ x ∈ t, x ∉ m → sigKill ≤ x := fun x hx => h1 x (by simp [hx])
                   simp only [minUnblocked]; split
                   · rename_i c; simp at c; refine ih b h1' h2 (h3.imp (fun q => ?_) id); rcases List.mem_cons.1 q with g | g
                     · exact absurd (g ▸ c) hm
                     · exact g
                   · rename_i c; simp at c; have ha := h1 a (by simp) c; split
                     · refine ih _ h1' (fun y hy => by cases hy; exact ha) ?_; rcases h3 with q | q
                       · rcases List.mem_cons.1 q with g | g
                         · exact Or.inr (by rw [g])
                         · exact Or.inl g
                       · cases q
                     · rename_i b0; have hb := h2 b0 rfl; split
                       · rename_i d; simp at d; refine ih _ h1' (fun y hy => by cases hy; exact ha) ?_; rcases h3 with q | q
                         · rcases List.mem_cons.1 q with g | g
                           · exact Or.inr (by rw [g])
                           · exact Or.inl g
                         · cases q; omega
                       · rename_i d; simp at d; refine ih _ h1' h2 ?_; rcases h3 with q | q
                         · rcases List.mem_cons.1 q with g | g
                           · exact Or.inr (by congr 1; omega)
                           · exact Or.inl g
                         · exact Or.inr q
theorem k9 (s : SigState) (h : ValidSig s) (h1 : sigKill ∈ s.stdPending) (h2 : ∀ x, x ∈ s.stdPending → ¬ x ∈ s.sigmask → sigKill ≤ x) : minUnblocked s.sigmask none s.stdPending = some sigKill := mk9 _ _ h.1 none h2 (by simp) (Or.inl h1)
--nohint mk9
--nohint k9
--genstep
theorem step_ok (s : SigState) (op : SigOp) (h : ValidSig s) : ValidSig (stepSig s op) := by
  have hv0 := h
  cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact hv0 | (exact v1 s _ _ _ hv0 (by assumption)) | (exact v2 s _ _ hv0 (by assumption)) | (exact v3 s _ hv0 (by assumption) (by assumption)) | (simp only [ValidSig] at h ⊢; (repeat' (with_reducible apply And.intro)) <;> first | (assumption) | omega | (simp_all; done) | (simp_all; omega) | grind [sigKill, sigStop, rtLimit, NoDupNat, sanitizeMask, minUnblocked, removeFirstNat] | simp_all [sigKill, sigStop, rtLimit, NoDupNat, sanitizeMask, minUnblocked, removeFirstNat] | skip)
--endgenstep


theorem run_ok (ops : List SigOp) : ∀ s, ValidSig s → ValidSig (runSig s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidSig (initSig ) := by
  first | (simp [ValidSig, initSig, sigKill, sigStop, rtLimit, NoDupNat, sanitizeMask, minUnblocked, removeFirstNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp]; done) | grind [ValidSig, initSig, sigKill, sigStop, rtLimit, NoDupNat, sanitizeMask, minUnblocked, removeFirstNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp] | (simp [ValidSig, initSig, sigKill, sigStop, rtLimit, NoDupNat, sanitizeMask, minUnblocked, removeFirstNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp]; omega)
theorem reach_ok  (ops : List SigOp) : ValidSig (runSig (initSig ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runSig (initSig ) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSig, initSig, sigKill, sigStop, rtLimit, NoDupNat, sanitizeMask, minUnblocked, removeFirstNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp]; done) | grind [ValidSig, initSig, sigKill, sigStop, rtLimit, NoDupNat, sanitizeMask, minUnblocked, removeFirstNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp] | (simp [ValidSig, initSig, sigKill, sigStop, rtLimit, NoDupNat, sanitizeMask, minUnblocked, removeFirstNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp]; omega))
  · rename_i s h h1 h2 h3
    simp [stepSig, h1, k9 s h h2 h3]
  · rename_i s h h1 h2 h3
    simp [stepSig, h1, k9 s h h2 h3]
  · rename_i s h h1 h2 h3
    simp [stepSig, h1, k9 s h h2 h3]
  · (simp_all [sigKill, sigStop, rtLimit, NoDupNat, sanitizeMask, minUnblocked, removeFirstNat, initSig, stepSig, runSig, ValidSig, sigWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp]; done)
  · (simp_all [sigKill, sigStop, rtLimit, NoDupNat, sanitizeMask, minUnblocked, removeFirstNat, initSig, stepSig, runSig, ValidSig, sigWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp]; done)
  · (simp_all [sigKill, sigStop, rtLimit, NoDupNat, sanitizeMask, minUnblocked, removeFirstNat, initSig, stepSig, runSig, ValidSig, sigWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp]; done)
  · (simp_all [sigKill, sigStop, rtLimit, NoDupNat, sanitizeMask, minUnblocked, removeFirstNat, initSig, stepSig, runSig, ValidSig, sigWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp]; done)
  · (simp_all [sigKill, sigStop, rtLimit, NoDupNat, sanitizeMask, minUnblocked, removeFirstNat, initSig, stepSig, runSig, ValidSig, sigWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp]; done)
  · grind [ValidSig, stepSig, sigKill, sigStop, rtLimit, NoDupNat, sanitizeMask, minUnblocked, removeFirstNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp]
  · grind [ValidSig, stepSig, sigKill, sigStop, rtLimit, NoDupNat, sanitizeMask, minUnblocked, removeFirstNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp]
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
  · decide +kernel
  · decide +kernel
