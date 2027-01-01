/-
  AutoPrize (autoprize.org), problem linux-security-selinux-avtab-seqno-fsm
  Accepted 2026-12-31, proof id 59719, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem filterFreshAvc_len_le (seq : Nat) (l : List AvcEntry) : (filterFreshAvc seq l).length ≤ l.length := by
  induction l <;> first | grind [filterFreshAvc] | grind (splits := 20) [filterFreshAvc, Option.isSome]
theorem filterFreshAvc_sub (seq : Nat) (l : List AvcEntry) (x : AvcEntry) (h : x ∈ filterFreshAvc seq l) : x ∈ l := by
  induction l <;> first | grind [filterFreshAvc] | grind (splits := 20) [filterFreshAvc, Option.isSome]
theorem noDupAvc_filterFreshAvc_p (seq : Nat) (l : List AvcEntry) (h : noDupAvc l) : noDupAvc (filterFreshAvc seq l) := by
  induction l <;> first | grind [filterFreshAvc, noDupAvc, filterFreshAvc_sub] | grind (splits := 20) [filterFreshAvc, noDupAvc, filterFreshAvc_sub, Option.isSome]
theorem filterFreshAvc_gm (seq : Nat) (l : List AvcEntry) (x : AvcEntry) (h : x ∈ filterFreshAvc seq l) : x ∈ l := by
  induction l <;> first | grind [filterFreshAvc] | grind (splits := 20) [filterFreshAvc, Option.isSome]
theorem filterFreshAvc_gi (seq : Nat) (l : List AvcEntry) (x : AvcEntry) : x ∈ filterFreshAvc seq l ↔ x ∈ l ∧ (x.seqno == seq) := by
  induction l <;> first | grind [filterFreshAvc] | grind (splits := 20) [filterFreshAvc, Option.isSome]
theorem um (n x : AvcEntry) (l : List AvcEntry) (h : x ∈ upsertAvc n l) : x = n ∨ x ∈ l := by
  induction l <;> grind [upsertAvc]
theorem un (n : AvcEntry) (l : List AvcEntry) (h : noDupAvc l) : noDupAvc (upsertAvc n l) := by
  induction l <;> grind [upsertAvc, noDupAvc, um]
theorem lf (q : Nat) (k : AvKey) (l : List AvcEntry) (h : ∀ e ∈ l, e.seqno < q) : lookupFreshAvc q k l = none := by
  induction l <;> grind [lookupFreshAvc]
theorem ls (q : Nat) (k : AvKey) (l : List AvcEntry) (b : Bool) (h : lookupFreshAvc q k l = some b) : ∃ e ∈ l, e.key = k ∧ e.seqno = q ∧ e.allowed = b := by
  induction l <;> grind [lookupFreshAvc]
theorem ff (q : Nat) (x : AvcEntry) (l : List AvcEntry) (h : x ∈ filterFreshAvc q l) : x ∈ l := by
  induction l <;> grind [filterFreshAvc]
theorem fd (q : Nat) (l : List AvcEntry) (h : noDupAvc l) : noDupAvc (filterFreshAvc q l) := by
  induction l <;> grind [filterFreshAvc, noDupAvc, ff]
theorem step_ok (s : SelinuxState) (op : SelinuxOp) (h : ValidSelinux s) : ValidSelinux (stepSelinux s op) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases op with
  | checkPerm k =>
    simp only [stepSelinux]; split
    · rename_i a e
      refine ⟨h1, h2, h3, h4, ?_⟩
      cases a <;> simp <;> omega
    · refine ⟨h1, un _ _ h2, ?_, ?_, ?_⟩
      · intro e he; rcases um _ _ _ he with rfl | he
        · exact Nat.le_refl _
        · exact h3 e he
      · intro e he hq; rcases um _ _ _ he with rfl | he
        · rfl
        · exact h4 e he hq
      · dsimp only; cases s.policyRules.contains k <;> simp <;> omega
  | flushStaleAvc => exact ⟨h1, fd _ _ h2, fun e he => h3 e (ff _ _ _ he), fun e he => h4 e (ff _ _ _ he), h5⟩
  | reloadPolicy r =>
    refine ⟨?_, h2, fun e he => Nat.le_succ_of_le (h3 e he), ?_, h5⟩
    · simp only [stepSelinux]; omega
    · intro e he hq; have := h3 e he; simp only [stepSelinux] at hq; omega
theorem cp (s : SelinuxState) (k : AvKey) (h : ValidSelinux s) (h1 : s.policyRules.contains k = false) : (stepSelinux s (.checkPerm k)).allowedChecks = s.allowedChecks ∧ (stepSelinux s (.checkPerm k)).deniedChecks = s.deniedChecks + 1 := by
  simp only [stepSelinux]; split
  · rename_i a e
    obtain ⟨x, hx, e1, e2, e3⟩ := ls _ _ _ _ e
    have := h.2.2.2.1 x hx e2
    rw [e1, h1, e3] at this; subst this; exact ⟨rfl, rfl⟩
  · rw [h1]; exact ⟨rfl, rfl⟩
--nohint um
--nohint ff
--nohint fd
--nohint un
--nohint lf
--nohint ls
--nohint cp


theorem run_ok (ops : List SelinuxOp) : ∀ s, ValidSelinux s → ValidSelinux (runSelinux s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (rules : List AvKey) : ValidSelinux (initSelinux rules) := by
  first | (simp [ValidSelinux, initSelinux, noDupAvc, lookupFreshAvc, upsertAvc, filterFreshAvc, filterFreshAvc_len_le, filterFreshAvc_sub, noDupAvc_filterFreshAvc_p, filterFreshAvc_gm, filterFreshAvc_gi]; done) | grind [ValidSelinux, initSelinux, noDupAvc, lookupFreshAvc, upsertAvc, filterFreshAvc, filterFreshAvc_len_le, filterFreshAvc_sub, noDupAvc_filterFreshAvc_p, filterFreshAvc_gm, filterFreshAvc_gi] | (simp [ValidSelinux, initSelinux, noDupAvc, lookupFreshAvc, upsertAvc, filterFreshAvc, filterFreshAvc_len_le, filterFreshAvc_sub, noDupAvc_filterFreshAvc_p, filterFreshAvc_gm, filterFreshAvc_gi]; omega)
theorem reach_ok (rules : List AvKey) (ops : List SelinuxOp) : ValidSelinux (runSelinux (initSelinux rules) ops) := run_ok ops _ (init_ok rules)
grind_pattern reach_ok => runSelinux (initSelinux rules) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSelinux, initSelinux, noDupAvc, lookupFreshAvc, upsertAvc, filterFreshAvc, filterFreshAvc_len_le, filterFreshAvc_sub, noDupAvc_filterFreshAvc_p, filterFreshAvc_gm, filterFreshAvc_gi]; done) | grind [ValidSelinux, initSelinux, noDupAvc, lookupFreshAvc, upsertAvc, filterFreshAvc, filterFreshAvc_len_le, filterFreshAvc_sub, noDupAvc_filterFreshAvc_p, filterFreshAvc_gm, filterFreshAvc_gi] | (simp [ValidSelinux, initSelinux, noDupAvc, lookupFreshAvc, upsertAvc, filterFreshAvc, filterFreshAvc_len_le, filterFreshAvc_sub, noDupAvc_filterFreshAvc_p, filterFreshAvc_gm, filterFreshAvc_gi]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSelinux]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [noDupAvc, lookupFreshAvc, upsertAvc, filterFreshAvc, filterFreshAvc_len_le, filterFreshAvc_sub, noDupAvc_filterFreshAvc_p, filterFreshAvc_gm, filterFreshAvc_gi])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSelinux]) <;> (repeat' split) <;> first | rfl | grind [noDupAvc, lookupFreshAvc, upsertAvc, filterFreshAvc, filterFreshAvc_len_le, filterFreshAvc_sub, noDupAvc_filterFreshAvc_p, filterFreshAvc_gm, filterFreshAvc_gi]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSelinux]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [noDupAvc, lookupFreshAvc, upsertAvc, filterFreshAvc, filterFreshAvc_len_le, filterFreshAvc_sub, noDupAvc_filterFreshAvc_p, filterFreshAvc_gm, filterFreshAvc_gi])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSelinux]) <;> (repeat' split) <;> first | rfl | grind [noDupAvc, lookupFreshAvc, upsertAvc, filterFreshAvc, filterFreshAvc_len_le, filterFreshAvc_sub, noDupAvc_filterFreshAvc_p, filterFreshAvc_gm, filterFreshAvc_gi]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSelinux]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [noDupAvc, lookupFreshAvc, upsertAvc, filterFreshAvc, filterFreshAvc_len_le, filterFreshAvc_sub, noDupAvc_filterFreshAvc_p, filterFreshAvc_gm, filterFreshAvc_gi])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSelinux]) <;> (repeat' split) <;> first | rfl | grind [noDupAvc, lookupFreshAvc, upsertAvc, filterFreshAvc, filterFreshAvc_len_le, filterFreshAvc_sub, noDupAvc_filterFreshAvc_p, filterFreshAvc_gm, filterFreshAvc_gi]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSelinux]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [noDupAvc, lookupFreshAvc, upsertAvc, filterFreshAvc, filterFreshAvc_len_le, filterFreshAvc_sub, noDupAvc_filterFreshAvc_p, filterFreshAvc_gm, filterFreshAvc_gi])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSelinux]) <;> (repeat' split) <;> first | rfl | grind [noDupAvc, lookupFreshAvc, upsertAvc, filterFreshAvc, filterFreshAvc_len_le, filterFreshAvc_sub, noDupAvc_filterFreshAvc_p, filterFreshAvc_gm, filterFreshAvc_gi]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSelinux]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [noDupAvc, lookupFreshAvc, upsertAvc, filterFreshAvc, filterFreshAvc_len_le, filterFreshAvc_sub, noDupAvc_filterFreshAvc_p, filterFreshAvc_gm, filterFreshAvc_gi])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSelinux]) <;> (repeat' split) <;> first | rfl | grind [noDupAvc, lookupFreshAvc, upsertAvc, filterFreshAvc, filterFreshAvc_len_le, filterFreshAvc_sub, noDupAvc_filterFreshAvc_p, filterFreshAvc_gm, filterFreshAvc_gi]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSelinux]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [noDupAvc, lookupFreshAvc, upsertAvc, filterFreshAvc, filterFreshAvc_len_le, filterFreshAvc_sub, noDupAvc_filterFreshAvc_p, filterFreshAvc_gm, filterFreshAvc_gi])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSelinux]) <;> (repeat' split) <;> first | rfl | grind [noDupAvc, lookupFreshAvc, upsertAvc, filterFreshAvc, filterFreshAvc_len_le, filterFreshAvc_sub, noDupAvc_filterFreshAvc_p, filterFreshAvc_gm, filterFreshAvc_gi]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSelinux]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [noDupAvc, lookupFreshAvc, upsertAvc, filterFreshAvc, filterFreshAvc_len_le, filterFreshAvc_sub, noDupAvc_filterFreshAvc_p, filterFreshAvc_gm, filterFreshAvc_gi])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSelinux]) <;> (repeat' split) <;> first | rfl | grind [noDupAvc, lookupFreshAvc, upsertAvc, filterFreshAvc, filterFreshAvc_len_le, filterFreshAvc_sub, noDupAvc_filterFreshAvc_p, filterFreshAvc_gm, filterFreshAvc_gi]))
  · exact (cp _ _ ‹_› ‹_›).1
  · exact (cp _ _ ‹_› ‹_›).2
  · rfl
  · rename_i s r k h
    exact lf _ _ _ (fun e he => Nat.lt_succ_of_le (h.2.2.1 e he))
  · (simp_all [noDupAvc, lookupFreshAvc, upsertAvc, filterFreshAvc, initSelinux, stepSelinux, runSelinux, ValidSelinux, selinuxWitnessTrace, filterFreshAvc_len_le, filterFreshAvc_sub, noDupAvc_filterFreshAvc_p, filterFreshAvc_gm, filterFreshAvc_gi]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
