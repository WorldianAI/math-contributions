/-
  AutoPrize (autoprize.org), problem linux-signal-unblockable-kill-stop-dequeue
  Accepted 2026-12-31, proof id 59720, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem ndv (p b : SigSet) (sig : Sig) (h : nextDeliverable p b = some sig) : pendingCount (p.set sig false) + 1 = pendingCount p := by
  revert h; rcases p with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> cases sig <;> decide
--nohint ndv
theorem step_ok (s : SigState) (op : SigOp) (h : ValidSig s) : ValidSig (stepSig s op) := by
  obtain ⟨⟨b1, b2, b3, b4⟩, ⟨p1, p2, p3, p4⟩, d1, d2, d3, d4, al, st, n1, n2, n3, n4, n5, n6⟩ := s
  simp only [ValidSig, pendingCount] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  subst h1 h2 h3 h4
  cases op with
  | maskBlock m => simp [stepSig, ValidSig, pendingCount, SigSet.union, sanitizeMask]; omega
  | maskUnblock m => simp [stepSig, ValidSig, pendingCount, SigSet.diff]; omega
  | maskSet m => simp [stepSig, ValidSig, pendingCount, sanitizeMask]; omega
  | setAction sig d => cases sig <;> simp only [stepSig] <;> (repeat' split) <;> simp [ValidSig, pendingCount] <;> omega
  | sendSig sig =>
    simp only [stepSig]; (repeat' split)
    · exact ⟨rfl, rfl, rfl, rfl, h5⟩
    · refine ⟨rfl, rfl, rfl, rfl, ?_⟩; simp only [pendingCount]; omega
    · refine ⟨rfl, rfl, rfl, rfl, ?_⟩; simp only [pendingCount]; omega
    · rename_i hm
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> cases sig <;> simp_all [SigSet.mem, pendingCount, SigSet.set] <;> omega
  | dequeueSig =>
    simp only [stepSig]; split
    · exact ⟨rfl, rfl, rfl, rfl, h5⟩
    · split
      · exact ⟨rfl, rfl, rfl, rfl, h5⟩
      · rename_i sig hn
        refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        have q := ndv _ _ _ hn
        simp only [pendingCount] at q ⊢; omega


theorem run_ok (ops : List SigOp) : ∀ s, ValidSig s → ValidSig (runSig s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidSig (initSig ) := by
  first | (simp [ValidSig, initSig, SigSet.empty, SigSet.mem, SigSet.set, SigSet.union, SigSet.diff, sanitizeMask, pendingCount, dispOf, nextDeliverable]; done) | grind [ValidSig, initSig, SigSet.empty, SigSet.mem, SigSet.set, SigSet.union, SigSet.diff, sanitizeMask, pendingCount, dispOf, nextDeliverable] | (simp [ValidSig, initSig, SigSet.empty, SigSet.mem, SigSet.set, SigSet.union, SigSet.diff, sanitizeMask, pendingCount, dispOf, nextDeliverable]; omega)
theorem reach_ok  (ops : List SigOp) : ValidSig (runSig (initSig ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runSig (initSig ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSig, initSig, SigSet.empty, SigSet.mem, SigSet.set, SigSet.union, SigSet.diff, sanitizeMask, pendingCount, dispOf, nextDeliverable]; done) | grind [ValidSig, initSig, SigSet.empty, SigSet.mem, SigSet.set, SigSet.union, SigSet.diff, sanitizeMask, pendingCount, dispOf, nextDeliverable] | (simp [ValidSig, initSig, SigSet.empty, SigSet.mem, SigSet.set, SigSet.union, SigSet.diff, sanitizeMask, pendingCount, dispOf, nextDeliverable]; omega))
  · (simp_all [SigSet.empty, SigSet.mem, SigSet.set, SigSet.union, SigSet.diff, sanitizeMask, pendingCount, initSig, dispOf, nextDeliverable, stepSig, runSig, ValidSig, sigWitnessTrace]; done)
  · (simp_all [SigSet.empty, SigSet.mem, SigSet.set, SigSet.union, SigSet.diff, sanitizeMask, pendingCount, initSig, dispOf, nextDeliverable, stepSig, runSig, ValidSig, sigWitnessTrace]; done)
  · (simp_all [SigSet.empty, SigSet.mem, SigSet.set, SigSet.union, SigSet.diff, sanitizeMask, pendingCount, initSig, dispOf, nextDeliverable, stepSig, runSig, ValidSig, sigWitnessTrace]; done)
  · rename_i s h
    have a := h .kill; have b := h .stop; have c := h .term; have d := h .usr1
    obtain ⟨⟨b1, b2, b3, b4⟩, ⟨p1, p2, p3, p4⟩, d1, d2, d3, d4, al, st, n1, n2, n3, n4, n5, n6⟩ := s
    simp only [SigSet.mem] at a b c d
    have e : nextDeliverable ⟨p1, p2, p3, p4⟩ ⟨b1, b2, b3, b4⟩ = none := by
      cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> simp_all [nextDeliverable]
    simp only [stepSig, e]; split <;> rfl
  · (simp_all [SigSet.empty, SigSet.mem, SigSet.set, SigSet.union, SigSet.diff, sanitizeMask, pendingCount, initSig, dispOf, nextDeliverable, stepSig, runSig, ValidSig, sigWitnessTrace]; done)
  · (simp_all [SigSet.empty, SigSet.mem, SigSet.set, SigSet.union, SigSet.diff, sanitizeMask, pendingCount, initSig, dispOf, nextDeliverable, stepSig, runSig, ValidSig, sigWitnessTrace]; done)
  · (simp_all [SigSet.empty, SigSet.mem, SigSet.set, SigSet.union, SigSet.diff, sanitizeMask, pendingCount, initSig, dispOf, nextDeliverable, stepSig, runSig, ValidSig, sigWitnessTrace]; done)
  · (simp_all [SigSet.empty, SigSet.mem, SigSet.set, SigSet.union, SigSet.diff, sanitizeMask, pendingCount, initSig, dispOf, nextDeliverable, stepSig, runSig, ValidSig, sigWitnessTrace]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [SigSet.empty, SigSet.mem, SigSet.set, SigSet.union, SigSet.diff, sanitizeMask, pendingCount, dispOf, nextDeliverable])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [SigSet.empty, SigSet.mem, SigSet.set, SigSet.union, SigSet.diff, sanitizeMask, pendingCount, dispOf, nextDeliverable]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [SigSet.empty, SigSet.mem, SigSet.set, SigSet.union, SigSet.diff, sanitizeMask, pendingCount, dispOf, nextDeliverable])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [SigSet.empty, SigSet.mem, SigSet.set, SigSet.union, SigSet.diff, sanitizeMask, pendingCount, dispOf, nextDeliverable]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [SigSet.empty, SigSet.mem, SigSet.set, SigSet.union, SigSet.diff, sanitizeMask, pendingCount, dispOf, nextDeliverable])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [SigSet.empty, SigSet.mem, SigSet.set, SigSet.union, SigSet.diff, sanitizeMask, pendingCount, dispOf, nextDeliverable]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [SigSet.empty, SigSet.mem, SigSet.set, SigSet.union, SigSet.diff, sanitizeMask, pendingCount, dispOf, nextDeliverable])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [SigSet.empty, SigSet.mem, SigSet.set, SigSet.union, SigSet.diff, sanitizeMask, pendingCount, dispOf, nextDeliverable]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [SigSet.empty, SigSet.mem, SigSet.set, SigSet.union, SigSet.diff, sanitizeMask, pendingCount, dispOf, nextDeliverable])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [SigSet.empty, SigSet.mem, SigSet.set, SigSet.union, SigSet.diff, sanitizeMask, pendingCount, dispOf, nextDeliverable]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [SigSet.empty, SigSet.mem, SigSet.set, SigSet.union, SigSet.diff, sanitizeMask, pendingCount, dispOf, nextDeliverable])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [SigSet.empty, SigSet.mem, SigSet.set, SigSet.union, SigSet.diff, sanitizeMask, pendingCount, dispOf, nextDeliverable]))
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
