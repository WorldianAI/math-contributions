/-
  AutoPrize (autoprize.org), problem linux-signal-rt-queue-mask-delivery
  Accepted 2026-12-31, proof id 59797, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem memNat_iff (k : Nat) (l : List Nat) : memNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem memNat_f (k : Nat) (l : List Nat) (h : memNat k l = false) : k ∉ l := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem memNat_app (k : Nat) (l m : List Nat) : memNat k (l ++ m) = (memNat k l || memNat k m) := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem memNat_app_or (x : Nat) (l m : List Nat) : memNat x (l ++ m) = (memNat x l || memNat x m) := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem countNat_app_add (x : Nat) (l m : List Nat) : countNat x (l ++ m) = countNat x l + countNat x m := by
  induction l <;> first | grind [countNat] | grind (splits := 20) [countNat, Option.isSome]
--w112
theorem cn (k : Nat) (l r : List Nat) (x : Nat) (h : removeFirst x l = some r) : countNat k r ≤ countNat k l ∧ l.length = r.length + 1 ∧ ∀ y ∈ r, y ∈ l := by
  induction l generalizing r with
  | nil => simp [removeFirst] at h
  | cons a t ih => simp only [removeFirst] at h; split at h
                   · cases h; refine ⟨by simp [countNat], rfl, fun y hy => by simp [hy]⟩
                   · split at h
                     · cases h
                     · rename_i u e; cases h; have q := ih _ e; refine ⟨by simp only [countNat]; omega, by simp [q.2.1], fun y hy => ?_⟩
                       rcases List.mem_cons.1 hy with g | g
                       · simp [g]
                       · simp [q.2.2 y g]
theorem ca (k x : Nat) (l : List Nat) : countNat k (l ++ [x]) = countNat k l + (if k == x then 1 else 0) := by
  induction l with
  | nil => simp [countNat]
  | cons a t ih => simp only [List.cons_append, countNat, ih]; omega
theorem mm (k : Nat) (l : List Nat) : memNat k l = true ↔ k ∈ l := by
  induction l with
  | nil => simp [memNat]
  | cons a t ih => simp only [memNat]; split
                   · rename_i c; simp at c; simp [c]
                   · rename_i c; simp at c; simp [ih, c]
theorem c0 (k : Nat) (l : List Nat) (h : ¬ memNat k l = true) : countNat k l = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [memNat] at h; split at h
                   · simp at h
                   · rename_i c; simp only [countNat, if_neg c, ih h]
theorem vs (x : Nat) (h : isValidSig x = true) : 1 ≤ x ∧ x ≤ 64 := by unfold isValidSig at h; split at h <;> simp_all
theorem mu (m l : List Nat) : (minUnblocked m l = none → ∀ x ∈ l, x ∈ m) ∧ ∀ s, minUnblocked m l = some s → s ∈ l ∧ s ∉ m ∧ ∀ x ∈ l, x ∉ m → s ≤ x := by
  induction l with
  | nil => simp [minUnblocked]
  | cons a t ih =>
    have e : (!memNat a m) = true ↔ a ∉ m := by rw [← mm]; simp
    simp only [minUnblocked]; cases hz : minUnblocked m t with
    | none => have q := ih.1 hz; split
              · rename_i c; rw [e] at c; refine ⟨by simp, fun s hs => ?_⟩; cases hs; refine ⟨by simp, c, fun x hx hn => ?_⟩; rcases List.mem_cons.1 hx with g | g
                · omega
                · exact absurd (q x g) hn
              · rename_i c; rw [e] at c; refine ⟨fun _ x hx => ?_, by simp⟩; rcases List.mem_cons.1 hx with g | g
                · rw [g]; exact Classical.not_not.1 c
                · exact q x g
    | some b => have q := ih.2 b hz; split
                · rename_i c; rw [e] at c; refine ⟨by simp, fun s hs => ?_⟩; cases hs; refine ⟨?_, ?_, fun x hx hn => ?_⟩
                  · rcases Nat.le_total a b with g | g
                    · rw [Nat.min_eq_left g]; simp
                    · rw [Nat.min_eq_right g]; simp [q.1]
                  · rcases Nat.le_total a b with g | g
                    · rw [Nat.min_eq_left g]; exact c
                    · rw [Nat.min_eq_right g]; exact q.2.1
                  · rcases List.mem_cons.1 hx with g | g
                    · omega
                    · have := q.2.2 x g hn; omega
                · rename_i c; rw [e] at c; refine ⟨by simp, fun s hs => ?_⟩; cases hs; refine ⟨by simp [q.1], q.2.1, fun x hx hn => ?_⟩; rcases List.mem_cons.1 hx with g | g
                  · subst g; exact absurd hn c
                  · exact q.2.2 x g hn
theorem ss (s : SigState) (x : Nat) (h : ValidSig s) (h1 : ¬ (isStdSig x && memNat x s.pending) = true) : ∀ k, 1 ≤ k → k ≤ 31 → countNat k (s.pending ++ [x]) ≤ 1 := by
  intro k a b; rw [ca]; have := h.2.1 k a b; split
  · rename_i c; simp at c; subst c; have e : isStdSig k = true := by simp [isStdSig, a, b]
    rw [e] at h1; rw [c0 k _ (by simpa using h1)]; omega
  · omega
--nohint mu
--nohint ss
--stepalt exact ss s _ hv0 (by simp_all)
--stepalt intro k a b; exact Nat.le_trans (cn k _ _ _ (by assumption)).1 (h.2.1 k a b)
--stepalt (have q := cn 0 _ _ _ (by assumption); omega)
--stepalt (intro x hx; exact h.1 x ((cn 0 _ _ _ (by assumption)).2.2 x hx))
--genstep
theorem step_ok (s : SigState) (op : SigOp) (h : ValidSig s) : ValidSig (stepSig s op) := by
  have hv0 := h
  cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact hv0 | (simp only [ValidSig] at h ⊢; (repeat' (with_reducible apply And.intro)) <;> first | (assumption) | omega | (exact ss s _ hv0 (by simp_all)) | (intro k a b; exact Nat.le_trans (cn k _ _ _ (by assumption)).1 (h.2.1 k a b)) | ((have q := cn 0 _ _ _ (by assumption); omega)) | ((intro x hx; exact h.1 x ((cn 0 _ _ _ (by assumption)).2.2 x hx))) | (simp_all; done) | (simp_all; omega) | grind [isKernelOnly, isStdSig, isValidSig, memNat, countNat, removeFirst, minUnblocked, cn, ca, mm, c0, vs] | simp_all [isKernelOnly, isStdSig, isValidSig, memNat, countNat, removeFirst, minUnblocked] | skip)
--endgenstep


theorem run_ok (ops : List SigOp) : ∀ s, ValidSig s → ValidSig (runSig s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (limit : Nat) : ValidSig (initSig limit) := by
  first | (simp [ValidSig, initSig, isKernelOnly, isStdSig, isValidSig, memNat, countNat, removeFirst, minUnblocked, memNat_iff, memNat_f, memNat_app, memNat_app_or, countNat_app_add, cn, ca, mm, c0, vs]; done) | grind [ValidSig, initSig, isKernelOnly, isStdSig, isValidSig, memNat, countNat, removeFirst, minUnblocked, memNat_iff, memNat_f, memNat_app, memNat_app_or, countNat_app_add, cn, ca, mm, c0, vs] | (simp [ValidSig, initSig, isKernelOnly, isStdSig, isValidSig, memNat, countNat, removeFirst, minUnblocked, memNat_iff, memNat_f, memNat_app, memNat_app_or, countNat_app_add, cn, ca, mm, c0, vs]; omega)
theorem reach_ok (limit : Nat) (ops : List SigOp) : ValidSig (runSig (initSig limit) ops) := run_ok ops _ (init_ok limit)
grind_pattern reach_ok => runSig (initSig limit) ops

theorem kl (s : SigState) (mask : List Nat) (h1 : s.pending.length < s.maxPending) (h2 : 9 ∉ s.pending) : ∃ m, minUnblocked (stepSig (stepSig s (.setBlocked mask)) (.sendSig 9)).blocked (stepSig (stepSig s (.setBlocked mask)) (.sendSig 9)).pending = some m ∧ m ≤ 9 := by
  have a : memNat 9 s.pending = false := by cases e : memNat 9 s.pending with
    | false => rfl
    | true => exact absurd ((mm _ _).1 e) h2
  have e : (stepSig (stepSig s (.setBlocked mask)) (.sendSig 9)).pending = s.pending ++ [9] ∧ (stepSig (stepSig s (.setBlocked mask)) (.sendSig 9)).blocked = mask.filter (fun x => isValidSig x && !isKernelOnly x) := by
    simp [stepSig, isValidSig, isStdSig, a, Nat.not_le.2 h1]
  rw [e.1, e.2]; generalize hm : mask.filter (fun x => isValidSig x && !isKernelOnly x) = mk
  have n9 : 9 ∉ mk := by rw [← hm]; simp [isKernelOnly]
  have q := mu mk (s.pending ++ [9]); cases c : minUnblocked mk (s.pending ++ [9]) with
  | none => exact absurd (q.1 c 9 (by simp)) n9
  | some m => exact ⟨m, rfl, (q.2 m c).2.2 9 (by simp) n9⟩
--nohint kl

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSig, initSig, isKernelOnly, isStdSig, isValidSig, memNat, countNat, removeFirst, minUnblocked, memNat_iff, memNat_f, memNat_app, memNat_app_or, countNat_app_add, cn, ca, mm, c0, vs]; done) | grind [ValidSig, initSig, isKernelOnly, isStdSig, isValidSig, memNat, countNat, removeFirst, minUnblocked, memNat_iff, memNat_f, memNat_app, memNat_app_or, countNat_app_add, cn, ca, mm, c0, vs] | (simp [ValidSig, initSig, isKernelOnly, isStdSig, isValidSig, memNat, countNat, removeFirst, minUnblocked, memNat_iff, memNat_f, memNat_app, memNat_app_or, countNat_app_add, cn, ca, mm, c0, vs]; omega))
  · grind [ValidSig, stepSig, isKernelOnly, isStdSig, isValidSig, memNat, countNat, removeFirst, minUnblocked, memNat_iff, memNat_f, memNat_app, memNat_app_or, countNat_app_add, cn, ca, mm, c0, vs]
  · rename_i s mask h h1 h2
    exact kl s mask h1 h2
  · rename_i mk q sg h
    exact ((mu mk q).2 sg h).1
  · rename_i mk q sg h h1
    exact ((mu mk q).2 sg h).2.1 h1
  · rename_i mk q sg h x h1 h2
    exact ((mu mk q).2 sg h).2.2 x h1 h2
  · (simp_all [isKernelOnly, isStdSig, isValidSig, memNat, countNat, removeFirst, minUnblocked, initSig, stepSig, runSig, ValidSig, sigWitnessTrace, memNat_iff, memNat_f, memNat_app, memNat_app_or, countNat_app_add, cn, ca, mm, c0, vs]; done)
  · (simp_all [isKernelOnly, isStdSig, isValidSig, memNat, countNat, removeFirst, minUnblocked, initSig, stepSig, runSig, ValidSig, sigWitnessTrace, memNat_iff, memNat_f, memNat_app, memNat_app_or, countNat_app_add, cn, ca, mm, c0, vs]; done)
  · grind [ValidSig, stepSig, isKernelOnly, isStdSig, isValidSig, memNat, countNat, removeFirst, minUnblocked, memNat_iff, memNat_f, memNat_app, memNat_app_or, countNat_app_add, cn, ca, mm, c0, vs]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isKernelOnly, isStdSig, isValidSig, memNat, countNat, removeFirst, minUnblocked, memNat_iff, memNat_f, memNat_app, memNat_app_or, countNat_app_add, cn, ca, mm, c0, vs])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [isKernelOnly, isStdSig, isValidSig, memNat, countNat, removeFirst, minUnblocked, memNat_iff, memNat_f, memNat_app, memNat_app_or, countNat_app_add, cn, ca, mm, c0, vs]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isKernelOnly, isStdSig, isValidSig, memNat, countNat, removeFirst, minUnblocked, memNat_iff, memNat_f, memNat_app, memNat_app_or, countNat_app_add, cn, ca, mm, c0, vs])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [isKernelOnly, isStdSig, isValidSig, memNat, countNat, removeFirst, minUnblocked, memNat_iff, memNat_f, memNat_app, memNat_app_or, countNat_app_add, cn, ca, mm, c0, vs]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isKernelOnly, isStdSig, isValidSig, memNat, countNat, removeFirst, minUnblocked, memNat_iff, memNat_f, memNat_app, memNat_app_or, countNat_app_add, cn, ca, mm, c0, vs])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [isKernelOnly, isStdSig, isValidSig, memNat, countNat, removeFirst, minUnblocked, memNat_iff, memNat_f, memNat_app, memNat_app_or, countNat_app_add, cn, ca, mm, c0, vs]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isKernelOnly, isStdSig, isValidSig, memNat, countNat, removeFirst, minUnblocked, memNat_iff, memNat_f, memNat_app, memNat_app_or, countNat_app_add, cn, ca, mm, c0, vs])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [isKernelOnly, isStdSig, isValidSig, memNat, countNat, removeFirst, minUnblocked, memNat_iff, memNat_f, memNat_app, memNat_app_or, countNat_app_add, cn, ca, mm, c0, vs]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
