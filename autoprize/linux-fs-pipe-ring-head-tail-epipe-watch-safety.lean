/-
  AutoPrize (autoprize.org), problem linux-fs-pipe-ring-head-tail-epipe-watch-safety
  Accepted 2026-12-30, proof id 59621, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumNat_append (l m : List Nat) : sumNat (l ++ m) = sumNat l + sumNat m := by
  induction l <;> first | grind [sumNat] | grind (splits := 20) [sumNat, Option.isSome]
theorem sumNat_app_add  (l m : List Nat) : sumNat  (l ++ m) = sumNat  l + sumNat  m := by
  induction l <;> first | grind [sumNat] | grind (splits := 20) [sumNat, Option.isSome]
theorem p1 (a b p : Nat) (h : b ≤ a) : (a + 1 - b) * p = (a - b) * p + p := by
  rw [show a + 1 - b = (a - b) + 1 by omega, Nat.add_mul, Nat.one_mul]
theorem p2 (n p : Nat) (l : List Nat) (h : ∀ b ∈ l, 0 < b ∧ b ≤ p) (h2 : n = l.length) : sumNat l ≤ n * p := by
  subst h2
  induction l with
  | nil => simp [sumNat]
  | cons a t ih =>
    have := ih (fun b hb => h b (List.mem_cons_of_mem _ hb)); have := (h a (by simp)).2
    simp only [sumNat, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
theorem step_ok (s : PipeState) (op : PipeOp) (h : ValidPipe s) : ValidPipe (stepPipe s op) := by
  have h0 := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  cases op
  case pipeRead =>
    simp only [stepPipe]; split
    · exact h0
    · split
      · split <;> exact h0
      · rename_i b r e
        rw [e] at h4 h5 h6 h9
        simp only [sumNat, List.length_cons] at h4 h5 h6
        have q := p2 (s.head - (s.tail + 1)) s.pageSize r (fun x hx => h9 x (List.mem_cons_of_mem _ hx)) (by omega)
        refine ⟨h1, h2, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx => h9 x (List.mem_cons_of_mem _ hx)⟩ <;> dsimp only <;> omega
  case pipeWrite n =>
    simp only [stepPipe]; split
    · exact h0
    · rename_i hc; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, beq_iff_eq] at hc
      split
      · exact h0
      · split
        · exact h0
        · have q := p1 s.head s.tail s.pageSize h3
          have hs : ∀ l : List Nat, sumNat (l ++ [n]) = sumNat l + n := by
            intro l; induction l <;> simp_all [sumNat, Nat.add_assoc]
          refine ⟨h1, h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only; omega
          · simp only [List.length_append, List.length_cons, List.length_nil]; omega
          · simp only [List.length_append, List.length_cons, List.length_nil]; omega
          · dsimp only; rw [hs]; omega
          · dsimp only; omega
          · dsimp only; rw [q]; omega
          · intro x hx; rcases List.mem_append.1 hx with hx | hx
            · exact h9 x hx
            · simp at hx; subst hx; dsimp only; omega
  all_goals (simp only [stepPipe]; (repeat' split) <;> first | exact h0 | (simp only [ValidPipe] at *; grind))
--nohint p1
--nohint p2


theorem run_ok (ops : List PipeOp) : ∀ s, ValidPipe s → ValidPipe (runPipe s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidPipe (initPipe ) := by
  first | (simp [ValidPipe, initPipe, sumNat, sumNat_append, sumNat_app_add]; done) | grind [ValidPipe, initPipe, sumNat, sumNat_append, sumNat_app_add] | (simp [ValidPipe, initPipe, sumNat, sumNat_append, sumNat_app_add]; omega)
theorem reach_ok  (ops : List PipeOp) : ValidPipe (runPipe (initPipe ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runPipe (initPipe ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPipe, initPipe, sumNat, sumNat_append, sumNat_app_add]; done) | grind [ValidPipe, initPipe, sumNat, sumNat_append, sumNat_app_add] | (simp [ValidPipe, initPipe, sumNat, sumNat_append, sumNat_app_add]; omega))
  · grind [ValidPipe, stepPipe, sumNat, sumNat_append, sumNat_app_add]
  · grind [ValidPipe, stepPipe, sumNat, sumNat_append, sumNat_app_add]
  · grind [ValidPipe, stepPipe, sumNat, sumNat_append, sumNat_app_add]
  · grind [ValidPipe, stepPipe, sumNat, sumNat_append, sumNat_app_add]
  · grind [ValidPipe, stepPipe, sumNat, sumNat_append, sumNat_app_add]
  · grind [ValidPipe, stepPipe, sumNat, sumNat_append, sumNat_app_add]
  · grind [ValidPipe, stepPipe, sumNat, sumNat_append, sumNat_app_add]
  · grind [ValidPipe, stepPipe, sumNat, sumNat_append, sumNat_app_add]
  · grind [ValidPipe, stepPipe, sumNat, sumNat_append, sumNat_app_add]
  · grind [ValidPipe, stepPipe, sumNat, sumNat_append, sumNat_app_add]
  · grind [ValidPipe, stepPipe, sumNat, sumNat_append, sumNat_app_add]
  · grind [ValidPipe, stepPipe, sumNat, sumNat_append, sumNat_app_add]
  · (simp_all [sumNat, initPipe, stepPipe, runPipe, ValidPipe, pipeWitnessTrace, sumNat_append, sumNat_app_add]; done)
  · (simp_all [sumNat, initPipe, stepPipe, runPipe, ValidPipe, pipeWitnessTrace, sumNat_append, sumNat_app_add]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumNat, sumNat_append, sumNat_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | rfl | grind [sumNat, sumNat_append, sumNat_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumNat, sumNat_append, sumNat_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | rfl | grind [sumNat, sumNat_append, sumNat_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumNat, sumNat_append, sumNat_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | rfl | grind [sumNat, sumNat_append, sumNat_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumNat, sumNat_append, sumNat_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | rfl | grind [sumNat, sumNat_append, sumNat_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumNat, sumNat_append, sumNat_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | rfl | grind [sumNat, sumNat_append, sumNat_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumNat, sumNat_append, sumNat_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | rfl | grind [sumNat, sumNat_append, sumNat_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumNat, sumNat_append, sumNat_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | rfl | grind [sumNat, sumNat_append, sumNat_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumNat, sumNat_append, sumNat_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | rfl | grind [sumNat, sumNat_append, sumNat_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumNat, sumNat_append, sumNat_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPipe]) <;> (repeat' split) <;> first | rfl | grind [sumNat, sumNat_append, sumNat_app_add]))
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
