/-
  AutoPrize (autoprize.org), problem linux-bpf-log-buffer-truncation-fsm
  Accepted 2026-12-31, proof id 59644, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem fc (s : BpfLogState) (p c : List Nat) (h : s.fixed = true) (h1 : s.buf = p.take s.lenTotal) (h2 : s.totalSubmitted = p.length) : (applyLogChunk s c).fixed = true ∧ (applyLogChunk s c).buf = (p ++ c).take (applyLogChunk s c).lenTotal ∧ (applyLogChunk s c).totalSubmitted = (p ++ c).length := by
  have hl : s.buf.length = min s.lenTotal p.length := by rw [h1, List.length_take]
  simp only [applyLogChunk, h, if_true]; split
  · rename_i e; simp at e; subst e; first | simpa using ⟨h1, h2⟩ | simpa using ⟨h, h1, h2⟩
  · rename_i e
    have e2 : 0 < c.length := by cases c <;> simp_all
    split
    · refine ⟨by first | rfl | exact h, ?_, by simp [h2]⟩
      dsimp only; rw [List.take_append, ← h1, List.take_of_length_le (l := c) (by omega)]
    · refine ⟨by first | rfl | exact h, ?_, by simp [h2]⟩
      dsimp only; rw [List.take_append, ← h1]
      by_cases q : p.length ≤ s.lenTotal
      · rw [show s.lenTotal - s.buf.length = s.lenTotal - p.length by omega]
      · rw [show s.lenTotal - s.buf.length = 0 by omega, show s.lenTotal - p.length = 0 by omega]
theorem rc (s : BpfLogState) (p c : List Nat) (h : s.fixed = false) (h1 : s.buf = p.drop (p.length - s.lenTotal)) (h2 : s.totalSubmitted = p.length) (h3 : s.endPos = p.length) : (applyLogChunk s c).fixed = false ∧ (applyLogChunk s c).buf = (p ++ c).drop ((p ++ c).length - (applyLogChunk s c).lenTotal) ∧ (applyLogChunk s c).totalSubmitted = (p ++ c).length ∧ (applyLogChunk s c).endPos = (p ++ c).length := by
  have hl : s.buf.length = p.length - (p.length - s.lenTotal) := by rw [h1, List.length_drop]
  simp only [applyLogChunk, h, Bool.false_eq_true, if_false]; split
  · rename_i e; simp at e; subst e; first | simpa using ⟨h1, h2, h3⟩ | simpa using ⟨h, h1, h2, h3⟩
  · rename_i e
    have e2 : 0 < c.length := by cases c <;> simp_all
    split
    · rename_i q; simp only [List.length_append] at q
      refine ⟨by first | rfl | exact h, ?_, by simp [h2], by simp [h3]⟩
      dsimp only; rw [h1, List.length_append, show p.length - s.lenTotal = 0 by omega, show p.length + c.length - s.lenTotal = 0 by omega]; rfl
    · rename_i q; simp only [List.length_append] at q
      refine ⟨by first | rfl | exact h, ?_, by simp [h2], by simp [h3]⟩
      dsimp only; simp only [List.length_append]
      rw [show p.length + c.length - s.lenTotal = (p.length - s.lenTotal) + (s.buf.length + c.length - s.lenTotal) by omega, ← List.drop_drop]; congr 1; rw [List.drop_append_of_le_length (by omega), ← h1]
theorem fr (ops : List BpfLogOp) : ∀ s p, s.fixed = true → s.buf = p.take s.lenTotal → s.totalSubmitted = p.length → (runBpfLog s ops).buf = (p ++ traceStream ops).take (runBpfLog s ops).lenTotal ∧ (runBpfLog s ops).totalSubmitted = (p ++ traceStream ops).length := by
  induction ops with
  | nil => intro s p h h1 h2; simpa [runBpfLog, traceStream] using ⟨h1, h2⟩
  | cons op t ih =>
    intro s p h h1 h2
    cases op with
    | writeChunk c =>
      have := fc s p c h h1 h2; have := ih _ _ this.1 this.2.1 this.2.2
      simpa only [runBpfLog, traceStream, stepBpfLog, List.append_assoc] using this
    | writeByte b =>
      have := fc s p [b] h h1 h2; have := ih _ _ this.1 this.2.1 this.2.2
      simpa only [runBpfLog, traceStream, stepBpfLog, List.append_assoc, List.singleton_append] using this
theorem rr (ops : List BpfLogOp) : ∀ s p, s.fixed = false → s.buf = p.drop (p.length - s.lenTotal) → s.totalSubmitted = p.length → s.endPos = p.length → (runBpfLog s ops).buf = (p ++ traceStream ops).drop ((p ++ traceStream ops).length - (runBpfLog s ops).lenTotal) ∧ (runBpfLog s ops).totalSubmitted = (p ++ traceStream ops).length ∧ (runBpfLog s ops).endPos = (p ++ traceStream ops).length := by
  induction ops with
  | nil => intro s p h h1 h2 h3; simpa [runBpfLog, traceStream] using ⟨h1, h2, h3⟩
  | cons op t ih =>
    intro s p h h1 h2 h3
    cases op with
    | writeChunk c =>
      have := rc s p c h h1 h2 h3; have := ih _ _ this.1 this.2.1 this.2.2.1 this.2.2.2
      simpa only [runBpfLog, traceStream, stepBpfLog, List.append_assoc] using this
    | writeByte b =>
      have := rc s p [b] h h1 h2 h3; have := ih _ _ this.1 this.2.1 this.2.2.1 this.2.2.2
      simpa only [runBpfLog, traceStream, stepBpfLog, List.append_assoc, List.singleton_append] using this
--nohint fc
--nohint rc
--nohint fr
--nohint rr

theorem step_ok (s : BpfLogState) (op : BpfLogOp) (h : ValidBpfLog s) : ValidBpfLog (stepBpfLog s op) := by
  simp only [ValidBpfLog] at h
  cases op <;> (try simp only [stepBpfLog]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidBpfLog]); (repeat' apply And.intro) <;> first | omega | grind [ValidBpfLog, applyLogChunk, traceStream] | grind (splits := 20) [ValidBpfLog, Option.isSome, applyLogChunk, traceStream] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidBpfLog, applyLogChunk, traceStream]) | ((skip) <;> grind [ValidBpfLog, Option.isSome, applyLogChunk, traceStream]) | (simp_all [Option.isSome]; grind [applyLogChunk, traceStream]) | grind (splits := 25) (ematch := 10) [ValidBpfLog, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, applyLogChunk, traceStream]))
theorem run_ok (ops : List BpfLogOp) : ∀ s, ValidBpfLog s → ValidBpfLog (runBpfLog s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (fixed : Bool) (cap : Nat) : ValidBpfLog (initBpfLog fixed cap) := by
  first | (simp [ValidBpfLog, initBpfLog, applyLogChunk, traceStream]; done) | grind [ValidBpfLog, initBpfLog, applyLogChunk, traceStream] | (simp [ValidBpfLog, initBpfLog, applyLogChunk, traceStream]; omega)
theorem reach_ok (fixed : Bool) (cap : Nat) (ops : List BpfLogOp) : ValidBpfLog (runBpfLog (initBpfLog fixed cap) ops) := run_ok ops _ (init_ok fixed cap)
grind_pattern reach_ok => runBpfLog (initBpfLog fixed cap) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidBpfLog, initBpfLog, applyLogChunk, traceStream]; done) | grind [ValidBpfLog, initBpfLog, applyLogChunk, traceStream] | (simp [ValidBpfLog, initBpfLog, applyLogChunk, traceStream]; omega))
  · exact (fr _ (initBpfLog true _) [] rfl (by simp [initBpfLog]) rfl).1
  · exact (fr _ (initBpfLog true _) [] rfl (by simp [initBpfLog]) rfl).2
  · exact (rr _ (initBpfLog false _) [] rfl (by simp [initBpfLog]) rfl rfl).1
  · exact (rr _ (initBpfLog false _) [] rfl (by simp [initBpfLog]) rfl rfl).2.2
  · exact (rr _ (initBpfLog false _) [] rfl (by simp [initBpfLog]) rfl rfl).2.1
  · (simp_all [initBpfLog, applyLogChunk, stepBpfLog, runBpfLog, traceStream, ValidBpfLog, bpfLogWitnessOps]; done)
  · (simp_all [initBpfLog, applyLogChunk, stepBpfLog, runBpfLog, traceStream, ValidBpfLog, bpfLogWitnessOps]; done)
  · (simp_all [initBpfLog, applyLogChunk, stepBpfLog, runBpfLog, traceStream, ValidBpfLog, bpfLogWitnessOps]; done)
  · (simp_all [initBpfLog, applyLogChunk, stepBpfLog, runBpfLog, traceStream, ValidBpfLog, bpfLogWitnessOps]; done)
  · (simp_all [initBpfLog, applyLogChunk, stepBpfLog, runBpfLog, traceStream, ValidBpfLog, bpfLogWitnessOps]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfLog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [applyLogChunk, traceStream])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfLog]) <;> (repeat' split) <;> first | rfl | grind [applyLogChunk, traceStream]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfLog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [applyLogChunk, traceStream])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfLog]) <;> (repeat' split) <;> first | rfl | grind [applyLogChunk, traceStream]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfLog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [applyLogChunk, traceStream])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfLog]) <;> (repeat' split) <;> first | rfl | grind [applyLogChunk, traceStream]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfLog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [applyLogChunk, traceStream])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfLog]) <;> (repeat' split) <;> first | rfl | grind [applyLogChunk, traceStream]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfLog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [applyLogChunk, traceStream])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfLog]) <;> (repeat' split) <;> first | rfl | grind [applyLogChunk, traceStream]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfLog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [applyLogChunk, traceStream])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfLog]) <;> (repeat' split) <;> first | rfl | grind [applyLogChunk, traceStream]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfLog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [applyLogChunk, traceStream])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfLog]) <;> (repeat' split) <;> first | rfl | grind [applyLogChunk, traceStream]))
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
