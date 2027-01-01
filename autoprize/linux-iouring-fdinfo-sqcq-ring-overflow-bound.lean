/-
  AutoPrize (autoprize.org), problem linux-iouring-fdinfo-sqcq-ring-overflow-bound
  Accepted 2026-12-31, proof id 61161, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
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
theorem step_ok (s : FdinfoRingState) (o : RingOp) (h : ValidFdinfoRing s) : ValidFdinfoRing (stepFdinfoRing s o) := by
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ha, hb, hc⟩ := h
  cases o with
  | submitSqe =>
    simp only [stepFdinfoRing]; split
    · exact ⟨h1, h2, by dsimp only; omega, by dsimp only; omega, h5, h6, by dsimp only; omega, h8, h9, ha, hb, hc⟩
    · exact h
  | consumeSqe =>
    simp only [stepFdinfoRing]; split
    · exact ⟨h1, h2, by dsimp only; omega, by dsimp only; omega, h5, h6, h7, by dsimp only; omega, h9, ha, hb, hc⟩
    · exact h
  | postCqe i =>
    simp only [stepFdinfoRing]; cases e : s.cqOverflowList with
    | nil =>
      rw [e] at h9; have h9 : s.cqOverflowCount = 0 := h9; split
      · rename_i z; simp only [List.isEmpty_nil, Bool.and_true, decide_eq_true_eq] at z
        exact ⟨h1, h2, h3, h4, by dsimp only; omega, by dsimp only; omega, h7, h8, h9, ha, fun k => by dsimp only at k; omega, by dsimp only; omega⟩
      · rename_i z; simp only [List.isEmpty_nil, Bool.and_true, decide_eq_true_eq] at z
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, by dsimp only; rw [h9]; rfl, ⟨fun _ => Nat.succ_pos _, fun _ => rfl⟩, fun _ => by dsimp only; omega, by dsimp only; omega⟩
    | cons a r =>
      rw [e] at h9; have h9 : s.cqOverflowCount = r.length + 1 := h9; have q := hb (by omega); rw [if_neg (by simp)]
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, by simp only [List.length_append, List.length_cons, List.length_nil]; omega, ⟨fun _ => Nat.succ_pos _, fun _ => rfl⟩, fun _ => q, by dsimp only; omega⟩
  | reapCqe =>
    simp only [stepFdinfoRing]; split
    · cases e : s.cqOverflowList with
      | nil =>
        rw [e] at h9; have h9 : s.cqOverflowCount = 0 := h9
        exact ⟨h1, h2, h3, h4, by dsimp only; omega, by dsimp only; omega, h7, h8, by dsimp only; first | exact h9 | (rw [e]; exact h9), ha, fun k => by dsimp only at k; omega, by dsimp only; omega⟩
      | cons a r =>
        rw [e] at h9; have h9 : s.cqOverflowCount = r.length + 1 := h9; have q := hb (by omega)
        refine ⟨h1, h2, h3, h4, by dsimp only; omega, by dsimp only; omega, h7, h8, by dsimp only; omega, ?_, fun _ => by dsimp only; omega, by dsimp only; omega⟩
        dsimp only; cases r with
        | nil => simp only [List.length_nil] at h9; exact ⟨fun k => (by cases k), fun k => by omega⟩
        | cons b t => simp only [List.length_cons] at h9; exact ⟨fun _ => by omega, fun _ => rfl⟩
    · exact h



theorem run_ok (ops : List RingOp) : ∀ s, ValidFdinfoRing s → ValidFdinfoRing (runFdinfoRing s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidFdinfoRing, initFdinfoRing, sqFill, cqFill]; done) | grind [ValidFdinfoRing, initFdinfoRing, sqFill, cqFill] | (simp [ValidFdinfoRing, initFdinfoRing, sqFill, cqFill]; omega))
  · (simp_all [initFdinfoRing, sqFill, cqFill, stepFdinfoRing, runFdinfoRing, ValidFdinfoRing, fdinfoWitness]; done)
  · (simp_all [initFdinfoRing, sqFill, cqFill, stepFdinfoRing, runFdinfoRing, ValidFdinfoRing, fdinfoWitness]; done)
  · (simp_all [initFdinfoRing, sqFill, cqFill, stepFdinfoRing, runFdinfoRing, ValidFdinfoRing, fdinfoWitness]; done)
  · (simp_all [initFdinfoRing, sqFill, cqFill, stepFdinfoRing, runFdinfoRing, ValidFdinfoRing, fdinfoWitness]; done)
  · (simp_all [initFdinfoRing, sqFill, cqFill, stepFdinfoRing, runFdinfoRing, ValidFdinfoRing, fdinfoWitness]; done)
  · (simp_all [initFdinfoRing, sqFill, cqFill, stepFdinfoRing, runFdinfoRing, ValidFdinfoRing, fdinfoWitness]; done)
  · grind [ValidFdinfoRing, stepFdinfoRing, sqFill, cqFill]
  · grind [ValidFdinfoRing, stepFdinfoRing, sqFill, cqFill]
  · grind [ValidFdinfoRing, stepFdinfoRing, sqFill, cqFill]
  · grind [ValidFdinfoRing, stepFdinfoRing, sqFill, cqFill]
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
