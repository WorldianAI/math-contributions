/-
  AutoPrize (autoprize.org), problem linux-arch-arm64-ptrace-sve-vl-exec-zero-fsm
  Accepted 2026-12-31, proof id 59638, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem zeroUpperZ_len_le  (l : List Nat) : (zeroUpperZ  l).length ≤ l.length := by
  induction l <;> first | grind [zeroUpperZ] | grind (splits := 20) [zeroUpperZ, Option.isSome]
theorem zeroUpperZ_len_eq  (l : List Nat) : (zeroUpperZ  l).length = l.length := by
  induction l <;> first | grind [zeroUpperZ] | grind (splits := 20) [zeroUpperZ, Option.isSome]
theorem zl (l : List Nat) : (zeroUpperZ l).length = l.length := by
  cases l <;> simp [zeroUpperZ]
theorem zu (l : List Nat) (q : Nat) (h : 1 ≤ q) (h2 : q < l.length) : (zeroUpperZ l)[q]? = some 0 := by
  cases l with
  | nil => simp at h2
  | cons a t => cases q with
    | zero => omega
    | succ q => simp at h2; simp [zeroUpperZ, h2]
theorem sl (v : Nat) (l : List Nat) : ∀ k, (setGranule k v l).length = l.length := by
  induction l with
  | nil => intro k; cases k <;> rfl
  | cons a t ih => intro k; cases k <;> simp [setGranule, ih]
theorem sn (v : Nat) (l : List Nat) : ∀ k q, k ≠ q → (setGranule k v l)[q]? = l[q]? := by
  induction l with
  | nil => intro k q _; cases k <;> rfl
  | cons a t ih => intro k q h; cases k <;> cases q <;> simp_all [setGranule]
theorem cl (a b : Nat) : 16 ≤ clampVl a b := by
  simp only [clampVl]; split <;> omega
theorem step_ok (s : SveState) (op : SveOp) (h : ValidSve s) : ValidSve (stepSve s op) := by
  have h0 := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hv : ∀ r, validVl (clampVl s.hwMaxVl r) ∧ clampVl s.hwMaxVl r ≤ s.hwMaxVl := by
    intro r; simp only [validVl, clampVl] at *; split <;> omega
  have hq : ∀ r q, clampVl s.hwMaxVl r ≤ q * 16 → q < 16 → (zeroUpperZ s.zReg)[q]? = some 0 := by
    intro r q a b; have := cl s.hwMaxVl r; exact zu _ _ (by omega) (by omega)
  cases op with
  | prSveSetVl r e i =>
    simp only [stepSve]; split
    · exact ⟨h1, h2, h3, h4, h5, (hv r).1, (hv r).2, h8, h9⟩
    · refine ⟨h1, h2, h3, (hv r).1, (hv r).2, (hv r).1, (hv r).2, ?_, ?_⟩
      · dsimp only; split
        · rw [zl]; exact h8
        · exact h8
      · intro q a b; dsimp only at a ⊢; split
        · exact hq r q a b
        · rename_i hc; simp at hc; exact h9 q (by omega) b
  | writeGranule k v =>
    simp only [stepSve]; split
    · rename_i hc; simp at hc
      refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, ?_⟩
      · dsimp only; rw [sl]; exact h8
      · intro q a b; dsimp only at a ⊢; rw [sn _ _ _ _ (by omega)]; exact h9 q a b
    · exact h0
  | execve =>
    simp only [stepSve]
    refine ⟨h1, h2, h3, (hv _).1, (hv _).2, ?_, ?_, ?_, ?_⟩
    · dsimp only; split
      · exact (hv _).1
      · exact h2
    · dsimp only; split
      · exact (hv _).2
      · exact h3
    · dsimp only; rw [zl]; exact h8
    · intro q a b; exact hq _ q a b
theorem ini (a b : Nat) : ValidSve (initSve a b) := by
  have h : ∀ x r, validVl x → validVl (clampVl x r) ∧ clampVl x r ≤ x := by
    intro x r h; simp only [validVl, clampVl] at *; split <;> omega
  have h1 := h 256 a (by simp [validVl])
  have h2 := h _ b h1.1
  refine ⟨h1.1, h2.1, h2.2, h2.1, h2.2, h2.1, h2.2, rfl, ?_⟩
  intro q _ hq; show (List.replicate 16 0)[q]? = some 0; rw [List.getElem?_replicate, if_pos hq]
--nohint ini


theorem run_ok (ops : List SveOp) : ∀ s, ValidSve s → ValidSve (runSve s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ (ini _ _)
  · grind [ValidSve, stepSve, validVl, clampVl, zeroUpperZ, setGranule, zeroUpperZ_len_le, zeroUpperZ_len_eq, zl, zu, sl, sn, cl]
  · grind [ValidSve, stepSve, validVl, clampVl, zeroUpperZ, setGranule, zeroUpperZ_len_le, zeroUpperZ_len_eq, zl, zu, sl, sn, cl]
  · grind [ValidSve, stepSve, validVl, clampVl, zeroUpperZ, setGranule, zeroUpperZ_len_le, zeroUpperZ_len_eq, zl, zu, sl, sn, cl]
  · grind [ValidSve, stepSve, validVl, clampVl, zeroUpperZ, setGranule, zeroUpperZ_len_le, zeroUpperZ_len_eq, zl, zu, sl, sn, cl]
  · rfl
  · (simp_all [validVl, clampVl, zeroUpperZ, setGranule, initSve, stepSve, runSve, ValidSve, sveWitnessTrace, zeroUpperZ_len_le, zeroUpperZ_len_eq, zl, zu, sl, sn, cl]; done)
  · (rename_i s h; (skip) <;> simp_all [ValidSve, stepSve, Option.isSome, validVl, clampVl, zeroUpperZ, setGranule, zeroUpperZ_len_le, zeroUpperZ_len_eq, zl, zu, sl, sn, cl] <;> grind [validVl, clampVl, zeroUpperZ, setGranule, zeroUpperZ_len_le, zeroUpperZ_len_eq, zl, zu, sl, sn, cl])
  · grind [ValidSve, stepSve, validVl, clampVl, zeroUpperZ, setGranule, zeroUpperZ_len_le, zeroUpperZ_len_eq, zl, zu, sl, sn, cl]
  · rfl
  · rfl
  · grind [ValidSve, stepSve, validVl, clampVl, zeroUpperZ, setGranule, zeroUpperZ_len_le, zeroUpperZ_len_eq, zl, zu, sl, sn, cl]
  · rfl
  · grind [ValidSve, stepSve, validVl, clampVl, zeroUpperZ, setGranule, zeroUpperZ_len_le, zeroUpperZ_len_eq, zl, zu, sl, sn, cl]
  · rfl
  · (rename_i s h; (skip) <;> simp_all [ValidSve, stepSve, Option.isSome, validVl, clampVl, zeroUpperZ, setGranule, zeroUpperZ_len_le, zeroUpperZ_len_eq, zl, zu, sl, sn, cl] <;> grind [validVl, clampVl, zeroUpperZ, setGranule, zeroUpperZ_len_le, zeroUpperZ_len_eq, zl, zu, sl, sn, cl])
  · grind [ValidSve, stepSve, validVl, clampVl, zeroUpperZ, setGranule, zeroUpperZ_len_le, zeroUpperZ_len_eq, zl, zu, sl, sn, cl]
  · grind [ValidSve, stepSve, validVl, clampVl, zeroUpperZ, setGranule, zeroUpperZ_len_le, zeroUpperZ_len_eq, zl, zu, sl, sn, cl]
  · (simp_all [validVl, clampVl, zeroUpperZ, setGranule, initSve, stepSve, runSve, ValidSve, sveWitnessTrace, zeroUpperZ_len_le, zeroUpperZ_len_eq, zl, zu, sl, sn, cl]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
