/-
  AutoPrize (autoprize.org), problem linux-fs-btrfs-comp-ws-pool-total-ws-incompressible-fallback
  Accepted 2026-12-31, proof id 61178, first solver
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
theorem gp (s : BtrfsCompState) (a : CompAlgo) (h : ValidBtrfsComp s) : ValidPool (getPool s a) := by
  cases a
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
theorem sp (s : BtrfsCompState) (a : CompAlgo) (p : WsPool) (h : ValidBtrfsComp s) (q : ValidPool p) : ValidBtrfsComp (setPool s a p) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h; cases a
  · exact ⟨h1, q, h3, h4, h5⟩
  · exact ⟨h1, h2, q, h4, h5⟩
  · exact ⟨h1, h2, h3, q, h5⟩
theorem step_ok (s : BtrfsCompState) (o : CompOp) (h : ValidBtrfsComp s) : ValidBtrfsComp (stepBtrfsComp s o) := by
  cases o with
  | getWorkspace a =>
    have ⟨p1, p2, p3, p4, p5⟩ := gp s a h; simp only [stepBtrfsComp]; split
    · refine sp _ _ _ h ⟨p1, p2, ?_, fun _ => p4 ?_, fun k => ?_⟩ <;> dsimp only at * <;> omega
    · split
      · refine sp _ _ _ h ⟨?_, ?_, ?_, fun _ => ?_, fun k => ?_⟩ <;> dsimp only at * <;> omega
      · refine sp _ _ _ h ⟨p1, p2, p3, fun _ => ?_, fun k => ?_⟩ <;> dsimp only at * <;> omega
  | putWorkspace a =>
    have ⟨p1, p2, p3, p4, p5⟩ := gp s a h; simp only [stepBtrfsComp]; split
    · exact h
    · rename_i z; have z : (getPool s a).activeWs ≠ 0 := by simpa using z
      split
      · refine sp _ _ _ h ⟨p1, p2, p3, fun _ => ?_, fun k => ?_⟩ <;> dsimp only at * <;> omega
      · refine sp _ _ _ h ⟨p1, p2, ?_, fun _ => ?_, fun k => ?_⟩ <;> dsimp only at * <;> omega
  | shrinkIdle a =>
    have ⟨p1, p2, p3, p4, p5⟩ := gp s a h; simp only [stepBtrfsComp]; split
    · refine sp _ _ _ h ⟨?_, ?_, ?_, fun _ => ?_, fun k => ?_⟩ <;> dsimp only at * <;> omega
    · exact h
  | compressExtent a r c =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h; simp only [stepBtrfsComp]; split
    · exact ⟨h1, h2, h3, h4, h5, h6⟩
    · rename_i z; simp only [Bool.or_eq_true, not_or, beq_iff_eq] at z; split
      · refine ⟨h1, h2, h3, h4, by simp only [List.length_cons]; omega, fun x m => ?_⟩; rcases List.mem_cons.1 m with m | m
        · rw [m]; exact ⟨by dsimp only; omega, by dsimp only; omega, fun _ => ⟨rfl, by dsimp only; omega⟩, fun k => (by cases k)⟩
        · exact h6 x m
      · refine ⟨h1, h2, h3, h4, by simp only [List.length_cons]; omega, fun x m => ?_⟩; rcases List.mem_cons.1 m with m | m
        · rw [m]; exact ⟨by dsimp only; omega, by dsimp only; omega, fun k => (by cases k), fun _ => ⟨rfl, by dsimp only; omega⟩⟩
        · exact h6 x m
--nohint gp
--nohint sp



theorem run_ok (ops : List CompOp) : ∀ s, ValidBtrfsComp s → ValidBtrfsComp (runBtrfsComp s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidBtrfsComp, initBtrfsComp, getPool, setPool, initPool, ValidPool]; done) | grind [ValidBtrfsComp, initBtrfsComp, getPool, setPool, initPool, ValidPool] | (simp [ValidBtrfsComp, initBtrfsComp, getPool, setPool, initPool, ValidPool]; omega))
  · ((try simp only [ValidBtrfsComp, stepBtrfsComp] at *); (repeat' split) <;> grind [Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, getPool, setPool, initPool, ValidPool, cases CompAlgo])
  · ((try simp only [ValidBtrfsComp, stepBtrfsComp] at *); (repeat' split) <;> grind [Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, getPool, setPool, initPool, ValidPool, cases CompAlgo])
  · ((try simp only [ValidBtrfsComp, stepBtrfsComp] at *); (repeat' split) <;> grind [Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, getPool, setPool, initPool, ValidPool, cases CompAlgo])
  · ((try simp only [ValidBtrfsComp, stepBtrfsComp] at *); (repeat' split) <;> grind [Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, getPool, setPool, initPool, ValidPool, cases CompAlgo])
  · grind [ValidBtrfsComp, stepBtrfsComp, getPool, setPool, initPool, ValidPool]
  · grind [ValidBtrfsComp, stepBtrfsComp, getPool, setPool, initPool, ValidPool]
  · grind [ValidBtrfsComp, stepBtrfsComp, getPool, setPool, initPool, ValidPool]
  · grind [ValidBtrfsComp, stepBtrfsComp, getPool, setPool, initPool, ValidPool]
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
