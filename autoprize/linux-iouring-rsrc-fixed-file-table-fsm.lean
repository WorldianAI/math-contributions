/-
  AutoPrize (autoprize.org), problem linux-iouring-rsrc-fixed-file-table-fsm
  Accepted 2026-12-31, proof id 60197, first solver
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
theorem sl (l : List (Option Nat)) : ∀ i v, (setSlot i v l).length = l.length := by
  induction l with
  | nil => intro i v; cases i <;> rfl
  | cons a t ih => intro i v; cases i with
    | zero => rfl
    | succ i => simp only [setSlot, List.length_cons, ih]
theorem se (l : List (Option Nat)) (i : Nat) (v : Option Nat) : setSlot i v l = [] ↔ l = [] := by rw [← List.length_eq_zero_iff, sl, List.length_eq_zero_iff]
theorem cn (l : List (Option Nat)) (x : Nat) : ∀ i, getSlot i l = some none → countSome (setSlot i (some x) l) = countSome l + 1 := by
  induction l with
  | nil => intro i h; cases i <;> cases h
  | cons a t ih => intro i h; cases i with
    | zero => have g : a = none := Option.some.inj h
              subst g; simp only [setSlot, countSome]; omega
    | succ i => have := ih i h; cases a <;> simp only [setSlot, countSome] <;> omega
theorem cs (l : List (Option Nat)) (c x : Nat) : ∀ i, getSlot i l = some (some c) → countSome (setSlot i (some x) l) = countSome l ∧ countSome (setSlot i none l) + 1 = countSome l := by
  induction l with
  | nil => intro i h; cases i <;> cases h
  | cons a t ih => intro i h; cases i with
    | zero => have g : a = some c := Option.some.inj h
              subst g; simp only [setSlot, countSome]; exact ⟨trivial, by omega⟩
    | succ i => have := ih i h; cases a <;> simp only [setSlot, countSome] <;> omega
theorem cl (l : List (Option Nat)) : countSome l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a t ih => cases a <;> simp only [countSome, List.length_cons] <;> omega
theorem cr (n : Nat) : countSome (List.replicate n none) = 0 ∧ AllPosFd (List.replicate n none) := by
  induction n with
  | zero => exact ⟨rfl, trivial⟩
  | succ n ih => exact ih
theorem sp (l : List (Option Nat)) (v : Option Nat) (p : ∀ f, v = some f → 0 < f) : ∀ i, AllPosFd l → AllPosFd (setSlot i v l) := by
  induction l with
  | nil => intro i _; cases i <;> trivial
  | cons a t ih => intro i h; have ht : AllPosFd t := by cases a; exact h; exact h.2
                   cases i with
                   | zero => cases v with
                     | none => exact ht
                     | some f => exact ⟨p f rfl, ht⟩
                   | succ i => cases a with
                     | none => exact ih i ht
                     | some f => exact ⟨h.1, ih i ht⟩
theorem sg (l : List (Option Nat)) : ∀ i, l.length ≤ i → getSlot i l = none := by
  induction l with
  | nil => intro i _; cases i <;> rfl
  | cons a t ih => intro i h; cases i with
    | zero => cases h
    | succ i => exact ih i (Nat.le_of_succ_le_succ h)
--nohint sl
--nohint se
--nohint cn
--nohint cs
--nohint cl
--nohint cr
--nohint sp
--nohint sg

set_option maxHeartbeats 0 in
theorem step_ok (s : RsrcFileState) (op : RsrcFileOp) (h : ValidRsrcFile s) : ValidRsrcFile (stepRsrcFile s op) := by
  simp only [ValidRsrcFile] at h
  cases op <;> (try simp only [stepRsrcFile]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRsrcFile]); (repeat' apply And.intro)))
  · grind []
  · exact (cr _).1.symm
  · omega
  · exact (cr _).2
  · grind []
  · grind []
  · exact h.1.trans (se _ _ _).symm
  · rename_i c; simp only [Bool.and_eq_true, beq_iff_eq] at c; rw [cn _ _ _ c.2]; have := h.2.1; omega
  · rename_i i f c; simp only [Bool.and_eq_true, beq_iff_eq] at c; have a := cn _ f _ c.2; have b := cl (setSlot i (some f) s.slots); have := h.2.1; omega
  · rename_i c; simp only [Bool.and_eq_true, decide_eq_true_eq] at c; exact sp _ _ (fun f e => by cases e; exact c.1.2) _ h.2.2.2.1
  · omega
  · omega
  · exact h.1.trans (se _ _ _).symm
  · rename_i g; rw [(cs _ _ _ _ g).1]; exact h.2.1
  · rw [sl]; exact h.2.2.1
  · rename_i c _ _ _; simp only [Bool.and_eq_true, decide_eq_true_eq] at c; exact sp _ _ (fun f e => by cases e; exact c.2) _ h.2.2.2.1
  · omega
  · omega
  · exact h.1.trans (se _ _ _).symm
  · rename_i g; have := (cs _ _ 0 _ g).2; have := h.2.1; omega
  · rw [sl]; have := h.2.2.1; omega
  · exact sp _ _ (fun f e => by cases e) _ h.2.2.2.1
  · omega
  · rename_i g; have := (cs _ _ 0 _ g).2; have := h.2.1; have := h.2.2.2.2.2; omega
  · grind []
  · grind [countSome]
  · omega
  · grind [AllPosFd]
  · grind []
  · omega
theorem run_ok (ops : List RsrcFileOp) : ∀ s, ValidRsrcFile s → ValidRsrcFile (runRsrcFile s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidRsrcFile (initRsrcFile ) := by
  first | (simp [ValidRsrcFile, initRsrcFile, getSlot, setSlot, countSome, AllPosFd]; done) | grind [ValidRsrcFile, initRsrcFile, getSlot, setSlot, countSome, AllPosFd] | (simp [ValidRsrcFile, initRsrcFile, getSlot, setSlot, countSome, AllPosFd]; omega)
theorem reach_ok  (ops : List RsrcFileOp) : ValidRsrcFile (runRsrcFile (initRsrcFile ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runRsrcFile (initRsrcFile ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRsrcFile, initRsrcFile, getSlot, setSlot, countSome, AllPosFd]; done) | grind [ValidRsrcFile, initRsrcFile, getSlot, setSlot, countSome, AllPosFd] | (simp [ValidRsrcFile, initRsrcFile, getSlot, setSlot, countSome, AllPosFd]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRsrcFile]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getSlot, setSlot, countSome, AllPosFd])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRsrcFile]) <;> (repeat' split) <;> first | rfl | grind [getSlot, setSlot, countSome, AllPosFd]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRsrcFile]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getSlot, setSlot, countSome, AllPosFd])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRsrcFile]) <;> (repeat' split) <;> first | rfl | grind [getSlot, setSlot, countSome, AllPosFd]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRsrcFile]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getSlot, setSlot, countSome, AllPosFd])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRsrcFile]) <;> (repeat' split) <;> first | rfl | grind [getSlot, setSlot, countSome, AllPosFd]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRsrcFile]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getSlot, setSlot, countSome, AllPosFd])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRsrcFile]) <;> (repeat' split) <;> first | rfl | grind [getSlot, setSlot, countSome, AllPosFd]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRsrcFile]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getSlot, setSlot, countSome, AllPosFd])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRsrcFile]) <;> (repeat' split) <;> first | rfl | grind [getSlot, setSlot, countSome, AllPosFd]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRsrcFile]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getSlot, setSlot, countSome, AllPosFd])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRsrcFile]) <;> (repeat' split) <;> first | rfl | grind [getSlot, setSlot, countSome, AllPosFd]))
  · (simp_all [getSlot, setSlot, countSome, AllPosFd, initRsrcFile, stepRsrcFile, runRsrcFile, ValidRsrcFile, rsrcFileWitnessTrace]; done)
  · (simp_all [getSlot, setSlot, countSome, AllPosFd, initRsrcFile, stepRsrcFile, runRsrcFile, ValidRsrcFile, rsrcFileWitnessTrace]; done)
  · (simp_all [getSlot, setSlot, countSome, AllPosFd, initRsrcFile, stepRsrcFile, runRsrcFile, ValidRsrcFile, rsrcFileWitnessTrace]; done)
  · (simp_all [getSlot, setSlot, countSome, AllPosFd, initRsrcFile, stepRsrcFile, runRsrcFile, ValidRsrcFile, rsrcFileWitnessTrace]; done)
  · rename_i s i f c; simp only [stepRsrcFile, sg _ _ c]; rw [if_neg (by simp)]
  · rename_i s i f c; simp only [stepRsrcFile, sg _ _ c]; rw [if_neg (by simp)]
  · rename_i s i f c; simp only [stepRsrcFile, sg _ _ c]; split <;> rfl
  · rename_i s i f c; simp only [stepRsrcFile, sg _ _ c]; split <;> rfl
  · (simp_all [getSlot, setSlot, countSome, AllPosFd, initRsrcFile, stepRsrcFile, runRsrcFile, ValidRsrcFile, rsrcFileWitnessTrace]; done)
  · (simp_all [getSlot, setSlot, countSome, AllPosFd, initRsrcFile, stepRsrcFile, runRsrcFile, ValidRsrcFile, rsrcFileWitnessTrace]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
