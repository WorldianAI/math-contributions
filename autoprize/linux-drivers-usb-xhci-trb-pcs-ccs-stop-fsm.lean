/-
  AutoPrize (autoprize.org), problem linux-drivers-usb-xhci-trb-pcs-ccs-stop-fsm
  Accepted 2026-12-31, proof id 60221, first solver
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
theorem dm (x n : Nat) (p : 0 < n) : (x % n + 1 = n → (x + 1) % n = 0 ∧ (x + 1) / n = x / n + 1) ∧ (x % n + 1 ≠ n → (x + 1) % n = x % n + 1 ∧ (x + 1) / n = x / n) := by
  have e := Nat.div_add_mod x n; have l := Nat.mod_lt x p
  constructor
  · intro h; have z : x + 1 = n * (x / n + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [z]; exact ⟨Nat.mul_mod_right _ _, Nat.mul_div_cancel_left _ p⟩
  · intro h; have z : x + 1 = n * (x / n) + (x % n + 1) := by omega
    have l2 : x % n + 1 < n := by omega
    constructor
    · rw [z, Nat.mul_add_mod, Nat.mod_eq_of_lt l2]
    · rw [z, Nat.mul_add_div p, Nat.div_eq_of_lt l2]; rfl
theorem py (q : Nat) : ((q + 1) % 2 == 0) = !(q % 2 == 0) := by
  rcases Nat.mod_two_eq_zero_or_one q with h | h
  · rw [h, show (q + 1) % 2 = 1 by omega]; rfl
  · rw [h, show (q + 1) % 2 = 0 by omega]; rfl
theorem kk (e d n : Nat) (p : 0 < n) (a : d ≤ e) (b : e - d ≤ n) (c : e % n = d % n) : (e = d) ∨ (e = d + n) := by
  have x := Nat.div_add_mod e n; have y := Nat.div_add_mod d n; have z : d / n ≤ e / n := Nat.div_le_div_right a
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le z; rw [hk, Nat.mul_add] at x
  have : n * k ≤ n * 1 := by omega
  have k1 := Nat.le_of_mul_le_mul_left this p
  rcases (show k = 0 ∨ k = 1 by omega) with g | g
  · subst g; left; omega
  · subst g; right; omega
theorem k2 (s : XhciState) (h : ValidXhci s) : (s.enqTotal = s.deqTotal ↔ (s.enqIdx = s.deqIdx ∧ s.pcs = s.ccs)) ∧ (s.enqTotal = s.deqTotal + s.usable ↔ (s.enqIdx = s.deqIdx ∧ s.pcs = !s.ccs)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have A : s.enqTotal = s.deqTotal → s.enqIdx = s.deqIdx ∧ s.pcs = s.ccs := fun e => ⟨by rw [h5, h6, e], by rw [h7, h8, e]⟩
  have B : s.enqTotal = s.deqTotal + s.usable → s.enqIdx = s.deqIdx ∧ s.pcs = !s.ccs := fun e => ⟨by rw [h5, h6, e, Nat.add_mod_right], by rw [h7, h8, e, Nat.add_div_right _ h1]; exact py _⟩
  have K : s.enqIdx = s.deqIdx → _ := fun e => kk _ _ _ h1 h3 h4 (by rw [← h5, ← h6, e])
  refine ⟨⟨A, fun q => ?_⟩, ⟨B, fun q => ?_⟩⟩
  · rcases K q.1 with g | g
    · exact g
    · have z := (B g).2; rw [q.2] at z; cases w : s.ccs <;> rw [w] at z <;> cases z
  · rcases K q.1 with g | g
    · have z := (A g).2; rw [q.2] at z; cases w : s.ccs <;> rw [w] at z <;> cases z
    · exact g
theorem nf (s : XhciState) (h : ValidXhci s) (c : ¬ isRingFull s = true) : s.enqTotal + 1 - s.deqTotal ≤ s.usable := by
  have a := h.2.2.1; have b := h.2.2.2.1
  by_cases e : s.enqTotal = s.deqTotal + s.usable
  · have q := (k2 s h).2.1 e; refine absurd ?_ c; simp only [isRingFull, q.1, q.2]; cases s.ccs <;> simp
  · omega
theorem sl (v : Bool) (l : List Bool) : ∀ i, (setAt i v l).length = l.length ∧ ∀ j, i < l.length → getAt j (setAt i v l) = if j = i then some v else getAt j l := by
  induction l with
  | nil => intro i; exact ⟨by simp [setAt], fun j h => (by cases h)⟩
  | cons b t ih => intro i; cases i with
    | zero => refine ⟨rfl, fun j _ => ?_⟩; cases j with
      | zero => rfl
      | succ j => rw [if_neg (by omega)]; rfl
    | succ i => refine ⟨congrArg (· + 1) (ih i).1, fun j h => ?_⟩; cases j with
      | zero => rw [if_neg (by omega)]; rfl
      | succ j => have q := (ih i).2 j (Nat.lt_of_succ_lt_succ h); show getAt j (setAt i v t) = _; rw [q]; simp only [Nat.add_right_cancel_iff]; rfl
theorem mf (n : Nat) : (mkFalseList n).length = n ∧ ∀ i, i < n → getAt i (mkFalseList n) = some false := by
  induction n with
  | zero => exact ⟨rfl, fun i h => (by cases h)⟩
  | succ n ih => refine ⟨congrArg (· + 1) ih.1, fun i h => ?_⟩; cases i with
    | zero => rfl
    | succ i => exact ih.2 i (Nat.lt_of_succ_lt_succ h)
theorem ii (u : Nat) : ValidXhci (initXhci u) := by
  have p : 0 < max 1 u := by omega
  exact ⟨p, (mf _).1, Nat.le_refl _, Nat.zero_le _, (Nat.zero_mod _).symm, (Nat.zero_mod _).symm, by show true = _; rw [show (initXhci u).enqTotal = 0 from rfl, Nat.zero_div]; rfl, by show true = _; rw [show (initXhci u).deqTotal = 0 from rfl, Nat.zero_div]; rfl, fun i h => (mf _).2 i h⟩
theorem ei (s : XhciState) (h : ValidXhci s) : s.enqIdx < s.trbCycle.length := by rw [h.2.1, h.2.2.2.2.1]; exact Nat.mod_lt _ h.1
theorem en (s : XhciState) (h : ValidXhci s) : ((s.enqIdx + 1 == s.usable) = true → (s.enqTotal + 1) % s.usable = 0 ∧ (!s.pcs) = ((s.enqTotal + 1) / s.usable % 2 == 0)) ∧ (¬ (s.enqIdx + 1 == s.usable) = true → (s.enqTotal + 1) % s.usable = s.enqIdx + 1 ∧ s.pcs = ((s.enqTotal + 1) / s.usable % 2 == 0)) := by
  have q := dm s.enqTotal s.usable h.1; simp only [beq_iff_eq]; rw [h.2.2.2.2.2.2.1, h.2.2.2.2.1]
  exact ⟨fun c => ⟨(q.1 c).1, by rw [(q.1 c).2, py]⟩, fun c => ⟨(q.2 c).1, by rw [(q.2 c).2]⟩⟩
theorem de (s : XhciState) (h : ValidXhci s) : ((s.deqIdx + 1 == s.usable) = true → (s.deqTotal + 1) % s.usable = 0 ∧ (!s.ccs) = ((s.deqTotal + 1) / s.usable % 2 == 0)) ∧ (¬ (s.deqIdx + 1 == s.usable) = true → (s.deqTotal + 1) % s.usable = s.deqIdx + 1 ∧ s.ccs = ((s.deqTotal + 1) / s.usable % 2 == 0)) := by
  have q := dm s.deqTotal s.usable h.1; simp only [beq_iff_eq]; rw [h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.1]
  exact ⟨fun c => ⟨(q.1 c).1, by rw [(q.1 c).2, py]⟩, fun c => ⟨(q.2 c).1, by rw [(q.2 c).2]⟩⟩
--nohint dm
--nohint py
--nohint kk
--nohint k2
--nohint nf
--nohint sl
--nohint mf
--nohint ii
--nohint ei
--nohint en
--nohint de

set_option maxHeartbeats 0 in
theorem step_ok (s : XhciState) (op : XhciOp) (h : ValidXhci s) : ValidXhci (stepXhci s op) := by
  have hv0 := h
  simp only [ValidXhci] at h
  cases op <;> (try simp only [stepXhci]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidXhci]); (repeat' apply And.intro)))
  · omega
  · exact (sl _ _ _).1.trans h.2.1
  · omega
  · rename_i c _; exact nf s h c
  · rename_i c; exact ((en s h).1 c).1.symm
  · omega
  · rename_i c; exact ((en s h).1 c).2
  · grind [isRingFull]
  · rename_i c; have c : s.enqIdx + 1 = s.usable := by simpa using c
    intro i l; rw [(sl _ _ _).2 i (ei s h), if_neg (Nat.not_lt_zero _), Bool.not_not]; split
    · rfl
    · rw [h.2.2.2.2.2.2.2.2 i l, if_pos (by omega)]
  · omega
  · exact (sl _ _ _).1.trans h.2.1
  · omega
  · rename_i c _; exact nf s h c
  · rename_i c; exact ((en s h).2 c).1.symm
  · omega
  · rename_i c; exact ((en s h).2 c).2
  · grind [isRingFull]
  · intro i l; rw [(sl _ _ _).2 i (ei s h)]; split
    · rw [if_pos (by omega)]
    · rw [h.2.2.2.2.2.2.2.2 i l]; by_cases z : i < s.enqIdx
      · rw [if_pos z, if_pos (by omega)]
      · rw [if_neg z, if_neg (by omega)]
  · omega
  · omega
  · grind [getAt, isRingEmpty]
  · omega
  · omega
  · rename_i c; exact ((de s h).1 c).1.symm
  · grind [getAt, isRingEmpty]
  · rename_i c; exact ((de s h).1 c).2
  · grind [getAt, isRingEmpty]
  · omega
  · omega
  · grind [getAt, isRingEmpty]
  · omega
  · omega
  · rename_i c; exact ((de s h).2 c).1.symm
  · grind [getAt, isRingEmpty]
  · rename_i c; exact ((de s h).2 c).2
  · grind [getAt, isRingEmpty]
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · grind [getAt]
theorem run_ok (ops : List XhciOp) : ∀ s, ValidXhci s → ValidXhci (runXhci s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ (ii _)
  · exact (k2 _ (by assumption)).1
  · exact (k2 _ (by assumption)).2
  · (simp_all [setAt, getAt, mkFalseList, initXhci, isRingFull, isRingEmpty, stepXhci, runXhci, ValidXhci, xhciWitnessTrace]; done)
  · (simp_all [setAt, getAt, mkFalseList, initXhci, isRingFull, isRingEmpty, stepXhci, runXhci, ValidXhci, xhciWitnessTrace]; done)
  · (simp_all [setAt, getAt, mkFalseList, initXhci, isRingFull, isRingEmpty, stepXhci, runXhci, ValidXhci, xhciWitnessTrace]; done)
  · (simp_all [setAt, getAt, mkFalseList, initXhci, isRingFull, isRingEmpty, stepXhci, runXhci, ValidXhci, xhciWitnessTrace]; done)
  · (simp_all [setAt, getAt, mkFalseList, initXhci, isRingFull, isRingEmpty, stepXhci, runXhci, ValidXhci, xhciWitnessTrace]; done)
  · (simp_all [setAt, getAt, mkFalseList, initXhci, isRingFull, isRingEmpty, stepXhci, runXhci, ValidXhci, xhciWitnessTrace]; done)
  · (simp_all [setAt, getAt, mkFalseList, initXhci, isRingFull, isRingEmpty, stepXhci, runXhci, ValidXhci, xhciWitnessTrace]; done)
  · (simp_all [setAt, getAt, mkFalseList, initXhci, isRingFull, isRingEmpty, stepXhci, runXhci, ValidXhci, xhciWitnessTrace]; done)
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
