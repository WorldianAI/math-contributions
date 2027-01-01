/-
  AutoPrize (autoprize.org), problem linux-mm-frontswap-map-bitmap-coherence-overwrite-invalidate
  Accepted 2026-12-31, proof id 60784, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem countTrue_append (l m : List Bool) : countTrue (l ++ m) = countTrue l + countTrue m := by
  induction l <;> first | grind [countTrue] | grind (splits := 20) [countTrue, Option.isSome]
theorem countTrue_app_add  (l m : List Bool) : countTrue  (l ++ m) = countTrue  l + countTrue  m := by
  induction l <;> first | grind [countTrue] | grind (splits := 20) [countTrue, Option.isSome]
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
theorem countTrue_ml_hh  (l : List Bool) (e : Bool) (h : e ∈ l) : countTrue  [e] ≤ countTrue  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countTrue]; omega
                    · have := ih g; simp only [countTrue] at *; omega
grind_pattern countTrue_ml_hh => countTrue  l, e ∈ l
--auto
def b1 (b : Bool) : Nat := if b then 1 else 0
theorem bl (i : Nat) (v : Bool) (l : List Bool) : (setBit i v l).length = l.length := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons a t ih => cases i with
    | zero => rfl
    | succ i => exact congrArg (· + 1) (ih i)
theorem ol (i : Nat) (v : Option Nat) (l : List (Option Nat)) : (setOpt i v l).length = l.length := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons a t ih => cases i with
    | zero => rfl
    | succ i => exact congrArg (· + 1) (ih i)
theorem bg (i j : Nat) (v : Bool) (l : List Bool) (h : i < l.length) : getBit j (setBit i v l) = if j = i then v else getBit j l := by
  induction l generalizing i j with
  | nil => exact absurd h (Nat.not_lt_zero _)
  | cons a t ih => cases i <;> cases j
                   · rfl
                   · rfl
                   · rfl
                   · rename_i i j; have := ih i j (Nat.lt_of_succ_lt_succ h); simp only [Nat.add_right_cancel_iff]; exact this
theorem og (i j : Nat) (v : Option Nat) (l : List (Option Nat)) (h : i < l.length) : getOpt j (setOpt i v l) = if j = i then v else getOpt j l := by
  induction l generalizing i j with
  | nil => exact absurd h (Nat.not_lt_zero _)
  | cons a t ih => cases i <;> cases j
                   · rfl
                   · rfl
                   · rfl
                   · rename_i i j; have := ih i j (Nat.lt_of_succ_lt_succ h); simp only [Nat.add_right_cancel_iff]; exact this
theorem oo (i : Nat) (l : List (Option Nat)) : setOpt i (getOpt i l) l = l := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons a t ih => cases i with
    | zero => rfl
    | succ i => exact congrArg (a :: ·) (ih i)
theorem tc (i : Nat) (v : Bool) (l : List Bool) (h : i < l.length) : countTrue (setBit i v l) + b1 (getBit i l) = countTrue l + b1 v ∧ b1 (getBit i l) ≤ countTrue l := by
  induction l generalizing i with
  | nil => exact absurd h (Nat.not_lt_zero _)
  | cons a t ih => cases i with
    | zero => refine ⟨?_, ?_⟩
              · show b1 v + countTrue t + b1 a = b1 a + countTrue t + b1 v; omega
              · show b1 a ≤ b1 a + countTrue t; omega
    | succ i => have := ih i (Nat.lt_of_succ_lt_succ h); refine ⟨?_, ?_⟩
                · show b1 a + countTrue (setBit i v t) + b1 (getBit i t) = b1 a + countTrue t + b1 v; omega
                · show b1 (getBit i t) ≤ b1 a + countTrue t; omega
theorem sc (i : Nat) (v : Option Nat) (l : List (Option Nat)) (h : i < l.length) : countSome (setOpt i v l) + b1 (getOpt i l).isSome = countSome l + b1 v.isSome := by
  induction l generalizing i with
  | nil => exact absurd h (Nat.not_lt_zero _)
  | cons a t ih => cases i with
    | zero => show b1 v.isSome + countSome t + b1 a.isSome = b1 a.isSome + countSome t + b1 v.isSome; omega
    | succ i => have := ih i (Nat.lt_of_succ_lt_succ h); show b1 a.isSome + countSome (setOpt i v t) + b1 (getOpt i t).isSome = b1 a.isSome + countSome t + b1 v.isSome; omega
theorem dc (i : Nat) (v : Bool) (d : Option Nat) (l : List Bool) (m : List (Option Nat)) (h : i < l.length) (g : i < m.length) : countDiskOnly (setBit i v l) (setOpt i d m) + b1 (!getBit i l && (getOpt i m).isSome) = countDiskOnly l m + b1 (!v && d.isSome) := by
  induction l generalizing i m with
  | nil => exact absurd h (Nat.not_lt_zero _)
  | cons a t ih => cases m with
    | nil => exact absurd g (Nat.not_lt_zero _)
    | cons c r => cases i with
      | zero => show b1 (!v && d.isSome) + countDiskOnly t r + b1 (!a && c.isSome) = b1 (!a && c.isSome) + countDiskOnly t r + b1 (!v && d.isSome); omega
      | succ i => have := ih i r (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ g)
                  show b1 (!a && c.isSome) + countDiskOnly (setBit i v t) (setOpt i d r) + b1 (!getBit i t && (getOpt i r).isSome) = b1 (!a && c.isSome) + countDiskOnly t r + b1 (!v && d.isSome); omega
theorem tl (l : List Bool) : countTrue l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a t ih => simp only [countTrue, List.length_cons]; split <;> omega
theorem gen (s s' : FrontswapState) (h : ValidFrontswap s) (i : Nat) (l : i < s.maxPages) (v : Bool) (b d t : Option Nat)
    (k1 : v = true ↔ b.isSome = true) (k2 : (if v then b else d) = t) (e0 : s'.maxPages = s.maxPages)
    (e1 : s'.frontswapMap = setBit i v s.frontswapMap) (e2 : s'.backend = setOpt i b s.backend) (e3 : s'.disk = setOpt i d s.disk) (e4 : s'.swapTruth = setOpt i t s.swapTruth)
    (c : b1 (getBit i s.frontswapMap) ≤ s.fsPages → s'.fsPages + b1 (getBit i s.frontswapMap) = s.fsPages + b1 v) : ValidFrontswap s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have q1 := tc i v _ (h1 ▸ l); have q2 := sc i t _ (h4 ▸ l); have q3 := dc i v d _ _ (h1 ▸ l) (h3 ▸ l)
  have c := c (by omega)
  have p : s'.fsPages = countTrue s'.frontswapMap := by rw [e1]; omega
  have w := h8 i l
  have x1 : b1 (getBit i s.frontswapMap) + b1 (!getBit i s.frontswapMap && (getOpt i s.disk).isSome) = b1 (getOpt i s.swapTruth).isSome := by
    rw [← w.2]; simp only [readSlot]; cases z : getBit i s.frontswapMap
    · simp [b1]
    · simp only [if_true, w.1.1 z]; rfl
  have x2 : b1 v + b1 (!v && d.isSome) = b1 t.isSome := by
    rw [← k2]; cases v
    · simp [b1]
    · simp only [if_true, k1.1 rfl]; rfl
  refine ⟨by rw [e1, bl, e0]; exact h1, by rw [e2, ol, e0]; exact h2, by rw [e3, ol, e0]; exact h3, by rw [e4, ol, e0]; exact h4, p, ?_, by rw [e1, e3, e4]; omega, fun j m => ?_⟩
  · rw [p, e0, ← h1, ← bl i v s.frontswapMap, ← e1]; exact tl _
  · rw [e0] at m; simp only [readSlot]; rw [e1, e2, e3, e4, bg _ _ _ _ (h1 ▸ l), og _ _ _ _ (h2 ▸ l), og _ _ _ _ (h3 ▸ l), og _ _ _ _ (h4 ▸ l)]
    by_cases z : j = i
    · simp only [if_pos z]; exact ⟨k1, k2⟩
    · simp only [if_neg z]; exact h8 j m
theorem ml (α : Type) (x : α) (n : Nat) : (mkList α x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + 1) ih
theorem mb (n i : Nat) : getBit i (mkList Bool false n) = false := by
  induction n generalizing i with
  | zero => cases i <;> rfl
  | succ n ih => cases i with
    | zero => rfl
    | succ i => exact ih i
theorem mo (n i : Nat) : getOpt i (mkList (Option Nat) none n) = none := by
  induction n generalizing i with
  | zero => cases i <;> rfl
  | succ n ih => cases i with
    | zero => rfl
    | succ i => exact ih i
theorem mc (n : Nat) : countTrue (mkList Bool false n) = 0 ∧ countSome (mkList (Option Nat) none n) = 0 ∧ countDiskOnly (mkList Bool false n) (mkList (Option Nat) none n) = 0 := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih => exact ⟨by show 0 + countTrue _ = 0; rw [ih.1], by show 0 + countSome _ = 0; rw [ih.2.1], by show 0 + countDiskOnly _ _ = 0; rw [ih.2.2]⟩
theorem mv (s : FrontswapState) (e1 : s.frontswapMap = mkList Bool false s.maxPages) (e2 : s.backend = mkList (Option Nat) none s.maxPages) (e3 : s.disk = mkList (Option Nat) none s.maxPages) (e4 : s.swapTruth = mkList (Option Nat) none s.maxPages) (e5 : s.fsPages = 0) : ValidFrontswap s := by
  obtain ⟨a, b, c⟩ := mc s.maxPages
  refine ⟨by rw [e1, ml], by rw [e2, ml], by rw [e3, ml], by rw [e4, ml], by rw [e1, e5, a], by rw [e5]; exact Nat.zero_le _, by rw [e1, e3, e4, a, b, c], fun j _ => ?_⟩
  simp only [readSlot]; rw [e1, e2, e3, e4, mb, mo]; simp
theorem step_ok (s : FrontswapState) (o : FrontswapOp) (h : ValidFrontswap s) : ValidFrontswap (stepFrontswap s o) := by
  cases o with
  | swapWrite i x a =>
    simp only [stepFrontswap]; split
    · exact h
    · rename_i z; split
      · refine gen s _ h i (Nat.lt_of_not_le z) true (some x) (getOpt i s.disk) (some x) ⟨fun _ => rfl, fun _ => rfl⟩ rfl rfl rfl rfl (oo _ _).symm rfl (fun _ => ?_)
        cases y : getBit i s.frontswapMap <;> simp [b1]
      · refine gen s _ h i (Nat.lt_of_not_le z) false none (some x) (some x) ⟨fun e => (by cases e), fun e => (by cases e)⟩ rfl rfl rfl rfl rfl rfl (fun k => ?_)
        cases y : getBit i s.frontswapMap <;> rw [y] at k <;> simp [b1] at k ⊢; omega
  | invalidatePage i =>
    simp only [stepFrontswap]; split
    · exact h
    · rename_i z
      refine gen s _ h i (Nat.lt_of_not_le z) false none none none ⟨fun e => (by cases e), fun e => (by cases e)⟩ rfl rfl rfl rfl rfl rfl (fun k => ?_)
      cases y : getBit i s.frontswapMap <;> rw [y] at k <;> simp [b1] at k ⊢; omega
  | invalidateArea => exact mv _ rfl rfl rfl rfl rfl
theorem k (s : FrontswapState) (h : ValidFrontswap s) (i x : Nat) (l : i < s.maxPages) (g : getBit i s.frontswapMap = true) : getBit i (stepFrontswap s (.swapWrite i x false)).frontswapMap = false ∧ getOpt i (stepFrontswap s (.swapWrite i x false)).backend = none ∧ getOpt i (stepFrontswap s (.swapWrite i x false)).disk = some x ∧ readSlot (stepFrontswap s (.swapWrite i x false)) i = some x ∧ (stepFrontswap s (.swapWrite i x false)).fsPages + 1 = s.fsPages := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have q := (tc i false _ (h1 ▸ l)).2; rw [g] at q; have q : 1 ≤ countTrue s.frontswapMap := q
  simp only [stepFrontswap, readSlot]; rw [if_neg (Nat.not_le_of_lt l)]; simp only [Bool.false_eq_true, ite_false, ite_true, bg _ _ _ _ (h1 ▸ l : i < s.frontswapMap.length), og _ _ _ _ (h2 ▸ l : i < s.backend.length), og _ _ _ _ (h3 ▸ l : i < s.disk.length), g]
  refine ⟨by simp, by simp, by simp, by simp, ?_⟩; omega
theorem k7 (s : FrontswapState) (h : ValidFrontswap s) (i x : Nat) (l : i < s.maxPages) : getBit i (stepFrontswap s (.swapWrite i x true)).frontswapMap = true ∧ readSlot (stepFrontswap s (.swapWrite i x true)) i = some x := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  simp only [stepFrontswap, readSlot]; rw [if_neg (Nat.not_le_of_lt l)]; simp only [Bool.false_eq_true, ite_false, ite_true, bg _ _ _ _ (h1 ▸ l : i < s.frontswapMap.length), og _ _ _ _ (h2 ▸ l : i < s.backend.length)]; simp
theorem k9 (s : FrontswapState) (i : Nat) : readSlot (stepFrontswap s .invalidateArea) i = none := by
  simp only [stepFrontswap, readSlot, mb, mo]; simp
--nohint b1
--nohint bl
--nohint ol
--nohint bg
--nohint og
--nohint oo
--nohint tc
--nohint sc
--nohint dc
--nohint tl
--nohint gen
--nohint ml
--nohint mb
--nohint mo
--nohint mc
--nohint mv
--nohint k
--nohint k7
--nohint k9



theorem run_ok (ops : List FrontswapOp) : ∀ s, ValidFrontswap s → ValidFrontswap (runFrontswap s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i n ops; exact run_ok ops _ (mv _ rfl rfl rfl rfl rfl)
  · exact (k _ (by assumption) _ _ (by assumption) (by assumption)).1
  · exact (k _ (by assumption) _ _ (by assumption) (by assumption)).2.1
  · exact (k _ (by assumption) _ _ (by assumption) (by assumption)).2.2.1
  · exact (k _ (by assumption) _ _ (by assumption) (by assumption)).2.2.2.1
  · exact (k _ (by assumption) _ _ (by assumption) (by assumption)).2.2.2.2
  · grind [ValidFrontswap, stepFrontswap, mkList, getBit, setBit, getOpt, setOpt, countTrue, countSome, countDiskOnly, readSlot, countTrue_append, countTrue_app_add]
  · exact (k7 _ (by assumption) _ _ (by assumption)).1
  · exact (k7 _ (by assumption) _ _ (by assumption)).2
  · rfl
  · exact mb _ _
  · exact k9 _ _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
