/-
  OpenGoat P vs NP hub - task 29819e67e800
  Points: 60
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 13:16 (UTC+2)
-/
import Mathlib
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.BinaryCircuit

namespace OGSplice
open PEqualNP.MetaComplexity

def stepW (w : List Bool) (g : BinaryGate) : List Bool :=
  w ++ [g.op (w.getD g.left false) (w.getD g.right false)]

def remapG (m : ℕ → ℕ) (g : BinaryGate) : BinaryGate := ⟨g.op, m g.left, m g.right⟩

theorem getD_app_left (l l' : List Bool) (i : ℕ) (h : i < l.length) :
    (l ++ l').getD i false = l.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_oob (l : List Bool) (i : ℕ) (h : l.length ≤ i) : l.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_last (l : List Bool) (a : Bool) : (l ++ [a]).getD l.length false = a := by
  simp [List.getD_eq_getElem?_getD]

theorem stepW_length (w : List Bool) (g : BinaryGate) : (stepW w g).length = w.length + 1 := by
  simp [stepW]

theorem fold_length (gs : List BinaryGate) (w : List Bool) :
    (gs.foldl stepW w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp [List.foldl, ih, stepW_length]; omega

theorem fold_prefix (gs : List BinaryGate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl stepW w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl]
    rw [ih (stepW w g) (by rw [stepW_length]; omega)]
    simp only [stepW]; exact getD_app_left _ _ _ hi

theorem inv (m : ℕ → ℕ) (n off L : ℕ) (y w0 : List Bool) (hy : y.length = n) (hw0 : w0.length = off)
    (hin : ∀ i < n, w0.getD (m i) false = y.getD i false) (hlt : ∀ i < n, m i < off)
    (hmid : ∀ i, n ≤ i → i < n + L → m i = off + (i - n))
    (hout : ∀ i, n + L ≤ i → off + L ≤ m i) :
    ∀ gs : List BinaryGate, gs.length ≤ L →
      ∀ r, (gs.foldl stepW y).getD r false = ((gs.map (remapG m)).foldl stepW w0).getD (m r) false := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ r
    simp only [List.foldl_nil, List.map_nil]
    by_cases hr : r < n
    · rw [hin r hr]
    · rw [getD_oob y r (by omega)]
      by_cases hr2 : r < n + L
      · rw [hmid r (by omega) hr2, getD_oob]; omega
      · rw [getD_oob]; have := hout r (by omega); omega
  | append_singleton gs g ih =>
    intro hlen r
    have ih' := ih (by simp at hlen; omega)
    simp only [List.map_append, List.map_cons, List.map_nil, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set w := gs.foldl stepW y with hw
    set w' := (gs.map (remapG m)).foldl stepW w0 with hw'
    have lw : w.length = n + gs.length := by rw [hw, fold_length, hy]
    have lw' : w'.length = off + gs.length := by rw [hw', fold_length, hw0, List.length_map]
    simp only [List.length_append, List.length_singleton] at hlen
    have hv : g.op (w.getD g.left false) (w.getD g.right false)
        = (remapG m g).op (w'.getD ((remapG m g).left) false) (w'.getD ((remapG m g).right) false) := by
      simp only [remapG]; rw [ih' g.left, ih' g.right]
    simp only [stepW]
    rcases lt_trichotomy r (n + gs.length) with h | h | h
    · rw [getD_app_left _ _ _ (by omega), ih' r]
      have : m r < w'.length := by
        by_cases hr : r < n
        · have := hlt r hr; omega
        · rw [hmid r (by omega) (by omega)]; omega
      rw [getD_app_left _ _ _ this]
    · subst h
      rw [← lw, getD_last, hmid _ (by omega) (by omega)]
      have : off + (w.length - n) = w'.length := by omega
      rw [this, getD_last, hv]
    · rw [getD_oob _ _ (by simp; omega)]
      by_cases hr2 : r < n + L
      · rw [hmid r (by omega) hr2, getD_oob]; simp; omega
      · rw [getD_oob]; have := hout r (by omega); simp; omega

theorem wires_eq (C : BinaryCircuit) (x : List Bool) : C.wires x = C.gates.foldl stepW x := rfl

end OGSplice

open PEqualNP.MetaComplexity OGSplice in
theorem OG.S95665445de43e5600126965f592d8c21 : ∀ (n : ℕ) (k : Fin (n + 1)) (C0 C1 : PEqualNP.MetaComplexity.BinaryCircuit), ∃ C : PEqualNP.MetaComplexity.BinaryCircuit, C.size ≤ C0.size + C1.size + 3 ∧ ∀ x : Fin (n + 1) → Bool, C.eval (List.ofFn x) = if x k then C1.eval (List.ofFn (fun i : Fin n => x (if h : (i : ℕ) < (k : ℕ) then ⟨i, Nat.lt_trans h k.isLt⟩ else ⟨(i : ℕ) + 1, Nat.add_lt_add_right i.isLt 1⟩))) else C0.eval (List.ofFn (fun i : Fin n => x (if h : (i : ℕ) < (k : ℕ) then ⟨i, Nat.lt_trans h k.isLt⟩ else ⟨(i : ℕ) + 1, Nat.add_lt_add_right i.isLt 1⟩))) := by
  intro n k C0 C1
  set L0 := C0.gates.length with hL0
  set L1 := C1.gates.length with hL1
  set T := n + 1 + L0 + L1 with hT
  set Big := T + 3 with hBig
  let ι : ℕ → ℕ := fun i => if i < (k : ℕ) then i else i + 1
  let mA : ℕ → ℕ := fun r => if r < n then ι r else if r < n + L0 then n + 1 + (r - n) else Big
  let mB : ℕ → ℕ := fun r => if r < n then ι r else if r < n + L1 then n + 1 + L0 + (r - n) else Big
  let g1 : BinaryGate := ⟨fun a b => a && b, mB C1.output, k⟩
  let g2 : BinaryGate := ⟨fun a b => a && !b, mA C0.output, k⟩
  let g3 : BinaryGate := ⟨fun a b => a || b, T, T + 1⟩
  refine ⟨⟨C0.gates.map (remapG mA) ++ C1.gates.map (remapG mB) ++ [g1, g2, g3], T + 2⟩, ?_, ?_⟩
  · simp [BinaryCircuit.size, hL0, hL1]; omega
  intro x
  set y := List.ofFn (fun i : Fin n => x (if h : (i : ℕ) < (k : ℕ) then ⟨i, Nat.lt_trans h k.isLt⟩ else ⟨(i : ℕ) + 1, Nat.add_lt_add_right i.isLt 1⟩)) with hy
  set x' := List.ofFn x with hx'
  have ly : y.length = n := by simp [hy]
  have lx' : x'.length = n + 1 := by simp [hx']
  have hιlt : ∀ i < n, ι i < n + 1 := by intro i hi; simp only [ι]; split_ifs <;> omega
  have hxy : ∀ i < n, x'.getD (ι i) false = y.getD i false := by
    intro i hi
    have h1 := hιlt i hi
    simp only [hx', hy, List.getD_eq_getElem?_getD, List.getElem?_ofFn, h1, hi, dite_true, Option.getD_some, ι]
    congr 1; ext; simp only [ι]; split_ifs <;> simp
  set wA := (C0.gates.map (remapG mA)).foldl stepW x' with hwA
  set wB := (C1.gates.map (remapG mB)).foldl stepW wA with hwB
  have lwA : wA.length = n + 1 + L0 := by rw [hwA, fold_length, lx', List.length_map]
  have lwB : wB.length = T := by rw [hwB, fold_length, lwA, List.length_map]
  have hA := inv mA n (n + 1) L0 y x' ly lx'
    (by intro i hi; simp only [mA, hi, if_true]; exact hxy i hi)
    (by intro i hi; simp only [mA, hi, if_true]; exact hιlt i hi)
    (by intro i h1 h2; simp only [mA]; rw [if_neg (by omega), if_pos h2])
    (by intro i h1; simp only [mA]; rw [if_neg (by omega), if_neg (by omega)]; omega)
    C0.gates le_rfl
  have hB := inv mB n (n + 1 + L0) L1 y wA ly lwA
    (by intro i hi; simp only [mB, hi, if_true]; rw [hwA, fold_prefix (C0.gates.map (remapG mA)) x' _ (by rw [lx']; exact hιlt i hi)]; exact hxy i hi)
    (by intro i hi; simp only [mB, hi, if_true]; have := hιlt i hi; omega)
    (by intro i h1 h2; simp only [mB]; rw [if_neg (by omega), if_pos h2])
    (by intro i h1; simp only [mB]; rw [if_neg (by omega), if_neg (by omega)]; omega)
    C1.gates le_rfl
  have e0 : C0.eval y = wB.getD (mA C0.output) false := by
    rw [BinaryCircuit.eval, wires_eq, hA C0.output, ← hwA]
    have hcase : mA C0.output < n + 1 + L0 ∨ mA C0.output = Big := by
      simp only [mA]; split_ifs with h1 h2
      · have := hιlt _ h1; omega
      · omega
      · right; rfl
    rcases hcase with h | h
    · rw [hwB, fold_prefix (C1.gates.map (remapG mB)) wA _ (by rw [lwA]; exact h)]
    · rw [h, getD_oob _ _ (by rw [lwA]; omega), getD_oob _ _ (by rw [lwB]; omega)]
  have e1 : C1.eval y = wB.getD (mB C1.output) false := by
    rw [BinaryCircuit.eval, wires_eq, hB C1.output, ← hwB]
  have ek : wB.getD k false = x k := by
    rw [hwB, fold_prefix (C1.gates.map (remapG mB)) wA _ (by rw [lwA]; omega), hwA, fold_prefix (C0.gates.map (remapG mA)) x' _ (by rw [lx']; exact k.isLt)]
    rw [hx', List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [k.isLt]
  have hp : ∀ r, (wB ++ [g1.op (wB.getD g1.left false) (wB.getD g1.right false)]).getD (mA r) false = wB.getD (mA r) false := by
    intro r
    have hcase : mA r < T ∨ mA r = Big := by
      simp only [mA]; split_ifs with h1 h2
      · have := hιlt _ h1; omega
      · omega
      · right; rfl
    rcases hcase with h | h
    · exact getD_app_left _ _ _ (by rw [lwB]; exact h)
    · rw [h, getD_oob _ _ (by simp [lwB]; omega), getD_oob _ _ (by rw [lwB]; omega)]
  rw [BinaryCircuit.eval, wires_eq, List.foldl_append, List.foldl_append]
  rw [← hwA, ← hwB]
  simp only [List.foldl_cons, List.foldl_nil]
  simp only [stepW]
  set v1 := g1.op (wB.getD g1.left false) (wB.getD g1.right false) with hv1
  have l1 : (wB ++ [v1]).length = T + 1 := by simp [lwB]
  set v2 := g2.op ((wB ++ [v1]).getD g2.left false) ((wB ++ [v1]).getD g2.right false) with hv2
  have l2 : (wB ++ [v1] ++ [v2]).length = T + 2 := by simp [lwB]
  rw [← l2, getD_last]
  have r3l : ((wB ++ [v1]) ++ [v2]).getD g3.left false = v1 := by
    show ((wB ++ [v1]) ++ [v2]).getD T false = v1
    rw [getD_app_left _ _ _ (by rw [l1]; omega), ← lwB, getD_last]
  have r3r : ((wB ++ [v1]) ++ [v2]).getD g3.right false = v2 := by
    show ((wB ++ [v1]) ++ [v2]).getD (T + 1) false = v2
    rw [← l1, getD_last]
  rw [r3l, r3r, hv1, hv2]
  have r2r : (wB ++ [g1.op (wB.getD g1.left false) (wB.getD g1.right false)]).getD g2.right false = x k := by
    show (wB ++ _).getD (k : ℕ) false = x k
    rw [getD_app_left _ _ _ (by rw [lwB]; omega), ek]
  rw [r2r, show g2.left = mA C0.output from rfl, hp, ← e0]
  show ((wB.getD (mB C1.output) false && wB.getD (k : ℕ) false) || (C0.eval y && !x k)) = _
  rw [← e1, ek]
  cases x k <;> simp
