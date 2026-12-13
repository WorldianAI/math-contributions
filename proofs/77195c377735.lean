/-
  OpenGoat P vs NP hub - task 77195c377735
  Points: 60
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 18:18 (UTC+2)
-/
import Mathlib
import PEqualNP.Defs.Base
import PEqualNP.Defs.BooleanMeasuresDecisionTree
import PEqualNP.Defs.CertificateComplexity

open PEqualNP.Library in
def OGct_path {n : ℕ} : DecisionTree n → (Fin n → Bool) → Finset (Fin n)
  | DecisionTree.leaf _, _ => ∅
  | DecisionTree.query i t0 t1, x => insert i (if x i = true then OGct_path t1 x else OGct_path t0 x)

open PEqualNP.Library in
theorem OGct_card {n : ℕ} (t : DecisionTree n) (x : Fin n → Bool) : (OGct_path t x).card ≤ t.depth := by
  induction t with
  | leaf b => simp [OGct_path]
  | query i t0 t1 ih0 ih1 =>
    simp only [OGct_path, DecisionTree.depth]
    refine (Finset.card_insert_le _ _).trans ?_
    split_ifs
    · have := le_max_right t0.depth t1.depth; omega
    · have := le_max_left t0.depth t1.depth; omega

open PEqualNP.Library in
theorem OGct_cert {n : ℕ} (t : DecisionTree n) (x y : Fin n → Bool)
    (h : ∀ i, i ∈ OGct_path t x → y i = x i) : t.eval y = t.eval x := by
  induction t with
  | leaf b => rfl
  | query i t0 t1 ih0 ih1 =>
    have hi : y i = x i := h i (by simp [OGct_path])
    simp only [DecisionTree.eval, hi]
    by_cases hx : x i = true
    · simp only [hx, if_true]
      exact ih1 (fun j hj => h j (by simp [OGct_path, hx, hj]))
    · simp only [hx]
      exact ih0 (fun j hj => h j (by simp [OGct_path, hx, hj]))

theorem OG.S9cf41c309f38ee575a4610ed62fe7fbb : ∀ (n d : ℕ) (f : (Fin n → Bool) → Bool), PEqualNP.Library.ComputedByDecisionTreeOfDepth n f d → ∀ x : Fin n → Bool, PEqualNP.Library.certComplexityAt n f x ≤ d := by
  intro n d f ⟨t, hd, ht⟩ x
  set S := OGct_path t x
  have hS : ∀ y : Fin n → Bool, (∀ i : Fin n, i ∈ S → y i = x i) → f y = f x := by
    intro y hy; rw [← ht y, ← ht x]; exact OGct_cert t x y hy
  have hcard : S.card ≤ n := by
    have := Finset.card_le_univ S; simpa using this
  have h2 : S.card ≤ t.depth := OGct_card t x
  have key : PEqualNP.Library.certComplexityAt n f x ≤ S.card := by
    unfold PEqualNP.Library.certComplexityAt
    apply Nat.sub_le_of_le_add
    calc n ≤ S.card + (n - S.card) := by omega
      _ ≤ S.card + _ := Nat.add_le_add_left
          (Finset.le_sup (f := fun T : Finset (Fin n) => n - T.card) (by simpa using hS)) _
  omega
