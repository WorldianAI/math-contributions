/-
  AutoPrize (autoprize.org), problem linux-bpf-stackmap-depth-collision-reuse-safety
  Accepted 2026-12-31, proof id 61184, first solver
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
def O (v : Option StackBucket) : Nat := match v with | none => 0 | some _ => 1
theorem oc (v : Option StackBucket) (l : List (Option StackBucket)) : occupiedCount (v :: l) = O v + occupiedCount l := by cases v <;> simp [occupiedCount, O]
theorem sb (l : List (Option StackBucket)) (i : Nat) (v : Option StackBucket) (h : i < l.length) : (setBucket l i v).length = l.length ∧ (setBucket l i v).getD i none = v ∧ (∀ j, j ≠ i → (setBucket l i v).getD j none = l.getD j none) ∧ occupiedCount (setBucket l i v) + O (l.getD i none) = occupiedCount l + O v := by
  induction l generalizing i with
  | nil => cases h
  | cons a t ih =>
    cases i with
    | zero => refine ⟨rfl, rfl, fun j n => ?_, by simp only [setBucket, oc, List.getD_cons_zero]; omega⟩
              cases j with
              | zero => exact absurd rfl n
              | succ j => rfl
    | succ i =>
      obtain ⟨a1, a2, a3, a4⟩ := ih i (Nat.lt_of_succ_lt_succ h); refine ⟨congrArg (· + 1) a1, a2, fun j n => ?_, by simp only [setBucket, oc, List.getD_cons_succ]; omega⟩
      cases j with
      | zero => rfl
      | succ j => exact a3 j (fun e => n (by rw [e]))
theorem rp (n i : Nat) : (List.replicate n (none : Option StackBucket)).getD i none = none ∧ occupiedCount (List.replicate n none) = 0 := by
  induction n generalizing i with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => refine ⟨?_, (ih 0).2⟩; cases i with
                 | zero => rfl
                 | succ i => exact (ih i).1
theorem ini (d n : Nat) : ValidStackMap (initStackMap d n) :=
  ⟨Nat.le_max_left _ _, Nat.max_le.2 ⟨by decide, Nat.min_le_right _ _⟩, Nat.le_max_left _ _, by simp [initStackMap], fun i b _ e => (by rw [show (initStackMap d n).buckets = List.replicate _ none from rfl, (rp _ i).1] at e; cases e), by show 0 = occupiedCount (List.replicate _ none) + 0; rw [(rp _ 0).2]⟩
theorem sv (s : StackMapState) (h : ValidStackMap s) (i : Nat) (hi : i < s.nBuckets) (v : Option StackBucket) (q : ∀ b, v = some b → b.frames.length ≤ s.maxDepth ∧ b.hash = stackHash b.frames ∧ b.hash % s.nBuckets = i) (l : StackIdRes) (a d x c r : Nat) (e : a + s.deletedCount + O (s.buckets.getD i none) = s.insertedCount + d + O v) : ValidStackMap ⟨s.maxDepth, s.nBuckets, setBucket s.buckets i v, l, a, d, x, c, r⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h; obtain ⟨a1, a2, a3, a4⟩ := sb s.buckets i v (by omega)
  refine ⟨h1, h2, h3, a1.trans h4, fun j b k e => ?_, by dsimp only; omega⟩; dsimp only at e k ⊢; by_cases z : j = i
  · rw [z, a2] at e; rw [z]; exact q b e
  · rw [a3 j z] at e; exact h5 j b k e
theorem step_ok (s : StackMapState) (o : StackMapOp) (h : ValidStackMap s) : ValidStackMap (stepStackMap s o) := by
  have h3 := h.2.2.1
  cases o with
  | getStackId r k f =>
    have M : stackHash (List.take s.maxDepth (List.drop k r)) % s.nBuckets < s.nBuckets := Nat.mod_lt _ h3
    have q : ∀ b, some (StackBucket.mk (stackHash (List.take s.maxDepth (List.drop k r))) (List.take s.maxDepth (List.drop k r))) = some b → b.frames.length ≤ s.maxDepth ∧ b.hash = stackHash b.frames ∧ b.hash % s.nBuckets = stackHash (List.take s.maxDepth (List.drop k r)) % s.nBuckets := fun b e => by cases e; exact ⟨List.length_take_le _ _, rfl, rfl⟩
    simp only [stepStackMap]; split
    · rename_i e; exact sv s h _ M _ q _ _ _ _ _ _ (by rw [e]; simp only [O]; omega)
    · rename_i b e; split
      · exact h
      · split
        · exact h
        · exact sv s h _ M _ q _ _ _ _ _ _ (by rw [e]; simp only [O])
  | deleteStackId i =>
    simp only [stepStackMap]; split
    · exact h
    · split
      · exact h
      · rename_i b e; exact sv s h i (by omega) _ (fun b e => by cases e) _ _ _ _ _ _ (by rw [e]; simp only [O]; omega)
theorem c9 (s : StackMapState) (r : List Nat) (k : Nat) (o : StackBucket) (h : ValidStackMap s) (a : s.buckets.getD (stackHash (List.take s.maxDepth (List.drop k r)) % s.nBuckets) none = some o) (b : o.frames ≠ List.take s.maxDepth (List.drop k r)) : (stepStackMap s (.getStackId r k true)).buckets = setBucket s.buckets (stackHash (List.take s.maxDepth (List.drop k r)) % s.nBuckets) (some ⟨stackHash (List.take s.maxDepth (List.drop k r)), List.take s.maxDepth (List.drop k r)⟩) := by
  simp only [stepStackMap, a]; rw [if_neg (by simp [b])]; rfl
theorem M (s : StackMapState) (h : ValidStackMap s) (x : Nat) : x % s.nBuckets < s.buckets.length := by rw [h.2.2.2.1]; exact Nat.mod_lt _ h.2.2.1
--nohint O
--nohint oc
--nohint sb
--nohint rp
--nohint ini
--nohint sv
--nohint c9
--nohint M



theorem run_ok (ops : List StackMapOp) : ∀ s, ValidStackMap s → ValidStackMap (runStackMap s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ (ini _ _)
  · grind [ValidStackMap, stepStackMap, maxStackDepth, stackHash, setBucket, occupiedCount]
  · grind [ValidStackMap, stepStackMap, maxStackDepth, stackHash, setBucket, occupiedCount]
  · grind [ValidStackMap, stepStackMap, maxStackDepth, stackHash, setBucket, occupiedCount]
  · grind [ValidStackMap, stepStackMap, maxStackDepth, stackHash, setBucket, occupiedCount]
  · grind [ValidStackMap, stepStackMap, maxStackDepth, stackHash, setBucket, occupiedCount]
  · grind [ValidStackMap, stepStackMap, maxStackDepth, stackHash, setBucket, occupiedCount]
  · grind [ValidStackMap, stepStackMap, maxStackDepth, stackHash, setBucket, occupiedCount]
  · grind [ValidStackMap, stepStackMap, maxStackDepth, stackHash, setBucket, occupiedCount]
  · rename_i h t i a b; rw [c9 _ _ _ _ h a b]; exact (sb _ _ _ (M _ h _)).2.1
  · rename_i h t i a b j c d; rw [c9 _ _ _ _ h a b]; exact (sb _ _ _ (M _ h _)).2.2.1 j d
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
