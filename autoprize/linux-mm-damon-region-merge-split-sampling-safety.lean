/-
  AutoPrize (autoprize.org), problem linux-mm-damon-region-merge-split-sampling-safety
  Accepted 2026-12-31, proof id 60199, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumRegionBytes_append (l m : List DamonRegion) : sumRegionBytes (l ++ m) = sumRegionBytes l + sumRegionBytes m := by
  induction l <;> first | grind [sumRegionBytes] | grind (splits := 20) [sumRegionBytes, Option.isSome]
theorem sumRegionAccesses_append (l m : List DamonRegion) : sumRegionAccesses (l ++ m) = sumRegionAccesses l + sumRegionAccesses m := by
  induction l <;> first | grind [sumRegionAccesses] | grind (splits := 20) [sumRegionAccesses, Option.isSome]
theorem sumRegionBytes_app_add  (l m : List DamonRegion) : sumRegionBytes  (l ++ m) = sumRegionBytes  l + sumRegionBytes  m := by
  induction l <;> first | grind [sumRegionBytes] | grind (splits := 20) [sumRegionBytes, Option.isSome]
theorem sumRegionAccesses_app_add  (l m : List DamonRegion) : sumRegionAccesses  (l ++ m) = sumRegionAccesses  l + sumRegionAccesses  m := by
  induction l <;> first | grind [sumRegionAccesses] | grind (splits := 20) [sumRegionAccesses, Option.isSome]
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
theorem sumRegionBytes_ml_hh  (l : List DamonRegion) (e : DamonRegion) (h : e ∈ l) : sumRegionBytes  [e] ≤ sumRegionBytes  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumRegionBytes]; omega
                    · have := ih g; simp only [sumRegionBytes] at *; omega
grind_pattern sumRegionBytes_ml_hh => sumRegionBytes  l, e ∈ l
theorem sumRegionAccesses_ml_hh  (l : List DamonRegion) (e : DamonRegion) (h : e ∈ l) : sumRegionAccesses  [e] ≤ sumRegionAccesses  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumRegionAccesses]; omega
                    · have := ih g; simp only [sumRegionAccesses] at *; omega
grind_pattern sumRegionAccesses_ml_hh => sumRegionAccesses  l, e ∈ l
--auto
def PP (hi : Nat) : Nat → List DamonRegion → Prop
  | lo, [] => lo = hi
  | lo, r :: t => r.startAddr = lo ∧ r.startAddr < r.endAddr ∧ PP hi r.endAddr t
theorem cp (hi : Nat) (l : List DamonRegion) : ∀ lo, Contiguous lo hi l ↔ l ≠ [] ∧ PP hi lo l := by
  induction l with
  | nil => intro lo; simp [Contiguous]
  | cons r t ih => intro lo; cases t with
    | nil => simp [Contiguous, PP]
    | cons a u => simp only [Contiguous, ih, PP]; simp
theorem pb (hi : Nat) (l : List DamonRegion) : ∀ lo, PP hi lo l → lo ≤ hi ∧ sumRegionBytes l = hi - lo := by
  induction l with
  | nil => intro lo h; have h : lo = hi := h
           subst h; exact ⟨Nat.le_refl _, (Nat.sub_self _).symm⟩
  | cons r t ih => intro lo h; have q := ih _ h.2.2; have := h.1; have := h.2.1; simp only [sumRegionBytes, q.2]; omega
theorem st (hi : Nat) (l : List DamonRegion) (r v : DamonRegion) (a : v.startAddr = r.startAddr) (b : v.endAddr = r.endAddr) : ∀ i, getRegion i l = some r → (setRegion i v l).length = l.length ∧ (∀ lo, PP hi lo l → PP hi lo (setRegion i v l)) ∧ sumRegionAccesses (setRegion i v l) + r.nrAccesses = sumRegionAccesses l + v.nrAccesses ∧ ∀ x ∈ setRegion i v l, x ∈ l ∨ x = v := by
  induction l with
  | nil => intro i h; cases i <;> cases h
  | cons c t ih => intro i h; cases i with
    | zero =>
      have h : c = r := Option.some.inj h
      subst h; simp only [setRegion]; refine ⟨rfl, fun lo p => ⟨a.trans p.1, by rw [a, b]; exact p.2.1, by rw [b]; exact p.2.2⟩, by simp only [sumRegionAccesses]; omega, fun x m => ?_⟩
      exact (List.mem_cons.1 m).elim Or.inr (fun g => Or.inl (List.mem_cons_of_mem _ g))
    | succ i =>
      obtain ⟨i1, i2, i3, i4⟩ := ih i h; simp only [setRegion]; refine ⟨by simp only [List.length_cons, i1], fun lo p => ⟨p.1, p.2.1, i2 _ p.2.2⟩, by simp only [sumRegionAccesses]; omega, fun x m => ?_⟩
      exact (List.mem_cons.1 m).elim (fun g => Or.inl (by rw [g]; simp)) (fun g => (i4 x g).imp (List.mem_cons_of_mem _) id)
theorem mg (hi : Nat) (l : List DamonRegion) (B : Nat) : ∀ i m d, mergeAt i l = some (m, d) → m.length + 1 = l.length ∧ (∀ lo, PP hi lo l → PP hi lo m) ∧ sumRegionAccesses m + d = sumRegionAccesses l ∧ m ≠ [] ∧ ((∀ x ∈ l, x.nrAccesses ≤ B) → ∀ x ∈ m, x.nrAccesses ≤ B) := by
  induction l with
  | nil => intro i m d h; cases i <;> simp only [mergeAt] at h <;> cases h
  | cons c t ih => intro i m d h; cases i with
    | zero => cases t with
      | nil => simp only [mergeAt] at h; cases h
      | cons e u =>
        simp only [mergeAt] at h; cases h; refine ⟨rfl, fun lo p => ⟨p.1, ?_, p.2.2.2.2⟩, ?_, by simp, fun q => ?_⟩
        · have := p.2.1; have := p.2.2.1; have := p.2.2.2.1; dsimp only; omega
        · simp only [sumRegionAccesses]; omega
        · simp only [List.forall_mem_cons] at q ⊢; exact ⟨Nat.max_le.2 ⟨q.1, q.2.1⟩, q.2.2⟩
    | succ i =>
      simp only [mergeAt] at h; split at h
      · cases h
      · rename_i e; cases h; obtain ⟨i1, i2, i3, i4, i5⟩ := ih _ _ _ e
        refine ⟨by simp only [List.length_cons]; omega, fun lo p => ⟨p.1, p.2.1, i2 _ p.2.2⟩, by simp only [sumRegionAccesses]; omega, by simp, fun q => ?_⟩
        simp only [List.forall_mem_cons] at q ⊢; exact ⟨q.1, i5 q.2⟩
theorem ms (l : List DamonRegion) (a b : DamonRegion) : ∀ i, getRegion i l = some a → getRegion (i + 1) l = some b → ∃ m d, mergeAt i l = some (m, d) := by
  induction l with
  | nil => intro i h; cases i <;> cases h
  | cons c t ih => intro i h g; cases i with
    | zero => cases t with
      | nil => cases g
      | cons e u => exact ⟨_, _, rfl⟩
    | succ i => obtain ⟨m, d, e⟩ := ih i h g; exact ⟨c :: m, d, by simp only [mergeAt, e]⟩
theorem sp (hi a : Nat) (l : List DamonRegion) (B : Nat) : ∀ i m d, splitAtAddr i a l = some (m, d) → m.length = l.length + 1 ∧ (∀ lo, PP hi lo l → PP hi lo m) ∧ sumRegionAccesses m = sumRegionAccesses l + d ∧ m ≠ [] ∧ ((∀ x ∈ l, x.nrAccesses ≤ B) → ∀ x ∈ m, x.nrAccesses ≤ B) := by
  induction l with
  | nil => intro i m d h; cases i <;> simp only [splitAtAddr] at h <;> cases h
  | cons c t ih => intro i m d h; cases i with
    | zero =>
      simp only [splitAtAddr] at h; split at h
      · rename_i z; simp only [Bool.and_eq_true, decide_eq_true_eq] at z; cases h
        refine ⟨rfl, fun lo p => ⟨p.1, z.1, rfl, z.2, p.2.2⟩, by simp only [sumRegionAccesses]; omega, by simp, fun q => ?_⟩
        simp only [List.forall_mem_cons] at q ⊢; exact ⟨q.1, q.1, q.2⟩
      · cases h
    | succ i =>
      simp only [splitAtAddr] at h; split at h
      · cases h
      · rename_i e; cases h; obtain ⟨i1, i2, i3, i4, i5⟩ := ih _ _ _ e
        refine ⟨by simp only [List.length_cons]; omega, fun lo p => ⟨p.1, p.2.1, i2 _ p.2.2⟩, by simp only [sumRegionAccesses]; omega, by simp, fun q => ?_⟩
        simp only [List.forall_mem_cons] at q ⊢; exact ⟨q.1, i5 q.2⟩
def rf (r : DamonRegion) : DamonRegion := { r with prevAccesses := r.nrAccesses, nrAccesses := 0, age := if r.nrAccesses == r.prevAccesses then r.age + 1 else 0 }
theorem rs (hi : Nat) (l : List DamonRegion) : (∀ lo, PP hi lo l → PP hi lo (l.map rf)) ∧ sumRegionAccesses (l.map rf) = 0 := by
  induction l with
  | nil => exact ⟨fun _ h => h, rfl⟩
  | cons a t ih => refine ⟨fun lo p => ⟨p.1, p.2.1, ih.1 _ p.2.2⟩, ?_⟩; simp only [List.map_cons, sumRegionAccesses, ih.2]; rfl
theorem vc (s : DamonState) (h : ValidDamon s) (m : List DamonRegion) (n : m ≠ []) (q : ∀ lo, PP s.endAddr lo s.regions → PP s.endAddr lo m) : Contiguous s.baseAddr s.endAddr m ∧ sumRegionBytes m = s.endAddr - s.baseAddr := by
  have p := q _ ((cp _ _ _).1 h.2.2.2.2.1).2; exact ⟨(cp _ _ _).2 ⟨n, p⟩, (pb _ _ _ p).2⟩
theorem vs (s : DamonState) (h : ValidDamon s) (i : Nat) (r : DamonRegion) (g : getRegion i s.regions = some r) : (setRegion i { r with nrAccesses := r.nrAccesses + 1 } s.regions).length = s.regions.length ∧ (∀ lo, PP s.endAddr lo s.regions → PP s.endAddr lo (setRegion i { r with nrAccesses := r.nrAccesses + 1 } s.regions)) ∧ sumRegionAccesses (setRegion i { r with nrAccesses := r.nrAccesses + 1 } s.regions) + r.nrAccesses = sumRegionAccesses s.regions + (r.nrAccesses + 1) ∧ ∀ x ∈ setRegion i { r with nrAccesses := r.nrAccesses + 1 } s.regions, x ∈ s.regions ∨ x = { r with nrAccesses := r.nrAccesses + 1 } := st s.endAddr s.regions r { r with nrAccesses := r.nrAccesses + 1 } rfl rfl i g
theorem vm (s : DamonState) (i : Nat) (r1 r2 : DamonRegion) (d : Nat) (h : ValidDamon s) (c : s.minRegions < s.regionCount) (g : getRegion i s.regions = some r1) (g2 : getRegion (i + 1) s.regions = some r2) (l : absDiff r1.nrAccesses r2.nrAccesses ≤ d) : (stepDamon s (.mergeAdj i d)).regionCount = s.regionCount - 1 ∧ sumRegionBytes (stepDamon s (.mergeAdj i d)).regions = s.endAddr - s.baseAddr := by
  obtain ⟨m, k, e⟩ := ms _ _ _ _ g g2; have q := mg s.endAddr _ 0 _ _ _ e
  simp only [stepDamon]; rw [if_neg (by omega), g, g2]; dsimp only; rw [if_pos l, e]; exact ⟨rfl, (vc s h m q.2.2.2.1 q.2.1).2⟩
--nohint PP
--nohint cp
--nohint pb
--nohint st
--nohint mg
--nohint ms
--nohint sp
--nohint rf
--nohint rs
--nohint vc
--nohint vs
--nohint vm

set_option maxHeartbeats 0 in
theorem step_ok (s : DamonState) (op : DamonOp) (h : ValidDamon s) : ValidDamon (stepDamon s op) := by
  have hv0 := h
  simp only [ValidDamon] at h
  cases op <;> (try simp only [stepDamon]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidDamon]); (repeat' apply And.intro)))
  · omega
  · omega
  · omega
  · rename_i g c; rw [(vs s h _ _ g).1]; exact h.2.2.2.1
  · rename_i g c; exact (vc s h _ (fun e => by have a := (vs s h _ _ g).1; have b := h.2.1; have c := h.2.2.2.1; rw [e, List.length_nil] at a; omega) (vs s h _ _ g).2.1).1
  · rename_i g c; exact (vc s h _ (fun e => by have a := (vs s h _ _ g).1; have b := h.2.1; have c := h.2.2.2.1; rw [e, List.length_nil] at a; omega) (vs s h _ _ g).2.1).2
  · rename_i g c; have := (vs s h _ _ g).2.2.1; have := h.2.2.2.2.2.2.1; omega
  · rename_i g c; intro x m; rcases (vs s h _ _ g).2.2.2 x m with q | q
    · exact h.2.2.2.2.2.2.2 x q
    · rw [q]; dsimp only; omega
  · omega
  · rename_i e; have q := mg s.endAddr _ s.maxSamples _ _ _ e; have a := List.length_pos_iff.2 q.2.2.2.1; have := q.1; have := h.2.2.2.1; omega
  · omega
  · rename_i e; have q := mg s.endAddr _ s.maxSamples _ _ _ e; have := q.1; have := h.2.2.2.1; omega
  · rename_i e; have q := mg s.endAddr _ s.maxSamples _ _ _ e; exact (vc s h _ q.2.2.2.1 q.2.1).1
  · rename_i e; have q := mg s.endAddr _ s.maxSamples _ _ _ e; exact (vc s h _ q.2.2.2.1 q.2.1).2
  · rename_i e; have q := mg s.endAddr _ s.maxSamples _ _ _ e; have := q.2.2.1; have := h.2.2.2.2.2.2.1; omega
  · rename_i e; have q := mg s.endAddr _ s.maxSamples _ _ _ e; exact q.2.2.2.2 h.2.2.2.2.2.2.2
  · omega
  · omega
  · omega
  · rename_i e; have q := sp s.endAddr _ _ s.maxSamples _ _ _ e; have := q.1; have := h.2.2.2.1; omega
  · rename_i e; have q := sp s.endAddr _ _ s.maxSamples _ _ _ e; exact (vc s h _ q.2.2.2.1 q.2.1).1
  · rename_i e; have q := sp s.endAddr _ _ s.maxSamples _ _ _ e; exact (vc s h _ q.2.2.2.1 q.2.1).2
  · rename_i e; have q := sp s.endAddr _ _ s.maxSamples _ _ _ e; have := q.2.2.1; have := h.2.2.2.2.2.2.1; omega
  · rename_i e; have q := sp s.endAddr _ _ s.maxSamples _ _ _ e; exact q.2.2.2.2 h.2.2.2.2.2.2.2
  · omega
  · omega
  · omega
  · grind []
  · exact (vc s h (s.regions.map rf) (fun e => ((cp _ _ _).1 h.2.2.2.2.1).1 (List.map_eq_nil_iff.1 e)) (rs _ _).1).1
  · exact (vc s h (s.regions.map rf) (fun e => ((cp _ _ _).1 h.2.2.2.2.1).1 (List.map_eq_nil_iff.1 e)) (rs _ _).1).2
  · exact (rs 0 s.regions).2.symm
  · grind []
theorem run_ok (ops : List DamonOp) : ∀ s, ValidDamon s → ValidDamon (runDamon s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDamon, initDamon, absDiff, getRegion, setRegion, mergeAt, splitAtAddr, sumRegionBytes, sumRegionAccesses, Contiguous, sumRegionBytes_append, sumRegionAccesses_append, sumRegionBytes_app_add, sumRegionAccesses_app_add]; done) | grind [ValidDamon, initDamon, absDiff, getRegion, setRegion, mergeAt, splitAtAddr, sumRegionBytes, sumRegionAccesses, Contiguous, sumRegionBytes_append, sumRegionAccesses_append, sumRegionBytes_app_add, sumRegionAccesses_app_add] | (simp [ValidDamon, initDamon, absDiff, getRegion, setRegion, mergeAt, splitAtAddr, sumRegionBytes, sumRegionAccesses, Contiguous, sumRegionBytes_append, sumRegionAccesses_append, sumRegionBytes_app_add, sumRegionAccesses_app_add]; omega))
  · (simp_all [absDiff, getRegion, setRegion, mergeAt, splitAtAddr, sumRegionBytes, sumRegionAccesses, initDamon, stepDamon, runDamon, Contiguous, ValidDamon, damonWitnessTrace, sumRegionBytes_append, sumRegionAccesses_append, sumRegionBytes_app_add, sumRegionAccesses_app_add]; done)
  · (simp_all [absDiff, getRegion, setRegion, mergeAt, splitAtAddr, sumRegionBytes, sumRegionAccesses, initDamon, stepDamon, runDamon, Contiguous, ValidDamon, damonWitnessTrace, sumRegionBytes_append, sumRegionAccesses_append, sumRegionBytes_app_add, sumRegionAccesses_app_add]; done)
  · (simp_all [absDiff, getRegion, setRegion, mergeAt, splitAtAddr, sumRegionBytes, sumRegionAccesses, initDamon, stepDamon, runDamon, Contiguous, ValidDamon, damonWitnessTrace, sumRegionBytes_append, sumRegionAccesses_append, sumRegionBytes_app_add, sumRegionAccesses_app_add]; done)
  · (simp_all [absDiff, getRegion, setRegion, mergeAt, splitAtAddr, sumRegionBytes, sumRegionAccesses, initDamon, stepDamon, runDamon, Contiguous, ValidDamon, damonWitnessTrace, sumRegionBytes_append, sumRegionAccesses_append, sumRegionBytes_app_add, sumRegionAccesses_app_add]; done)
  · exact (vm _ _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)).1
  · exact (vm _ _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)).2
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDamon]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [absDiff, getRegion, setRegion, mergeAt, splitAtAddr, sumRegionBytes, sumRegionAccesses, Contiguous, sumRegionBytes_append, sumRegionAccesses_append, sumRegionBytes_app_add, sumRegionAccesses_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDamon]) <;> (repeat' split) <;> first | rfl | grind [absDiff, getRegion, setRegion, mergeAt, splitAtAddr, sumRegionBytes, sumRegionAccesses, Contiguous, sumRegionBytes_append, sumRegionAccesses_append, sumRegionBytes_app_add, sumRegionAccesses_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDamon]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [absDiff, getRegion, setRegion, mergeAt, splitAtAddr, sumRegionBytes, sumRegionAccesses, Contiguous, sumRegionBytes_append, sumRegionAccesses_append, sumRegionBytes_app_add, sumRegionAccesses_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDamon]) <;> (repeat' split) <;> first | rfl | grind [absDiff, getRegion, setRegion, mergeAt, splitAtAddr, sumRegionBytes, sumRegionAccesses, Contiguous, sumRegionBytes_append, sumRegionAccesses_append, sumRegionBytes_app_add, sumRegionAccesses_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDamon]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [absDiff, getRegion, setRegion, mergeAt, splitAtAddr, sumRegionBytes, sumRegionAccesses, Contiguous, sumRegionBytes_append, sumRegionAccesses_append, sumRegionBytes_app_add, sumRegionAccesses_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDamon]) <;> (repeat' split) <;> first | rfl | grind [absDiff, getRegion, setRegion, mergeAt, splitAtAddr, sumRegionBytes, sumRegionAccesses, Contiguous, sumRegionBytes_append, sumRegionAccesses_append, sumRegionBytes_app_add, sumRegionAccesses_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDamon]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [absDiff, getRegion, setRegion, mergeAt, splitAtAddr, sumRegionBytes, sumRegionAccesses, Contiguous, sumRegionBytes_append, sumRegionAccesses_append, sumRegionBytes_app_add, sumRegionAccesses_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDamon]) <;> (repeat' split) <;> first | rfl | grind [absDiff, getRegion, setRegion, mergeAt, splitAtAddr, sumRegionBytes, sumRegionAccesses, Contiguous, sumRegionBytes_append, sumRegionAccesses_append, sumRegionBytes_app_add, sumRegionAccesses_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDamon]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [absDiff, getRegion, setRegion, mergeAt, splitAtAddr, sumRegionBytes, sumRegionAccesses, Contiguous, sumRegionBytes_append, sumRegionAccesses_append, sumRegionBytes_app_add, sumRegionAccesses_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDamon]) <;> (repeat' split) <;> first | rfl | grind [absDiff, getRegion, setRegion, mergeAt, splitAtAddr, sumRegionBytes, sumRegionAccesses, Contiguous, sumRegionBytes_append, sumRegionAccesses_append, sumRegionBytes_app_add, sumRegionAccesses_app_add]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
