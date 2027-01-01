/-
  AutoPrize (autoprize.org), problem linux-mm-mprotect-vma-split-remerge-maywrite-mayexec-ceiling
  Accepted 2026-12-31, proof id 61248, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem totalMappedPages_append (l m : List Vma) : totalMappedPages (l ++ m) = totalMappedPages l + totalMappedPages m := by
  induction l <;> first | grind [totalMappedPages] | grind (splits := 20) [totalMappedPages, Option.isSome]
theorem insertSortedVma_ins_len (v : Vma) (l : List Vma) : (insertSortedVma v l).length = l.length + 1 := by
  induction l <;> first | grind [insertSortedVma] | grind (splits := 20) [insertSortedVma, Option.isSome]
theorem insertSortedVma_ins (v : Vma) (l : List Vma) (x : Vma) : x ∈ insertSortedVma v l ↔ x = v ∨ x ∈ l := by
  induction l <;> first | grind [insertSortedVma] | grind (splits := 20) [insertSortedVma, Option.isSome]
theorem totalMappedPages_insertSortedVma (v : Vma) (l : List Vma) : totalMappedPages (insertSortedVma v l) = totalMappedPages l + ((v.vmEnd - v.vmStart)) := by
  induction l <;> first | grind [insertSortedVma, totalMappedPages] | grind (splits := 20) [insertSortedVma, totalMappedPages, Option.isSome]
theorem NoAdjMergeVmas_st (a : Vma) (l : List Vma) (h : NoAdjMergeVmas (a :: l)) : NoAdjMergeVmas l := by
  induction l <;> first | grind [NoAdjMergeVmas] | grind (splits := 20) [NoAdjMergeVmas, Option.isSome]
theorem insertSortedVma_mem (r x : Vma) (l : List Vma) (h : x ∈ insertSortedVma r l) : x = r ∨ x ∈ l := by
  induction l <;> first | grind [insertSortedVma] | grind (splits := 20) [insertSortedVma, Option.isSome]
theorem totalMappedPages_app_add  (l m : List Vma) : totalMappedPages  (l ++ m) = totalMappedPages  l + totalMappedPages  m := by
  induction l <;> first | grind [totalMappedPages] | grind (splits := 20) [totalMappedPages, Option.isSome]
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
theorem totalMappedPages_ml_hh  (l : List Vma) (e : Vma) (h : e ∈ l) : totalMappedPages  [e] ≤ totalMappedPages  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [totalMappedPages]; omega
                    · have := ih g; simp only [totalMappedPages] at *; omega
grind_pattern totalMappedPages_ml_hh => totalMappedPages  l, e ∈ l
theorem insertSortedVma_ip_hh (v0 : Vma) (l : List Vma) : (insertSortedVma v0 l).Perm (v0 :: l) := by
  induction l with
  | nil => simp [insertSortedVma]
  | cons a0 t ih => simp only [insertSortedVma]; split <;> first | exact List.Perm.refl _ | exact (ih.cons a0).trans (List.Perm.swap _ _ _)
theorem insertSortedVma_im_hh (v0 : Vma) (l : List Vma) (x : Vma) : x ∈ insertSortedVma v0 l ↔ x = v0 ∨ x ∈ l := by
  rw [(insertSortedVma_ip_hh v0 l).mem_iff, List.mem_cons]
grind_pattern insertSortedVma_im_hh => x ∈ insertSortedVma v0 l
theorem insertSortedVma_il_hh (v0 : Vma) (l : List Vma) : (insertSortedVma v0 l).length = l.length + 1 := by
  rw [(insertSortedVma_ip_hh v0 l).length_eq, List.length_cons]
grind_pattern insertSortedVma_il_hh => (insertSortedVma v0 l).length
theorem totalMappedPages_insertSortedVma_is_hh  (v0 : Vma) (l : List Vma) : totalMappedPages  (insertSortedVma v0 l) = totalMappedPages  l + totalMappedPages  [v0] := by
  induction l with
  | nil => simp [insertSortedVma, totalMappedPages]
  | cons a0 t ih => simp only [insertSortedVma]; split <;> simp only [totalMappedPages] at * <;> omega
grind_pattern totalMappedPages_insertSortedVma_is_hh => totalMappedPages  (insertSortedVma v0 l)
--auto
theorem bf (a b : VmaFlags) (h : (a == b) = true) : a = b := by
  first
  | exact eq_of_beq h
  | exact of_decide_eq_true h
  | (cases a; cases b; simp only [BEq.beq] at h; simp_all)
def D : Nat → List Vma → Prop | _, [] => True | k, v :: t => k ≤ v.vmStart ∧ v.vmStart < v.vmEnd ∧ D v.vmEnd t
theorem dl (a b : Nat) (l : List Vma) (h : b ≤ a) (d : D a l) : D b l := by
  cases l with
  | nil => trivial
  | cons v t => exact ⟨Nat.le_trans h d.1, d.2⟩
theorem sd1 (t : List Vma) (a : Vma) : SortedDisjointVmas (a :: t) ↔ a.vmStart < a.vmEnd ∧ D a.vmEnd t := by
  induction t generalizing a with
  | nil => exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  | cons b t ih => simp only [SortedDisjointVmas, D, ih b]
theorem sd (l : List Vma) : SortedDisjointVmas l ↔ D 0 l := by
  cases l with
  | nil => exact Iff.rfl
  | cons a t => rw [sd1]; exact ⟨fun h => ⟨Nat.zero_le _, h⟩, fun h => h.2⟩
def MG (a : Vma) : List Vma → List Vma | [] => [a] | c :: cs => if canMergeVma a c then mergeVma a c :: cs else a :: c :: cs
def co : List Vma → List Vma | [] => [] | a :: t => MG a (co t)
theorem ce (l : List Vma) : (coalesceVmas l).1 = co l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b r =>
      simp only [co] at ih ⊢; rw [← ih]; simp only [coalesceVmas]; generalize coalesceVmas (b :: r) = z; obtain ⟨u, m⟩ := z
      cases u with
      | nil => rfl
      | cons c cs => simp only [MG]; split <;> rfl
theorem cm (a c : Vma) (h : canMergeVma a c = true) : a.vmEnd = c.vmStart ∧ a.flags = c.flags ∧ a.pgoff + (a.vmEnd - a.vmStart) = c.pgoff := by
  simp only [canMergeVma, Bool.and_eq_true] at h; exact ⟨by simpa using h.1.1, bf _ _ h.1.2, by simpa using h.2⟩
theorem m1 (k : Nat) (a : Vma) (l : List Vma) (h1 : k ≤ a.vmStart) (h2 : a.vmStart < a.vmEnd) (h : D a.vmEnd l) : D k (MG a l) := by
  cases l with
  | nil => exact ⟨h1, h2, trivial⟩
  | cons c cs => simp only [MG]; split
                 · rename_i z; have := cm a c z; exact ⟨h1, by have := h.1; have := h.2.1; simp only [mergeVma]; omega, h.2.2⟩
                 · exact ⟨h1, h2, h⟩
theorem m2 (a : Vma) (l : List Vma) (h2 : a.vmStart < a.vmEnd) (h : D a.vmEnd l) (n : NoAdjMergeVmas l) : NoAdjMergeVmas (MG a l) := by
  cases l with
  | nil => trivial
  | cons c cs =>
    simp only [MG]; split
    · rename_i z; obtain ⟨z1, z2, z3⟩ := cm a c z
      cases cs with
      | nil => trivial
      | cons d ds =>
        have g1 := h.1; have g2 := h.2.1; refine ⟨?_, n.2⟩; have := n.1; rw [← this]; simp only [canMergeVma, mergeVma, z2]
        rw [show a.pgoff + (c.vmEnd - a.vmStart) = c.pgoff + (c.vmEnd - c.vmStart) from by omega]
    · rename_i z; exact ⟨Bool.eq_false_iff.2 z, n⟩
theorem m3 (a : Vma) (l : List Vma) (h2 : a.vmStart < a.vmEnd) (h : D a.vmEnd l) : totalMappedPages (MG a l) = (a.vmEnd - a.vmStart) + totalMappedPages l := by
  cases l with
  | nil => rfl
  | cons c cs => simp only [MG]; split
                 · rename_i z; have := cm a c z; have := h.1; have := h.2.1; simp only [totalMappedPages, mergeVma]; omega
                 · rfl
theorem m4 (a : Vma) (l : List Vma) (h2 : a.vmStart < a.vmEnd) (h : D a.vmEnd l) (x : Nat) (v : Vma) (m : v ∈ a :: l) (c : vmaCovers x v = true) : ∃ u ∈ MG a l, vmaCovers x u = true ∧ u.flags = v.flags := by
  cases l with
  | nil => exact ⟨v, m, c, rfl⟩
  | cons b cs =>
    simp only [MG]; split
    · rename_i z; have z := cm a b z; have g1 := h.1; have g2 := h.2.1; simp only [vmaCovers, Bool.and_eq_true, decide_eq_true_eq] at c
      rcases List.mem_cons.1 m with m | m
      · rw [m] at c ⊢; refine ⟨mergeVma a b, List.mem_cons_self, ?_, rfl⟩; have g3 : a.vmStart ≤ x ∧ x < b.vmEnd := by omega
        simp [vmaCovers, mergeVma, g3.1, g3.2]
      · rcases List.mem_cons.1 m with m | m
        · rw [m] at c ⊢; refine ⟨mergeVma a b, List.mem_cons_self, ?_, z.2.1⟩; have g3 : a.vmStart ≤ x ∧ x < b.vmEnd := by omega
          simp [vmaCovers, mergeVma, g3.1, g3.2]
        · exact ⟨v, List.mem_cons_of_mem _ m, by simp only [vmaCovers, Bool.and_eq_true, decide_eq_true_eq]; exact c, rfl⟩
    · exact ⟨v, m, c, rfl⟩
theorem m5 (P : VmaFlags → Prop) (a : Vma) (l : List Vma) (h : ∀ v ∈ a :: l, P v.flags) : ∀ v ∈ MG a l, P v.flags := by
  cases l with
  | nil => exact h
  | cons b cs => simp only [MG]; split
                 · intro v m; rcases List.mem_cons.1 m with m | m
                   · rw [m]; exact h a (by simp)
                   · exact h v (by simp [m])
                 · exact h
theorem cc (l : List Vma) (k : Nat) (h : D k l) : D k (co l) ∧ NoAdjMergeVmas (co l) ∧ totalMappedPages (co l) = totalMappedPages l ∧ (∀ x v, v ∈ l → vmaCovers x v = true → ∃ u ∈ co l, vmaCovers x u = true ∧ u.flags = v.flags) ∧ ∀ P : VmaFlags → Prop, (∀ v ∈ l, P v.flags) → ∀ v ∈ co l, P v.flags := by
  induction l generalizing k with
  | nil => exact ⟨trivial, trivial, rfl, fun x v m => (by cases m), fun P h => h⟩
  | cons a t ih =>
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih _ h.2.2
    refine ⟨m1 _ _ _ h.1 h.2.1 i1, m2 _ _ h.2.1 i1 i2, by simp only [co]; rw [m3 _ _ h.2.1 i1, i3]; rfl, fun x v m c => ?_, fun P g => m5 P a _ fun v m => ?_⟩
    · rcases List.mem_cons.1 m with m | m
      · exact m4 a _ h.2.1 i1 x v (by rw [m]; simp) c
      · obtain ⟨u, u1, u2, u3⟩ := i4 x v m c; obtain ⟨w, w1, w2, w3⟩ := m4 a _ h.2.1 i1 x u (List.mem_cons_of_mem _ u1) u2; exact ⟨w, w1, w2, w3.trans u3⟩
    · rcases List.mem_cons.1 m with m | m
      · rw [m]; exact g a (by simp)
      · exact i5 P (fun v m => g v (List.mem_cons_of_mem _ m)) v m
def PL (v : Vma) (p q : Nat) (r w x : Bool) : List Vma := (if v.vmStart < p then [{ v with vmEnd := p }] else []) ++ [{ vmStart := p, vmEnd := q, pgoff := v.pgoff + (p - v.vmStart), flags := { v.flags with read := r, write := w, exec := x } }] ++ (if q < v.vmEnd then [{ vmStart := q, vmEnd := v.vmEnd, pgoff := v.pgoff + (q - v.vmStart), flags := v.flags }] else [])
theorem pl (v : Vma) (p q : Nat) (r w x : Bool) (k : Nat) (t : List Vma) (h1 : v.vmStart ≤ p) (h2 : p < q) (h3 : q ≤ v.vmEnd) (h4 : k ≤ v.vmStart) (h : D v.vmEnd t) :
    D k (PL v p q r w x ++ t) ∧ totalMappedPages (PL v p q r w x ++ t) = (v.vmEnd - v.vmStart) + totalMappedPages t ∧ (∀ u ∈ PL v p q r w x, u.flags = v.flags ∨ u.flags = { v.flags with read := r, write := w, exec := x }) ∧ ∀ y, vmaCovers y v = true → ∃ u ∈ PL v p q r w x, vmaCovers y u = true := by
  have T : ∀ y, vmaCovers y v = true → v.vmStart ≤ y ∧ y < v.vmEnd := fun y c => by simpa [vmaCovers] using c
  unfold PL; by_cases c1 : v.vmStart < p <;> by_cases c2 : q < v.vmEnd
  · rw [if_pos c1, if_pos c2]; refine ⟨⟨h4, c1, Nat.le_refl _, h2, Nat.le_refl _, c2, h⟩, by simp only [List.cons_append, List.nil_append, totalMappedPages]; omega, fun u m => ?_, fun y c => ?_⟩
    · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with m | m | m <;> rw [m] <;> simp
    · have := T y c; by_cases a1 : y < p
      · exact ⟨_, List.mem_cons_self, by simp only [vmaCovers, Bool.and_eq_true, decide_eq_true_eq]; omega⟩
      · by_cases a2 : y < q
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp only [vmaCovers, Bool.and_eq_true, decide_eq_true_eq]; omega⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), by simp only [vmaCovers, Bool.and_eq_true, decide_eq_true_eq]; omega⟩
  · rw [if_pos c1, if_neg c2]; have e : q = v.vmEnd := by omega
    refine ⟨⟨h4, c1, Nat.le_refl _, h2, by rw [e]; exact h⟩, by simp only [List.cons_append, List.nil_append, totalMappedPages]; omega, fun u m => ?_, fun y c => ?_⟩
    · simp only [List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with m | m <;> rw [m] <;> simp
    · have := T y c; by_cases a1 : y < p
      · exact ⟨_, List.mem_cons_self, by simp only [vmaCovers, Bool.and_eq_true, decide_eq_true_eq]; omega⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp only [vmaCovers, Bool.and_eq_true, decide_eq_true_eq]; omega⟩
  · rw [if_neg c1, if_pos c2]; refine ⟨⟨by (try dsimp only); omega, h2, Nat.le_refl _, c2, h⟩, by simp only [List.cons_append, List.nil_append, totalMappedPages]; omega, fun u m => ?_, fun y c => ?_⟩
    · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with m | m <;> rw [m] <;> simp
    · have := T y c; by_cases a2 : y < q
      · exact ⟨_, List.mem_cons_self, by simp only [vmaCovers, Bool.and_eq_true, decide_eq_true_eq]; omega⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp only [vmaCovers, Bool.and_eq_true, decide_eq_true_eq]; omega⟩
  · rw [if_neg c1, if_neg c2]; have e : q = v.vmEnd := by omega
    refine ⟨⟨by (try dsimp only); omega, h2, by rw [e]; exact h⟩, by simp only [List.cons_append, List.nil_append, totalMappedPages]; omega, fun u m => ?_, fun y c => ?_⟩
    · simp only [List.nil_append, List.append_nil, List.mem_singleton] at m; rw [m]; simp
    · have := T y c; exact ⟨_, List.mem_cons_self, by simp only [vmaCovers, Bool.and_eq_true, decide_eq_true_eq]; omega⟩
theorem so (a b : Nat) (r w x : Bool) (v : Vma) (k : Nat) (t : List Vma) (ab : a < b) (h3 : v.vmStart < v.vmEnd) (h4 : k ≤ v.vmStart) (h : D v.vmEnd t) :
    D k ((splitAndUpdateOne a b r w x v).1 ++ t) ∧ totalMappedPages ((splitAndUpdateOne a b r w x v).1 ++ t) = (v.vmEnd - v.vmStart) + totalMappedPages t ∧ (∀ u ∈ (splitAndUpdateOne a b r w x v).1, u.flags = v.flags ∨ (vmaOverlaps a b v = true ∧ u.flags = { v.flags with read := r, write := w, exec := x })) ∧ ∀ y, vmaCovers y v = true → ∃ u ∈ (splitAndUpdateOne a b r w x v).1, vmaCovers y u = true := by
  by_cases z : vmaOverlaps a b v = true
  · have e : (splitAndUpdateOne a b r w x v).1 = PL v (max v.vmStart a) (min v.vmEnd b) r w x := by unfold splitAndUpdateOne; rw [if_neg (by simp [z])]; rfl
    have z' : a < v.vmEnd ∧ v.vmStart < b := by simpa [vmaOverlaps] using z
    rw [e]; obtain ⟨p1, p2, p3, p4⟩ := pl v (max v.vmStart a) (min v.vmEnd b) r w x k t (by omega) (by omega) (by omega) h4 h
    exact ⟨p1, p2, fun u m => (p3 u m).imp id fun q => ⟨z, q⟩, p4⟩
  · have e : (splitAndUpdateOne a b r w x v).1 = [v] := by unfold splitAndUpdateOne; rw [if_pos (by simpa using z)]
    rw [e]; exact ⟨⟨h4, h3, h⟩, rfl, fun u m => Or.inl (by rw [List.mem_singleton.1 m]), fun y c => ⟨v, by simp, c⟩⟩
theorem sa (a b : Nat) (r w x : Bool) (ab : a < b) (l : List Vma) (k : Nat) (h : D k l) :
    D k (splitAndUpdateAll a b r w x l).1 ∧ totalMappedPages (splitAndUpdateAll a b r w x l).1 = totalMappedPages l ∧ (∀ u ∈ (splitAndUpdateAll a b r w x l).1, ∃ v ∈ l, u.flags = v.flags ∨ (vmaOverlaps a b v = true ∧ u.flags = { v.flags with read := r, write := w, exec := x })) ∧ ∀ y, ∀ v ∈ l, vmaCovers y v = true → ∃ u ∈ (splitAndUpdateAll a b r w x l).1, vmaCovers y u = true ∧ (u.flags = v.flags ∨ u.flags = { v.flags with read := r, write := w, exec := x }) := by
  induction l generalizing k with
  | nil => exact ⟨trivial, rfl, fun u m => (by cases m), fun y v m => (by cases m)⟩
  | cons v t ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih _ h.2.2; obtain ⟨p1, p2, p3, p4⟩ := so a b r w x v k _ ab h.2.1 h.1 i1
    have e : (splitAndUpdateAll a b r w x (v :: t)).1 = (splitAndUpdateOne a b r w x v).1 ++ (splitAndUpdateAll a b r w x t).1 := rfl
    rw [e]; refine ⟨p1, by rw [p2, i2]; rfl, fun u m => ?_, fun y u m c => ?_⟩
    · rcases List.mem_append.1 m with m | m
      · exact ⟨v, by simp, p3 u m⟩
      · obtain ⟨z, z1, z2⟩ := i3 u m; exact ⟨z, List.mem_cons_of_mem _ z1, z2⟩
    · rcases List.mem_cons.1 m with m | m
      · rw [m] at c ⊢; obtain ⟨z, z1, z2⟩ := p4 y c; exact ⟨z, List.mem_append_left _ z1, z2, (p3 z z1).imp id (·.2)⟩
      · obtain ⟨z, z1, z2⟩ := i4 y u m c; exact ⟨z, List.mem_append_right _ z1, z2⟩
theorem is (v : Vma) (l : List Vma) (k : Nat) (h : D k l) (h1 : v.vmStart < v.vmEnd) (h2 : k ≤ v.vmStart) (n : ∀ u ∈ l, ¬ (v.vmStart < u.vmEnd ∧ u.vmStart < v.vmEnd)) : D k (insertSortedVma v l) ∧ ∀ u ∈ insertSortedVma v l, u = v ∨ u ∈ l := by
  induction l generalizing k with
  | nil => exact ⟨⟨h2, h1, trivial⟩, fun u m => Or.inl (List.mem_singleton.1 m)⟩
  | cons a t ih =>
    have na := n a (by simp); have a1 := h.2.1; simp only [insertSortedVma]; split
    · exact ⟨⟨h2, h1, by omega, h.2⟩, fun u m => List.mem_cons.1 m⟩
    · obtain ⟨i1, i2⟩ := ih _ h.2.2 (by omega) fun u m => n u (List.mem_cons_of_mem _ m)
      refine ⟨⟨h.1, h.2.1, i1⟩, fun u m => ?_⟩; rcases List.mem_cons.1 m with m | m
      · exact Or.inr (by rw [m]; simp)
      · exact (i2 u m).imp id fun q => List.mem_cons_of_mem _ q
theorem step_ok (s : MprotectState) (o : MprotOp) (h : ValidMprot s) : ValidMprot (stepMprot s o) := by
  have ⟨h1, h2, h3⟩ := h; have h1 := (sd _).1 h1
  cases o with
  | mmapVma a b p f =>
    simp only [stepMprot]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at z
      have i := is ⟨a, b, p, f⟩ s.vmas 0 h1 (by (try dsimp only); omega) (Nat.zero_le _) fun u m k => z.2 (List.any_eq_true.2 ⟨u, m, by simpa [vmaOverlaps] using k⟩)
      obtain ⟨c1, c2, -, -, c5⟩ := cc _ _ i.1; refine ⟨?_, ?_, ?_⟩
      · (try dsimp only); rw [ce]; exact (sd _).2 c1
      · (try dsimp only); rw [ce]; exact c2
      · (try dsimp only); rw [ce]; refine c5 FlagsValid fun v m => ?_; rcases i.2 v m with q | q
        · have y := z.1.2; rw [q]; revert y; simp only [FlagsValid, flagsOkB]; cases f.read <;> cases f.write <;> cases f.exec <;> simp <;> (intros; simp_all)
        · exact h3 v q
  | mprotectRange a b r w x =>
    simp only [stepMprot]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at z; split
      · exact h
      · rename_i y; obtain ⟨i1, i2, i3, i4⟩ := sa a b r w x (by omega) s.vmas 0 h1; obtain ⟨c1, c2, -, -, c5⟩ := cc _ _ i1; refine ⟨?_, ?_, ?_⟩
        · (try dsimp only); rw [ce]; exact (sd _).2 c1
        · (try dsimp only); rw [ce]; exact c2
        · (try dsimp only); rw [ce]; refine c5 FlagsValid fun v m => ?_; obtain ⟨u, m, q | ⟨q1, q2⟩⟩ := i3 v m
          · rw [q]; exact h3 u m
          · have y : (List.filter (vmaOverlaps a b) s.vmas).all (fun v => permAllowedB v.flags r w x) = true := Classical.byContradiction fun k => y (by rw [Bool.eq_false_iff.2 k]; rfl)
            have := List.all_eq_true.1 y u (List.mem_filter.2 ⟨m, q1⟩); rw [q2]; revert this; simp only [FlagsValid, permAllowedB]; cases r <;> cases w <;> cases x <;> simp <;> (intros; simp_all)
theorem ex (s : MprotectState) (a b : Nat) (r w x : Bool) (h : ValidMprot s) : (stepMprot s (.mprotectRange a b r w x)).vmas = s.vmas ∨ (a < b ∧ (stepMprot s (.mprotectRange a b r w x)).vmas = co (splitAndUpdateAll a b r w x s.vmas).1) := by
  simp only [stepMprot]; split
  · exact Or.inl rfl
  · rename_i z; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at z; split
    · exact Or.inl rfl
    · exact Or.inr ⟨by omega, ce _⟩
theorem c3 (s : MprotectState) (a b : Nat) (r w x : Bool) (h : ValidMprot s) : totalMappedPages (stepMprot s (.mprotectRange a b r w x)).vmas = totalMappedPages s.vmas := by
  rcases ex s a b r w x h with q | ⟨q1, q2⟩
  · rw [q]
  · rw [q2]; obtain ⟨i1, i2, -⟩ := sa a b r w x q1 s.vmas 0 ((sd _).1 h.1); rw [(cc _ _ i1).2.2.1, i2]
theorem c4 (s : MprotectState) (a b : Nat) (r w x : Bool) (y : Nat) (v : Vma) (h : ValidMprot s) (m : v ∈ s.vmas) (c : vmaCovers y v = true) : ∃ v' ∈ (stepMprot s (.mprotectRange a b r w x)).vmas, vmaCovers y v' = true ∧ v'.flags.mayRead = v.flags.mayRead ∧ v'.flags.mayWrite = v.flags.mayWrite ∧ v'.flags.mayExec = v.flags.mayExec := by
  rcases ex s a b r w x h with q | ⟨q1, q2⟩
  · rw [q]; exact ⟨v, m, c, rfl, rfl, rfl⟩
  · rw [q2]; obtain ⟨i1, i2, i3, i4⟩ := sa a b r w x q1 s.vmas 0 ((sd _).1 h.1); obtain ⟨u, u1, u2, u3⟩ := i4 y v m c
    obtain ⟨z, z1, z2, z3⟩ := (cc _ _ i1).2.2.2.1 y u u1 u2; refine ⟨z, z1, z2, ?_⟩; rw [z3]; rcases u3 with u3 | u3 <;> rw [u3] <;> exact ⟨rfl, rfl, rfl⟩
--nohint bf
--nohint D
--nohint dl
--nohint sd1
--nohint sd
--nohint MG
--nohint co
--nohint ce
--nohint cm
--nohint m1
--nohint m2
--nohint m3
--nohint m4
--nohint m5
--nohint cc
--nohint PL
--nohint pl
--nohint so
--nohint sa
--nohint is
--nohint ex
--nohint c3
--nohint c4



theorem run_ok (ops : List MprotOp) : ∀ s, ValidMprot s → ValidMprot (runMprot s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidMprot (initMprot ) := by
  first | (simp [ValidMprot, initMprot, flagsOkB, permAllowedB, vmaOverlaps, vmaCovers, canMergeVma, mergeVma, insertSortedVma, coalesceVmas, splitAndUpdateOne, splitAndUpdateAll, totalMappedPages, FlagsValid, SortedDisjointVmas, NoAdjMergeVmas, rwMayRw, totalMappedPages_append, insertSortedVma_ins_len, insertSortedVma_ins, totalMappedPages_insertSortedVma, NoAdjMergeVmas_st, insertSortedVma_mem, totalMappedPages_app_add]; done) | grind [ValidMprot, initMprot, flagsOkB, permAllowedB, vmaOverlaps, vmaCovers, canMergeVma, mergeVma, insertSortedVma, coalesceVmas, splitAndUpdateOne, splitAndUpdateAll, totalMappedPages, FlagsValid, SortedDisjointVmas, NoAdjMergeVmas, rwMayRw, totalMappedPages_append, insertSortedVma_ins_len, insertSortedVma_ins, totalMappedPages_insertSortedVma, NoAdjMergeVmas_st, insertSortedVma_mem, totalMappedPages_app_add] | (simp [ValidMprot, initMprot, flagsOkB, permAllowedB, vmaOverlaps, vmaCovers, canMergeVma, mergeVma, insertSortedVma, coalesceVmas, splitAndUpdateOne, splitAndUpdateAll, totalMappedPages, FlagsValid, SortedDisjointVmas, NoAdjMergeVmas, rwMayRw, totalMappedPages_append, insertSortedVma_ins_len, insertSortedVma_ins, totalMappedPages_insertSortedVma, NoAdjMergeVmas_st, insertSortedVma_mem, totalMappedPages_app_add]; omega)
theorem reach_ok  (ops : List MprotOp) : ValidMprot (runMprot (initMprot ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runMprot (initMprot ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMprot, initMprot, flagsOkB, permAllowedB, vmaOverlaps, vmaCovers, canMergeVma, mergeVma, insertSortedVma, coalesceVmas, splitAndUpdateOne, splitAndUpdateAll, totalMappedPages, FlagsValid, SortedDisjointVmas, NoAdjMergeVmas, rwMayRw, totalMappedPages_append, insertSortedVma_ins_len, insertSortedVma_ins, totalMappedPages_insertSortedVma, NoAdjMergeVmas_st, insertSortedVma_mem, totalMappedPages_app_add]; done) | grind [ValidMprot, initMprot, flagsOkB, permAllowedB, vmaOverlaps, vmaCovers, canMergeVma, mergeVma, insertSortedVma, coalesceVmas, splitAndUpdateOne, splitAndUpdateAll, totalMappedPages, FlagsValid, SortedDisjointVmas, NoAdjMergeVmas, rwMayRw, totalMappedPages_append, insertSortedVma_ins_len, insertSortedVma_ins, totalMappedPages_insertSortedVma, NoAdjMergeVmas_st, insertSortedVma_mem, totalMappedPages_app_add] | (simp [ValidMprot, initMprot, flagsOkB, permAllowedB, vmaOverlaps, vmaCovers, canMergeVma, mergeVma, insertSortedVma, coalesceVmas, splitAndUpdateOne, splitAndUpdateAll, totalMappedPages, FlagsValid, SortedDisjointVmas, NoAdjMergeVmas, rwMayRw, totalMappedPages_append, insertSortedVma_ins_len, insertSortedVma_ins, totalMappedPages_insertSortedVma, NoAdjMergeVmas_st, insertSortedVma_mem, totalMappedPages_app_add]; omega))
  · grind [ValidMprot, stepMprot, flagsOkB, permAllowedB, vmaOverlaps, vmaCovers, canMergeVma, mergeVma, insertSortedVma, coalesceVmas, splitAndUpdateOne, splitAndUpdateAll, totalMappedPages, FlagsValid, SortedDisjointVmas, NoAdjMergeVmas, rwMayRw, totalMappedPages_append, insertSortedVma_ins_len, insertSortedVma_ins, totalMappedPages_insertSortedVma, NoAdjMergeVmas_st, insertSortedVma_mem, totalMappedPages_app_add]
  · grind [ValidMprot, stepMprot, flagsOkB, permAllowedB, vmaOverlaps, vmaCovers, canMergeVma, mergeVma, insertSortedVma, coalesceVmas, splitAndUpdateOne, splitAndUpdateAll, totalMappedPages, FlagsValid, SortedDisjointVmas, NoAdjMergeVmas, rwMayRw, totalMappedPages_append, insertSortedVma_ins_len, insertSortedVma_ins, totalMappedPages_insertSortedVma, NoAdjMergeVmas_st, insertSortedVma_mem, totalMappedPages_app_add]
  · rename_i h; exact c3 _ _ _ _ _ _ h
  · rename_i h m c; exact c4 _ _ _ _ _ _ _ _ h m c
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
