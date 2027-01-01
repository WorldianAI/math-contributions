/-
  AutoPrize (autoprize.org), problem linux-mm-mincore-pagecache-swap-residency-vma-clamp-sound
  Accepted 2026-12-31, proof id 61273, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem insertSortedVma_ins_len (v : MincoreVma) (l : List MincoreVma) : (insertSortedVma v l).length = l.length + 1 := by
  induction l <;> first | grind [insertSortedVma] | grind (splits := 20) [insertSortedVma, Option.isSome]
theorem insertSortedVma_ins (v : MincoreVma) (l : List MincoreVma) (x : MincoreVma) : x ∈ insertSortedVma v l ↔ x = v ∨ x ∈ l := by
  induction l <;> first | grind [insertSortedVma] | grind (splits := 20) [insertSortedVma, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_vaddr_ap_id (a : PteEntry) (l : List PteEntry) (h : NoDupNat (l.map (·.vaddr))) (h2 : ∀ x ∈ l, x.vaddr ≠ a.vaddr) : NoDupNat ((l ++ [a]).map (·.vaddr)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem upsertPte_vaddr_up_hh (addr : Nat) (st : PteState) (l : List PteEntry) (x : Nat) (h : x ∈ (upsertPte addr st l).map (·.vaddr)) : x = addr ∨ x ∈ l.map (·.vaddr) := by
  induction l with
  | nil => simpa [upsertPte] using h
  | cons a0 t ih => simp only [upsertPte] at h; (repeat' split at h) <;> simp only [List.map_cons, List.mem_cons] at h ⊢ <;> first | grind | (simp_all; done)
theorem upsertPte_vaddr_un_hh (addr : Nat) (st : PteState) (l : List PteEntry) (h : (l.map (·.vaddr)).Nodup) : ((upsertPte addr st l).map (·.vaddr)).Nodup := by
  induction l with
  | nil => simp [upsertPte]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at h; have i := ih h.2
    have u := upsertPte_vaddr_up_hh addr st t
    simp only [upsertPte]; (repeat' split) <;> simp only [List.map_cons, List.nodup_cons] <;> grind
theorem NoDupNat_vaddr_upsertPte_id (addr : Nat) (st : PteState) (l : List PteEntry) (h : NoDupNat (l.map (·.vaddr))) : NoDupNat ((upsertPte addr st l).map (·.vaddr)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact upsertPte_vaddr_un_hh addr st l h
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
theorem NoDupNat_PteEntry_vaddr_uq_hh (l : List PteEntry) (hn : NoDupNat (l.map (·.vaddr))) (x y : PteEntry) (hx : x ∈ l) (hy : y ∈ l) (e : x.vaddr = y.vaddr) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_PteEntry_vaddr_ax_hh (l : List PteEntry) (a : PteEntry) (hn : NoDupNat (l.map (·.vaddr))) (h : ∀ y ∈ l, y.vaddr ≠ a.vaddr) : NoDupNat ((l ++ [a]).map (·.vaddr)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem insertSortedVma_ip_hh (v0 : MincoreVma) (l : List MincoreVma) : (insertSortedVma v0 l).Perm (v0 :: l) := by
  induction l with
  | nil => simp [insertSortedVma]
  | cons a0 t ih => simp only [insertSortedVma]; split <;> first | exact List.Perm.refl _ | exact (ih.cons a0).trans (List.Perm.swap _ _ _)
theorem insertSortedVma_im_hh (v0 : MincoreVma) (l : List MincoreVma) (x : MincoreVma) : x ∈ insertSortedVma v0 l ↔ x = v0 ∨ x ∈ l := by
  rw [(insertSortedVma_ip_hh v0 l).mem_iff, List.mem_cons]
grind_pattern insertSortedVma_im_hh => x ∈ insertSortedVma v0 l
theorem insertSortedVma_il_hh (v0 : MincoreVma) (l : List MincoreVma) : (insertSortedVma v0 l).length = l.length + 1 := by
  rw [(insertSortedVma_ip_hh v0 l).length_eq, List.length_cons]
grind_pattern insertSortedVma_il_hh => (insertSortedVma v0 l).length
--auto
theorem nd (l : List Nat) : NoDupNat l ↔ l.Pairwise (· ≠ ·) := by
  induction l with
  | nil => exact ⟨fun _ => List.Pairwise.nil, fun _ => trivial⟩
  | cons a r ih => exact ⟨fun h => List.Pairwise.cons (fun x m e => h.1 (by rw [e]; exact m)) (ih.1 h.2), fun h => by cases h with | cons a b => exact ⟨fun m => a _ m rfl, ih.2 b⟩⟩
theorem na (l : List Nat) (k : Nat) (h : NoDupNat l) (g : k ∉ l) : NoDupNat (l ++ [k]) :=
  (nd _).2 (List.pairwise_append.2 ⟨(nd _).1 h, List.pairwise_singleton _ _, fun a m b n e => g (by rw [← List.mem_singleton.1 n, ← e]; exact m)⟩)
theorem ns (l r : List Nat) (h : NoDupNat l) (g : r.Sublist l) : NoDupNat r := (nd _).2 (((nd _).1 h).sublist g)
theorem oi {α : Type} (o : Option α) (h : o.isSome = false) : o = none := by
  cases o with
  | none => rfl
  | some x => cases h
theorem sd (l : List MincoreVma) : SortedDisjointMincore l ↔ (∀ v ∈ l, v.vmStart < v.vmEnd) ∧ l.Pairwise (fun a b => a.vmEnd ≤ b.vmStart) := by
  induction l with
  | nil => exact ⟨fun _ => ⟨fun v m => (by cases m), List.Pairwise.nil⟩, fun _ => trivial⟩
  | cons a t ih => cases t with
    | nil => exact ⟨fun h => ⟨fun v m => by rw [List.mem_singleton.1 m]; exact h, List.pairwise_singleton _ _⟩, fun h => h.1 a List.mem_cons_self⟩
    | cons b r =>
      constructor
      · intro ⟨h1, h2, h3⟩; obtain ⟨i1, i2⟩ := ih.1 h3; refine ⟨fun v m => (List.mem_cons.1 m).elim (fun q => by rw [q]; exact h1) (i1 v), List.pairwise_cons.2 ⟨fun v m => ?_, i2⟩⟩
        rcases List.mem_cons.1 m with m | m
        · rw [m]; exact h2
        · have := (List.pairwise_cons.1 i2).1 v m; have := i1 b List.mem_cons_self; omega
      · intro ⟨h1, h2⟩; obtain ⟨p1, p2⟩ := List.pairwise_cons.1 h2
        exact ⟨h1 a List.mem_cons_self, p1 b List.mem_cons_self, ih.2 ⟨fun v m => h1 v (List.mem_cons_of_mem _ m), p2⟩⟩
theorem im (v : MincoreVma) (l : List MincoreVma) : ∀ x ∈ insertSortedVma v l, x = v ∨ x ∈ l := by
  induction l with
  | nil => intro x m; exact Or.inl (List.mem_singleton.1 m)
  | cons a t ih => intro x m; simp only [insertSortedVma] at m; split at m
                   · exact List.mem_cons.1 m
                   · rcases List.mem_cons.1 m with m | m
                     · rw [m]; exact Or.inr List.mem_cons_self
                     · exact (ih x m).imp id (List.mem_cons_of_mem _)
theorem is (v : MincoreVma) (hv : v.vmStart < v.vmEnd) (l : List MincoreVma) (h : SortedDisjointMincore l) (o : ∀ x ∈ l, x.vmEnd ≤ v.vmStart ∨ v.vmEnd ≤ x.vmStart) : SortedDisjointMincore (insertSortedVma v l) := by
  rw [sd] at h ⊢; obtain ⟨h1, h2⟩ := h; refine ⟨fun x m => (im v l x m).elim (fun q => by rw [q]; exact hv) (h1 x), ?_⟩
  induction l with
  | nil => exact List.pairwise_singleton _ _
  | cons a t ih =>
    obtain ⟨p1, p2⟩ := List.pairwise_cons.1 h2; have o1 := o a List.mem_cons_self; have a1 := h1 a List.mem_cons_self; simp only [insertSortedVma]; split
    · refine List.pairwise_cons.2 ⟨fun x m => ?_, h2⟩
      rcases List.mem_cons.1 m with m | m
      · rw [m]; omega
      · have := p1 x m; omega
    · refine List.pairwise_cons.2 ⟨fun x m => ?_, ih (fun x m => o x (List.mem_cons_of_mem _ m)) (fun x m => h1 x (List.mem_cons_of_mem _ m)) p2⟩
      rcases im v t x m with q | q
      · rw [q]; omega
      · exact p1 x q
theorem up (i : Nat) (t : PteState) (l : List PteEntry) (h : NoDupNat (l.map (·.vaddr))) : (∀ k ∈ (upsertPte i t l).map (·.vaddr), k ∈ l.map (·.vaddr) ∨ k = i) ∧ NoDupNat ((upsertPte i t l).map (·.vaddr)) := by
  induction l with
  | nil => exact ⟨fun k m => Or.inr (List.mem_singleton.1 m), ⟨by simp, trivial⟩⟩
  | cons a r ih =>
    obtain ⟨i1, i2⟩ := ih h.2; simp only [upsertPte]; split
    · exact ⟨fun k m => Or.inl m, h⟩
    · rename_i z; have z : a.vaddr ≠ i := by simpa using z
      refine ⟨fun k m => ?_, ⟨fun m => (i1 _ m).elim h.1 z, i2⟩⟩
      rcases List.mem_cons.1 m with m | m
      · rw [m]; exact Or.inl List.mem_cons_self
      · exact (i1 k m).imp (List.mem_cons_of_mem _) id
theorem ev (s : MincoreState) (v : MincoreVma) (k : Nat) : ∀ b, (evalVmaRange s v b k).length = k ∧ (∀ x ∈ evalVmaRange s v b k, x = 0 ∨ x = 1) ∧ ∀ i, i < k → (evalVmaRange s v b k)[i]? = some (if pageResident s v (b + i) then 1 else 0) := by
  induction k with
  | zero => intro b; exact ⟨rfl, fun x m => (by cases m), fun i h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro b; obtain ⟨i1, i2, i3⟩ := ih (b + 1); refine ⟨congrArg (· + 1) i1, fun x m => ?_, fun i h => ?_⟩
    · rcases List.mem_cons.1 m with m | m
      · rw [m]; split
        · exact Or.inr rfl
        · exact Or.inl rfl
      · exact i2 x m
    · cases i with
      | zero => rfl
      | succ i => have := i3 i (Nat.lt_of_succ_lt_succ h); rw [show b + 1 + i = b + (i + 1) from by omega] at this; exact this
theorem wk (s : MincoreState) (e : Nat) (l : List MincoreVma) : ∀ c, (∀ v ∈ l, v.vmStart < v.vmEnd) → l.Pairwise (fun a b => a.vmEnd ≤ b.vmStart) → (∀ r, walkVmasMincore s c e l = some r → r.length = e - c ∧ (∀ x ∈ r, x = 0 ∨ x = 1) ∧ ∀ i, i < e - c → ∀ v ∈ l, v.vmStart ≤ c + i → c + i < v.vmEnd → r[i]? = some (if pageResident s v (c + i) then 1 else 0)) ∧ ∀ h, c ≤ h → h < e → (∀ v ∈ l, ¬ (v.vmStart ≤ h ∧ h < v.vmEnd)) → walkVmasMincore s c e l = none := by
  induction l with
  | nil =>
    intro c _ _; simp only [walkVmasMincore]; refine ⟨fun r h => ?_, fun h a b _ => by rw [if_neg (by omega)]⟩
    split at h
    · cases h; exact ⟨by simp; omega, fun x m => (by cases m), fun i _ v m => (by cases m)⟩
    · cases h
  | cons v t ih =>
    intro c h1 h2; obtain ⟨p1, p2⟩ := List.pairwise_cons.1 h2; have v1 := h1 v List.mem_cons_self
    have I := fun c => ih c (fun x m => h1 x (List.mem_cons_of_mem _ m)) p2; simp only [walkVmasMincore]; split
    · rename_i z; refine ⟨fun r h => ?_, fun h a b _ => by omega⟩
      cases h; exact ⟨by simp; omega, fun x m => (by cases m), fun i k => by omega⟩
    · rename_i z; split
      · rename_i y; obtain ⟨j1, j2⟩ := I c; refine ⟨fun r h => ?_, fun h a b g => j2 h a b fun x m => g x (List.mem_cons_of_mem _ m)⟩
        obtain ⟨k1, k2, k3⟩ := j1 r h; refine ⟨k1, k2, fun i a x m b d => ?_⟩
        rcases List.mem_cons.1 m with m | m
        · rw [m] at d; omega
        · exact k3 i a x m b d
      · rename_i y; split
        · exact ⟨fun r h => (by cases h), fun _ _ _ _ => rfl⟩
        · rename_i x; have E1 : min e v.vmEnd ≤ e := Nat.min_le_left _ _; have E2 : min e v.vmEnd ≤ v.vmEnd := Nat.min_le_right _ _
          have E3 : min e v.vmEnd = e ∨ min e v.vmEnd = v.vmEnd := by omega
          have E4 : c < min e v.vmEnd := by omega
          generalize min e v.vmEnd = m at *; obtain ⟨j1, j2⟩ := I m; obtain ⟨e1, e2, e3⟩ := ev s v (m - c) c
          refine ⟨fun r h => ?_, fun h a b g => ?_⟩
          · split at h
            · cases h
            · rename_i q w; cases h; obtain ⟨k1, k2, k3⟩ := j1 _ w
              refine ⟨by rw [List.length_append]; omega, fun x m => (List.mem_append.1 m).elim (e2 x) (k2 x), fun i a u mu b d => ?_⟩
              by_cases f : i < m - c
              · rw [List.getElem?_append_left (by omega), e3 i f]; rcases List.mem_cons.1 mu with mu | mu
                · rw [mu]
                · have := p1 u mu; omega
              · rw [List.getElem?_append_right (by omega), e1]; rcases List.mem_cons.1 mu with mu | mu
                · rw [mu] at d; omega
                · have := k3 (i - (m - c)) (by omega) u mu; rw [show m + (i - (m - c)) = c + i from by omega] at this; exact this b d
          · have := g v List.mem_cons_self; rw [j2 h (by omega) b fun x m => g x (List.mem_cons_of_mem _ m)]
theorem ini : ValidMincore initMincore := ⟨trivial, trivial, fun b m => (by cases m)⟩
theorem step_ok (s : MincoreState) (o : MincoreOp) (h : ValidMincore s) : ValidMincore (stepMincore s o) := by
  have ⟨h1, h2, h3⟩ := h
  cases o with
  | addVma a b p k =>
    simp only [stepMincore]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at z
      refine ⟨is _ (by (try dsimp only); omega) _ h1 fun x m => ?_, h2, h3⟩
      have : ¬ vmaOverlaps a b x = true := fun q => z.2 (List.any_eq_true.2 ⟨x, m, q⟩)
      simp only [vmaOverlaps, Bool.and_eq_true, decide_eq_true_eq] at this; (try dsimp only); omega
  | setPte a t => exact ⟨h1, (up a t _ h2).2, h3⟩
  | insertPageCache a b => simp only [stepMincore]; split <;> exact h
  | evictPageCache a b => exact h
  | insertSwapCache a => simp only [stepMincore]; split <;> exact h
  | evictSwapCache a => exact h
  | runMincore a n =>
    simp only [stepMincore]; split
    · exact ⟨h1, h2, fun b m => (by cases m)⟩
    · split
      · exact h
      · rename_i r e; obtain ⟨d1, d2⟩ := (sd _).1 h1; exact ⟨h1, h2, (((wk s _ _ _ d1 d2).1 _ e).2.1)⟩
theorem cv (a : Nat) (v : MincoreVma) : vmaCovers a v = true ↔ v.vmStart ≤ a ∧ a < v.vmEnd := by simp [vmaCovers]
theorem ch (s : MincoreState) (a n k : Nat) (h : ValidMincore s) (x : a ≤ k) (y : k < a + n) (g : ∀ v ∈ s.vmas, vmaCovers k v = false) : walkVmasMincore s a (a + n) s.vmas = none := by
  obtain ⟨d1, d2⟩ := (sd _).1 h.1; exact (wk s _ _ _ d1 d2).2 k x y fun v m q => by have := g v m; rw [(cv k v).2 q] at this; cases this
theorem cs (s : MincoreState) (a n k : Nat) (h : ValidMincore s) (z : n > 0) (x : a ≤ k) (y : k < a + n) (g : ∀ v ∈ s.vmas, vmaCovers k v = false) : (stepMincore s (.runMincore a n)).lastVec = s.lastVec ∧ (stepMincore s (.runMincore a n)).enomemCount = s.enomemCount + 1 := by
  simp only [stepMincore, ch s a n k h x y g]; rw [if_neg (by simp; omega)]; exact ⟨rfl, rfl⟩
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint sd
--nohint im
--nohint is
--nohint up
--nohint ev
--nohint wk
--nohint ini
--nohint cv
--nohint ch
--nohint cs



theorem run_ok (ops : List MincoreOp) : ∀ s, ValidMincore s → ValidMincore (runMincore s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidMincore (initMincore ) := by
  first | (simp [ValidMincore, initMincore, NoDupNat, vmaOverlaps, vmaCovers, insertSortedVma, lookupPte, upsertPte, pageResident, evalVmaRange, walkVmasMincore, SortedDisjointMincore, NoDupNat_append, insertSortedVma_ins_len, insertSortedVma_ins, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_vaddr_ap_id, NoDupNat_vaddr_upsertPte_id]; done) | grind [ValidMincore, initMincore, NoDupNat, vmaOverlaps, vmaCovers, insertSortedVma, lookupPte, upsertPte, pageResident, evalVmaRange, walkVmasMincore, SortedDisjointMincore, NoDupNat_append, insertSortedVma_ins_len, insertSortedVma_ins, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_vaddr_ap_id, NoDupNat_vaddr_upsertPte_id] | (simp [ValidMincore, initMincore, NoDupNat, vmaOverlaps, vmaCovers, insertSortedVma, lookupPte, upsertPte, pageResident, evalVmaRange, walkVmasMincore, SortedDisjointMincore, NoDupNat_append, insertSortedVma_ins_len, insertSortedVma_ins, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_vaddr_ap_id, NoDupNat_vaddr_upsertPte_id]; omega)
theorem reach_ok  (ops : List MincoreOp) : ValidMincore (runMincore (initMincore ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runMincore (initMincore ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ ini
  · rename_i h z x y g; exact ch _ _ _ _ h x y g
  · rename_i h z x y g; exact (cs _ _ _ _ h z x y g).1
  · rename_i h z x y g; exact (cs _ _ _ _ h z x y g).2
  · rename_i h e; obtain ⟨d1, d2⟩ := (sd _).1 h.1; have := ((wk _ _ _ _ d1 d2).1 _ e).1; omega
  · rename_i h e x m; obtain ⟨d1, d2⟩ := (sd _).1 h.1; exact ((wk _ _ _ _ d1 d2).1 _ e).2.1 x m
  · rename_i h e i m c; obtain ⟨d1, d2⟩ := (sd _).1 h.1; exact ((wk _ _ _ _ d1 d2).1 _ e).2.2 _ (by omega) _ m ((cv _ _).1 c).1 ((cv _ _).1 c).2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
