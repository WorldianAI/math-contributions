/-
  AutoPrize (autoprize.org), problem linux-mm-khugepaged-shmem-file-order9-isize-containment
  Accepted 2026-12-31, proof id 61255, first solver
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
theorem PairwiseDisjoint_pw_hh (l : List CacheEntry) : PairwiseDisjoint l ↔ l.Pairwise (fun uu vv => entriesDisjoint uu vv) := by
  induction l with
  | nil => simp [PairwiseDisjoint]
  | cons a t ih => first | (simp only [PairwiseDisjoint, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [PairwiseDisjoint]
    | cons c u =>
      simp only [PairwiseDisjoint] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem PairwiseDisjoint_sl_hh (l m : List CacheEntry) (h : m.Sublist l) (h2 : PairwiseDisjoint l) : PairwiseDisjoint m := by
  rw [PairwiseDisjoint_pw_hh] at *; exact h2.sublist h
theorem PairwiseDisjoint_tail_sq (l : List CacheEntry) (h : PairwiseDisjoint l) : PairwiseDisjoint l.tail := PairwiseDisjoint_sl_hh _ _ (List.tail_sublist _) h
theorem PairwiseDisjoint_dropLast_sq (l : List CacheEntry) (h : PairwiseDisjoint l) : PairwiseDisjoint l.dropLast := PairwiseDisjoint_sl_hh _ _ (List.dropLast_sublist _) h
--auto
theorem pd (l : List CacheEntry) : PairwiseDisjoint l ↔ l.Pairwise entriesDisjoint := by
  induction l with
  | nil => exact ⟨fun _ => List.Pairwise.nil, fun _ => trivial⟩
  | cons a t ih => rw [List.pairwise_cons]; exact and_congr Iff.rfl ih
def E (n : Nat) (e : CacheEntry) : Prop := match e with
  | .basePage p _ _ _ => p < n
  | .hugeFolio h _ => h % HPAGE_PMD_NR = 0 ∧ h + HPAGE_PMD_NR ≤ n
theorem mp (g : CacheEntry → CacheEntry) (hg : ∀ e, entryStart (g e) = entryStart e ∧ entryLen (g e) = entryLen e) (hE : ∀ n e, E n e → E n (g e)) (n : Nat) (l : List CacheEntry) (h : PairwiseDisjoint l) (h2 : ∀ e ∈ l, E n e) : PairwiseDisjoint (l.map g) ∧ ∀ e ∈ l.map g, E n e := by
  refine ⟨(pd _).2 (List.pairwise_map.2 (((pd _).1 h).imp fun {a b} q => ?_)), fun e m => ?_⟩
  · unfold entriesDisjoint at q ⊢; rw [(hg a).1, (hg a).2, (hg b).1, (hg b).2]; exact q
  · obtain ⟨x, m, q⟩ := List.mem_map.1 m; rw [← q]; exact hE n x (h2 x m)
theorem te (n k : Nat) (a : CacheEntry) : truncateEntry n a = [] ∨ ∃ y, truncateEntry n a = [y] ∧ entryStart y = entryStart a ∧ entryLen y ≤ entryLen a ∧ (E k a → E n y) := by
  cases a with
  | basePage p d q r => simp only [truncateEntry]; split
                        · rename_i z; exact Or.inr ⟨_, rfl, rfl, Nat.le_refl _, fun _ => z⟩
                        · exact Or.inl rfl
  | hugeFolio p d => simp only [truncateEntry]; split
                     · rename_i z; exact Or.inr ⟨_, rfl, rfl, Nat.le_refl _, fun e => ⟨e.1, z⟩⟩
                     · split
                       · rename_i z; exact Or.inr ⟨_, rfl, rfl, by simp only [entryLen]; decide, fun _ => z⟩
                       · exact Or.inl rfl
theorem tr (n k : Nat) (l : List CacheEntry) (h : PairwiseDisjoint l) (h2 : ∀ e ∈ l, E k e) : PairwiseDisjoint (l.flatMap (truncateEntry n)) ∧ (∀ x ∈ l.flatMap (truncateEntry n), E n x) ∧ ∀ x ∈ l.flatMap (truncateEntry n), ∃ e ∈ l, entryStart x = entryStart e ∧ entryLen x ≤ entryLen e := by
  induction l with
  | nil => exact ⟨trivial, fun x m => (by cases m), fun x m => (by cases m)⟩
  | cons a t ih =>
    obtain ⟨i1, i2, i3⟩ := ih h.2 fun e m => h2 e (List.mem_cons_of_mem _ m); rw [List.flatMap_cons]
    rcases te n k a with q | ⟨y, q, q1, q2, q3⟩
    · rw [q]; exact ⟨i1, i2, fun x m => let ⟨e, m, r⟩ := i3 x m; ⟨e, List.mem_cons_of_mem _ m, r⟩⟩
    · rw [q]; refine ⟨⟨fun x m => ?_, i1⟩, fun x m => ?_, fun x m => ?_⟩
      · obtain ⟨e, m, r1, r2⟩ := i3 x m; have := h.1 e m; unfold entriesDisjoint at this ⊢; omega
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact q3 (h2 a (by simp))
        · exact i2 x m
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact ⟨a, by simp, q1, q2⟩
        · obtain ⟨e, m, r⟩ := i3 x m; exact ⟨e, List.mem_cons_of_mem _ m, r⟩
theorem step_ok (s : ShmemInode) (o : KhugeOp) (h : ValidKhuge s) : ValidKhuge (stepKhuge s o) := by
  have ⟨h1, h2⟩ := h; have h2 : ∀ e ∈ s.entries, E s.iSizePages e := h2
  have R : ∀ (a b c d e f g : Nat) (l : List CacheEntry), PairwiseDisjoint l → (∀ e ∈ l, E a e) → ValidKhuge ⟨a, b, l, c, d, e, f, g, s.rejectCount⟩ := fun a b c d e f g l x y => ⟨x, y⟩
  cases o with
  | faultBase p d =>
    simp only [stepKhuge]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at z; refine R _ _ _ _ _ _ _ _ ⟨fun x m => ?_, h1⟩ fun x m => ?_
      · have : ¬ entryCovers p x = true := fun k => z.2 (List.any_eq_true.2 ⟨x, m, k⟩)
        simp only [entryCovers, Bool.and_eq_true, decide_eq_true_eq] at this; have l0 : entryLen x ≥ 1 := by cases x <;> simp [entryLen, HPAGE_PMD_NR]
        unfold entriesDisjoint; simp only [entryStart, entryLen] at this l0 ⊢; omega
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Nat.lt_of_not_le z.1
        · exact h2 x m
  | setPin p b =>
    simp only [stepKhuge]; have := mp (fun e => match e with | .basePage q d _ wb => if q == p then .basePage q d b wb else e | _ => e) (fun e => ?_) (fun n e k => ?_) _ _ h1 h2
    · exact R _ _ _ _ _ _ _ _ this.1 this.2
    · cases e with
      | basePage q d x y => (try dsimp only); split <;> exact ⟨rfl, rfl⟩
      | hugeFolio q d => exact ⟨rfl, rfl⟩
    · cases e with
      | basePage q d x y => (try dsimp only); split <;> exact k
      | hugeFolio q d => exact k
  | setWriteback p b =>
    simp only [stepKhuge]; have := mp (fun e => match e with | .basePage q d pin _ => if q == p then .basePage q d pin b else e | _ => e) (fun e => ?_) (fun n e k => ?_) _ _ h1 h2
    · exact R _ _ _ _ _ _ _ _ this.1 this.2
    · cases e with
      | basePage q d x y => (try dsimp only); split <;> exact ⟨rfl, rfl⟩
      | hugeFolio q d => exact ⟨rfl, rfl⟩
    · cases e with
      | basePage q d x y => (try dsimp only); split <;> exact k
      | hugeFolio q d => exact k
  | collapseFile t =>
    simp only [stepKhuge]; split
    · exact h
    · rename_i z1; have z1 : t % HPAGE_PMD_NR = 0 := by simpa using z1
      split
      · exact h
      · rename_i z2; split
        · exact h
        · split
          · exact h
          · refine R _ _ _ _ _ _ _ _ ⟨fun x m => ?_, (pd _).2 (((pd _).1 h1).sublist List.filter_sublist)⟩ fun x m => ?_
            · obtain ⟨m, y⟩ := List.mem_filter.1 m; have e := h2 x m; cases x with
              | basePage p a b c => have y : ¬ (t ≤ p ∧ p < t + HPAGE_PMD_NR) := fun k => (by simp [inWindow, entryStart, k.1, k.2] at y)
                                    simp only [entriesDisjoint, entryStart, entryLen]; omega
              | hugeFolio p a => have y : ¬ (t ≤ p ∧ p < t + HPAGE_PMD_NR) := fun k => (by simp [inWindow, entryStart, k.1, k.2] at y)
                                 have e1 := e.1; simp only [entriesDisjoint, entryStart, entryLen, HPAGE_PMD_NR] at *; omega
            · rcases List.mem_cons.1 m with m | m
              · rw [m]; exact ⟨z1, by omega⟩
              · exact h2 x (List.mem_filter.1 m).1
  | truncateInode n =>
    simp only [stepKhuge]; split
    · rename_i z; refine R _ _ _ _ _ _ _ _ h1 fun x m => ?_
      have := h2 x m; cases x with
      | basePage p a b c => exact Nat.lt_of_lt_of_le this z
      | hugeFolio p a => exact ⟨this.1, Nat.le_trans this.2 z⟩
    · have := tr n _ _ h1 h2; exact R _ _ _ _ _ _ _ _ this.1 this.2.1
theorem c5 (s : ShmemInode) (t p : Nat) (d x y : Bool) (h1 : t % HPAGE_PMD_NR = 0) (h2 : t + HPAGE_PMD_NR ≤ s.iSizePages) (m : CacheEntry.basePage p d x y ∈ s.entries) (a : t ≤ p) (b : p < t + HPAGE_PMD_NR) (c : x = true ∨ y = true) : (stepKhuge s (.collapseFile t)).entries = s.entries ∧ (stepKhuge s (.collapseFile t)).pinRejects = s.pinRejects + 1 := by
  simp only [stepKhuge]; rw [if_neg (by simp [h1]), if_neg (by omega), if_pos (List.any_eq_true.2 ⟨_, List.mem_filter.2 ⟨m, by simp [inWindow, entryStart, a, b]⟩, by simpa [isPinnedOrWb] using c⟩)]; exact ⟨rfl, rfl⟩
theorem c7 (s : ShmemInode) (t p : Nat) (x y : Bool) (m : CacheEntry.basePage p true x y ∈ s.entries) (a : t ≤ p) (b : p < t + HPAGE_PMD_NR) : (stepKhuge s (.collapseFile t)).collapsedFolios = s.collapsedFolios + 1 → CacheEntry.hugeFolio t true ∈ (stepKhuge s (.collapseFile t)).entries := by
  simp only [stepKhuge]; split
  · intro h; (try dsimp only at h); omega
  · split
    · intro h; (try dsimp only at h); omega
    · split
      · intro h; (try dsimp only at h); omega
      · split
        · intro h; (try dsimp only at h); omega
        · intro _; have : (s.entries.filter (inWindow t)).any isDirtyEntry = true := List.any_eq_true.2 ⟨_, List.mem_filter.2 ⟨m, by simp [inWindow, entryStart, a, b]⟩, rfl⟩
          (try dsimp only); rw [this]; exact List.mem_cons_self
--nohint pd
--nohint E
--nohint mp
--nohint te
--nohint tr
--nohint c5
--nohint c7



theorem run_ok (ops : List KhugeOp) : ∀ s, ValidKhuge s → ValidKhuge (runKhuge s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (iSizePages maxPtesNone : Nat) : ValidKhuge (initKhuge iSizePages maxPtesNone) := by
  first | (simp [ValidKhuge, initKhuge, HPAGE_PMD_NR, entryStart, entryLen, entryCovers, entriesDisjoint, PairwiseDisjoint, inWindow, isPinnedOrWb, isDirtyEntry, truncateEntry, PairwiseDisjoint_tail_sq, PairwiseDisjoint_dropLast_sq]; done) | grind [ValidKhuge, initKhuge, HPAGE_PMD_NR, entryStart, entryLen, entryCovers, entriesDisjoint, PairwiseDisjoint, inWindow, isPinnedOrWb, isDirtyEntry, truncateEntry, PairwiseDisjoint_tail_sq, PairwiseDisjoint_dropLast_sq] | (simp [ValidKhuge, initKhuge, HPAGE_PMD_NR, entryStart, entryLen, entryCovers, entriesDisjoint, PairwiseDisjoint, inWindow, isPinnedOrWb, isDirtyEntry, truncateEntry, PairwiseDisjoint_tail_sq, PairwiseDisjoint_dropLast_sq]; omega)
theorem reach_ok (iSizePages maxPtesNone : Nat) (ops : List KhugeOp) : ValidKhuge (runKhuge (initKhuge iSizePages maxPtesNone) ops) := run_ok ops _ (init_ok iSizePages maxPtesNone)
grind_pattern reach_ok => runKhuge (initKhuge iSizePages maxPtesNone) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidKhuge, initKhuge, HPAGE_PMD_NR, entryStart, entryLen, entryCovers, entriesDisjoint, PairwiseDisjoint, inWindow, isPinnedOrWb, isDirtyEntry, truncateEntry, PairwiseDisjoint_tail_sq, PairwiseDisjoint_dropLast_sq]; done) | grind [ValidKhuge, initKhuge, HPAGE_PMD_NR, entryStart, entryLen, entryCovers, entriesDisjoint, PairwiseDisjoint, inWindow, isPinnedOrWb, isDirtyEntry, truncateEntry, PairwiseDisjoint_tail_sq, PairwiseDisjoint_dropLast_sq] | (simp [ValidKhuge, initKhuge, HPAGE_PMD_NR, entryStart, entryLen, entryCovers, entriesDisjoint, PairwiseDisjoint, inWindow, isPinnedOrWb, isDirtyEntry, truncateEntry, PairwiseDisjoint_tail_sq, PairwiseDisjoint_dropLast_sq]; omega))
  · (simp_all [HPAGE_PMD_NR, entryStart, entryLen, entryCovers, entriesDisjoint, PairwiseDisjoint, inWindow, isPinnedOrWb, isDirtyEntry, truncateEntry, initKhuge, stepKhuge, runKhuge, ValidKhuge, khugeWitness, PairwiseDisjoint_tail_sq, PairwiseDisjoint_dropLast_sq]; done)
  · (simp_all [HPAGE_PMD_NR, entryStart, entryLen, entryCovers, entriesDisjoint, PairwiseDisjoint, inWindow, isPinnedOrWb, isDirtyEntry, truncateEntry, initKhuge, stepKhuge, runKhuge, ValidKhuge, khugeWitness, PairwiseDisjoint_tail_sq, PairwiseDisjoint_dropLast_sq]; done)
  · (simp_all [HPAGE_PMD_NR, entryStart, entryLen, entryCovers, entriesDisjoint, PairwiseDisjoint, inWindow, isPinnedOrWb, isDirtyEntry, truncateEntry, initKhuge, stepKhuge, runKhuge, ValidKhuge, khugeWitness, PairwiseDisjoint_tail_sq, PairwiseDisjoint_dropLast_sq]; done)
  · (simp_all [HPAGE_PMD_NR, entryStart, entryLen, entryCovers, entriesDisjoint, PairwiseDisjoint, inWindow, isPinnedOrWb, isDirtyEntry, truncateEntry, initKhuge, stepKhuge, runKhuge, ValidKhuge, khugeWitness, PairwiseDisjoint_tail_sq, PairwiseDisjoint_dropLast_sq]; done)
  · rename_i a b c d e f; exact (c5 _ _ _ _ _ _ a b c d e f).1
  · rename_i a b c d e f; exact (c5 _ _ _ _ _ _ a b c d e f).2
  · rename_i a b c d; exact c7 _ _ _ _ _ b c d a
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (simp_all [HPAGE_PMD_NR, entryStart, entryLen, entryCovers, entriesDisjoint, PairwiseDisjoint, inWindow, isPinnedOrWb, isDirtyEntry, truncateEntry, initKhuge, stepKhuge, runKhuge, ValidKhuge, khugeWitness, PairwiseDisjoint_tail_sq, PairwiseDisjoint_dropLast_sq]; done)
