/-
  AutoPrize (autoprize.org), problem linux-net-mac80211-ba-reorder-mod4096-fsm
  Accepted 2026-12-31, proof id 60841, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem memNat_iff (k : Nat) (l : List Nat) : memNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem allLt_cat (k : Nat) (l m : List Nat) : allLt k (l ++ m) ↔ allLt k l ∧ allLt k m := by
  induction l <;> first | grind [allLt] | grind (splits := 20) [allLt, Option.isSome]
theorem allLt_mono (k j : Nat) (l : List Nat) (h : allLt k l) (hj : k ≤ j) : allLt j l := by
  induction l <;> first | grind [allLt] | grind (splits := 20) [allLt, Option.isSome]
theorem allLt_lt (k : Nat) (l : List Nat) (e : Nat) (h : allLt k l) (hm : e ∈ l) : e < k := by
  induction l <;> first | grind [allLt] | grind (splits := 20) [allLt, Option.isSome]
theorem allLt_gp (n : Nat) (l : List Nat) : allLt n l ↔ ∀ x ∈ l, (x < n) := by
  induction l <;> first | grind [allLt] | grind (splits := 20) [allLt, Option.isSome]
theorem memNat_mt (k : Nat) (l : List Nat) : memNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem memNat_app_or (x : Nat) (l m : List Nat) : memNat x (l ++ m) = (memNat x l || memNat x m) := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem memNat_m_hh (k : Nat) (l : List Nat) : memNat k l = false ↔ k ∉ l := by
  induction l with
  | nil => simp [memNat]
  | cons a0 t ih => simp only [memNat]; first | grind | (split <;> grind)
theorem distinctNat_n_hh (l : List Nat) : (distinctNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [distinctNat]
  | cons a0 t ih => first | (simp only [distinctNat, List.nodup_cons, ih, memNat_m_hh]; done) | grind [distinctNat, List.nodup_cons, memNat_m_hh]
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
theorem ms (x d : Nat) (l : List Nat) : memNat x (shiftDown d l) = memNat (x + d) l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [shiftDown, List.filter_cons] at ih ⊢; split
                   · rename_i z; have z := of_decide_eq_true z; simp only [List.map_cons, memNat, ih]; congr 1
                     rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; omega
                   · rename_i z; have z : ¬ d ≤ a := fun q => z (decide_eq_true q); rw [ih]; simp only [memNat]
                     have : (a == x + d) = false := by simp only [beq_eq_false_iff_ne]; omega
                     rw [this, Bool.false_or]
theorem sc (d a : Nat) (t : List Nat) : shiftDown d (a :: t) = if d ≤ a then (a - d) :: shiftDown d t else shiftDown d t := by
  simp only [shiftDown, List.filter_cons, decide_eq_true_eq]; split <;> rfl
theorem bc (d a : Nat) (t : List Nat) : countBelow d (a :: t) = (if a < d then 1 else 0) + countBelow d t := by
  simp only [countBelow, List.filter_cons, decide_eq_true_eq]; split
  · rw [List.length_cons]; omega
  · omega
theorem ds (d : Nat) (l : List Nat) : (distinctNat l → distinctNat (shiftDown d l)) ∧ (∀ n, allLt n l → allLt (n - d) (shiftDown d l)) ∧ countBelow d l + (shiftDown d l).length = l.length := by
  induction l with
  | nil => exact ⟨fun h => h, fun _ h => h, rfl⟩
  | cons a t ih =>
    obtain ⟨a1, a2, a3⟩ := ih; rw [sc, bc]; by_cases z : d ≤ a
    · rw [if_pos z, if_neg (by omega)]; refine ⟨fun h => ⟨?_, a1 h.2⟩, fun n h => ⟨by have := h.1; omega, a2 n h.2⟩, by simp only [List.length_cons]; omega⟩
      rw [ms, Nat.sub_add_cancel z]; exact h.1
    · rw [if_neg z, if_pos (by omega)]; exact ⟨fun h => a1 h.2, fun n h => a2 n h.2, by simp only [List.length_cons]; omega⟩
theorem b0 (l : List Nat) (h : distinctNat l) : countBelow 1 l = if memNat 0 l = true then 1 else 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [bc, ih h.2]; by_cases z : a = 0
                   · subst z; have := h.1; simp [memNat, this]
                   · rw [if_neg (by omega)]; have : (a == 0) = false := by simpa using z
                     simp only [memNat, this, Bool.false_or]; omega
theorem am (m n : Nat) (k : m ≤ n) (l : List Nat) (h : allLt m l) : allLt n l := by
  induction l with
  | nil => trivial
  | cons a t ih => exact ⟨Nat.lt_of_lt_of_le h.1 k, ih h.2⟩
theorem mt (n : Nat) (l : List Nat) (h : allLt n l) (x : Nat) (k : n ≤ x) : memNat x l = false := by
  induction l with
  | nil => rfl
  | cons a t ih => have : (a == x) = false := by have := h.1; simp only [beq_eq_false_iff_ne]; omega
                   simp only [memNat, this, ih h.2, Bool.or_false]
theorem dh (n : Nat) (l : List Nat) : drainHead (n + 1) l = if memNat 0 l then ((drainHead n (shiftDown 1 l)).1 + 1, (drainHead n (shiftDown 1 l)).2) else (0, l) := rfl
theorem dd (n : Nat) (l : List Nat) (h : distinctNat l) (k : allLt n l) : distinctNat (drainHead n l).2 ∧ allLt n (drainHead n l).2 ∧ memNat 0 (drainHead n l).2 = false ∧ (drainHead n l).1 + (drainHead n l).2.length = l.length ∧ (memNat 0 l = true → 1 ≤ (drainHead n l).1) := by
  induction n generalizing l with
  | zero => have q := mt 0 l k 0 (Nat.le_refl _); exact ⟨h, k, q, Nat.zero_add _, fun e => (by rw [q] at e; cases e)⟩
  | succ n ih =>
    rw [dh]; obtain ⟨a1, a2, a3⟩ := ds 1 l; have b := b0 l h; split
    · rename_i z; rw [if_pos z] at b; obtain ⟨c1, c2, c3, c4, _⟩ := ih _ (a1 h) (a2 _ k)
      exact ⟨c1, am n _ (Nat.le_succ n) _ c2, c3, by simp only []; omega, fun _ => Nat.succ_le_succ (Nat.zero_le _)⟩
    · rename_i z; exact ⟨h, k, by simpa using z, Nat.zero_add _, fun e => absurd e z⟩
theorem bld (a w : Nat) (st : List Nat) (r d f o u b i : Nat) (h1 : a < seqMod) (h2 : 1 ≤ w) (h3 : w ≤ 256) (h4 : distinctNat st) (h5 : allLt w st) (h6 : memNat 0 st = false) (h7 : r = st.length + d + f) : ValidBaReorder { headSeq := a, bufSize := w, stored := st, rxAccepted := r, delivered := d, flushed := f, oldDrops := o, dupDrops := u, barEvents := b, invalidSeqs := i } := ⟨h1, h2, h3, h4, h5, h6, h7⟩
theorem hm (x : Nat) : x % seqMod < seqMod := Nat.mod_lt _ (by decide)
theorem step_ok (s : BaReorderState) (o : BaReorderOp) (h : ValidBaReorder s) : ValidBaReorder (stepBaReorder s o) := by
  have h0 := h; obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases o with
  | rxFrame m =>
    simp only [stepBaReorder]; split
    · exact h0
    · split
      · exact h0
      · split
        · rename_i y; split
          · exact h0
          · rename_i x; have x : memNat ((m + seqMod - s.headSeq) % seqMod) s.stored = false := by simpa using x
            split
            · obtain ⟨c1, c2, c3, c4, _⟩ := dd s.bufSize (0 :: s.stored) ⟨h6, h4⟩ ⟨h2, h5⟩
              simp only [List.length_cons] at c4
              exact bld _ _ _ _ _ _ _ _ _ _ (hm _) h2 h3 c1 c2 c3 (by omega)
            · rename_i v; have v : ((m + seqMod - s.headSeq) % seqMod == 0) = false := by simpa using v
              exact ⟨h1, h2, h3, ⟨x, h4⟩, ⟨y, h5⟩, by simp only [memNat, v, h6, Bool.or_false], by simp only [List.length_cons]; omega⟩
        · rename_i y; obtain ⟨a1, a2, a3⟩ := ds ((m + seqMod - s.headSeq) % seqMod - s.bufSize + 1) s.stored
          have a2 := a2 _ h5
          obtain ⟨c1, c2, c3, c4, _⟩ := dd s.bufSize ((s.bufSize - 1) :: shiftDown ((m + seqMod - s.headSeq) % seqMod - s.bufSize + 1) s.stored) ⟨mt _ _ a2 _ (by omega), a1 h4⟩ ⟨by omega, am _ _ (Nat.sub_le _ _) _ a2⟩
          simp only [List.length_cons] at c4
          exact bld _ _ _ _ _ _ _ _ _ _ (hm _) h2 h3 c1 c2 c3 (by omega)
  | rxBar m =>
    simp only [stepBaReorder]; split
    · exact h0
    · split
      · exact h0
      · obtain ⟨a1, a2, a3⟩ := ds ((m + seqMod - s.headSeq) % seqMod) s.stored
        obtain ⟨c1, c2, c3, c4, _⟩ := dd s.bufSize (shiftDown ((m + seqMod - s.headSeq) % seqMod) s.stored) (a1 h4) (am _ _ (Nat.sub_le _ _) _ (a2 _ h5))
        exact bld _ _ _ _ _ _ _ _ _ _ (hm _) h2 h3 c1 c2 c3 (by omega)
  | sessionTeardown => exact ⟨h1, h2, h3, trivial, trivial, rfl, by simp only [stepBaReorder, List.length_nil]; omega⟩
theorem hd (s : BaReorderState) (h : ValidBaReorder s) : s.delivered + 1 ≤ (stepBaReorder s (.rxFrame s.headSeq)).delivered := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have e : (s.headSeq + seqMod - s.headSeq) % seqMod = 0 := by rw [Nat.add_sub_cancel_left]; rfl
  obtain ⟨_, _, _, _, c5⟩ := dd s.bufSize (0 :: s.stored) ⟨h6, h4⟩ ⟨h2, h5⟩
  have c5 := c5 (by simp [memNat])
  simp only [stepBaReorder, e, h6]; rw [if_neg (by omega), if_neg (by decide), if_pos (by omega)]
  exact Nat.add_le_add_left c5 _
--nohint ms
--nohint sc
--nohint bc
--nohint ds
--nohint b0
--nohint am
--nohint mt
--nohint dh
--nohint dd
--nohint bld
--nohint hm
--nohint hd



theorem run_ok (ops : List BaReorderOp) : ∀ s, ValidBaReorder s → ValidBaReorder (runBaReorder s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (ssn w : Nat) : ValidBaReorder (initBaReorder ssn w) := by
  first | (simp [ValidBaReorder, initBaReorder, seqMod, seqHalf, memNat, distinctNat, allLt, shiftDown, countBelow, drainHead, memNat_iff, allLt_cat, allLt_mono, allLt_lt, allLt_gp, memNat_mt, memNat_app_or]; done) | grind [ValidBaReorder, initBaReorder, seqMod, seqHalf, memNat, distinctNat, allLt, shiftDown, countBelow, drainHead, memNat_iff, allLt_cat, allLt_mono, allLt_lt, allLt_gp, memNat_mt, memNat_app_or] | (simp [ValidBaReorder, initBaReorder, seqMod, seqHalf, memNat, distinctNat, allLt, shiftDown, countBelow, drainHead, memNat_iff, allLt_cat, allLt_mono, allLt_lt, allLt_gp, memNat_mt, memNat_app_or]; omega)
theorem reach_ok (ssn w : Nat) (ops : List BaReorderOp) : ValidBaReorder (runBaReorder (initBaReorder ssn w) ops) := run_ok ops _ (init_ok ssn w)
grind_pattern reach_ok => runBaReorder (initBaReorder ssn w) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidBaReorder, initBaReorder, seqMod, seqHalf, memNat, distinctNat, allLt, shiftDown, countBelow, drainHead, memNat_iff, allLt_cat, allLt_mono, allLt_lt, allLt_gp, memNat_mt, memNat_app_or]; done) | grind [ValidBaReorder, initBaReorder, seqMod, seqHalf, memNat, distinctNat, allLt, shiftDown, countBelow, drainHead, memNat_iff, allLt_cat, allLt_mono, allLt_lt, allLt_gp, memNat_mt, memNat_app_or] | (simp [ValidBaReorder, initBaReorder, seqMod, seqHalf, memNat, distinctNat, allLt, shiftDown, countBelow, drainHead, memNat_iff, allLt_cat, allLt_mono, allLt_lt, allLt_gp, memNat_mt, memNat_app_or]; omega))
  · exact hd _ (by assumption)
  · grind [ValidBaReorder, stepBaReorder, seqMod, seqHalf, memNat, distinctNat, allLt, shiftDown, countBelow, drainHead, memNat_iff, allLt_cat, allLt_mono, allLt_lt, allLt_gp, memNat_mt, memNat_app_or]
  · rename_i s h; exact (step_ok s _ h).2.2.2.2.2.1
  · grind [ValidBaReorder, stepBaReorder, seqMod, seqHalf, memNat, distinctNat, allLt, shiftDown, countBelow, drainHead, memNat_iff, allLt_cat, allLt_mono, allLt_lt, allLt_gp, memNat_mt, memNat_app_or]
  · grind [ValidBaReorder, stepBaReorder, seqMod, seqHalf, memNat, distinctNat, allLt, shiftDown, countBelow, drainHead, memNat_iff, allLt_cat, allLt_mono, allLt_lt, allLt_gp, memNat_mt, memNat_app_or]
  · grind [ValidBaReorder, stepBaReorder, seqMod, seqHalf, memNat, distinctNat, allLt, shiftDown, countBelow, drainHead, memNat_iff, allLt_cat, allLt_mono, allLt_lt, allLt_gp, memNat_mt, memNat_app_or]
  · grind [ValidBaReorder, stepBaReorder, seqMod, seqHalf, memNat, distinctNat, allLt, shiftDown, countBelow, drainHead, memNat_iff, allLt_cat, allLt_mono, allLt_lt, allLt_gp, memNat_mt, memNat_app_or]
  · grind [ValidBaReorder, stepBaReorder, seqMod, seqHalf, memNat, distinctNat, allLt, shiftDown, countBelow, drainHead, memNat_iff, allLt_cat, allLt_mono, allLt_lt, allLt_gp, memNat_mt, memNat_app_or]
  · grind [ValidBaReorder, stepBaReorder, seqMod, seqHalf, memNat, distinctNat, allLt, shiftDown, countBelow, drainHead, memNat_iff, allLt_cat, allLt_mono, allLt_lt, allLt_gp, memNat_mt, memNat_app_or]
  · grind [ValidBaReorder, stepBaReorder, seqMod, seqHalf, memNat, distinctNat, allLt, shiftDown, countBelow, drainHead, memNat_iff, allLt_cat, allLt_mono, allLt_lt, allLt_gp, memNat_mt, memNat_app_or]
  · grind [ValidBaReorder, stepBaReorder, seqMod, seqHalf, memNat, distinctNat, allLt, shiftDown, countBelow, drainHead, memNat_iff, allLt_cat, allLt_mono, allLt_lt, allLt_gp, memNat_mt, memNat_app_or]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBaReorder]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [seqMod, seqHalf, memNat, distinctNat, allLt, shiftDown, countBelow, drainHead, memNat_iff, allLt_cat, allLt_mono, allLt_lt, allLt_gp, memNat_mt, memNat_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBaReorder]) <;> (repeat' split) <;> first | rfl | grind [seqMod, seqHalf, memNat, distinctNat, allLt, shiftDown, countBelow, drainHead, memNat_iff, allLt_cat, allLt_mono, allLt_lt, allLt_gp, memNat_mt, memNat_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBaReorder]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [seqMod, seqHalf, memNat, distinctNat, allLt, shiftDown, countBelow, drainHead, memNat_iff, allLt_cat, allLt_mono, allLt_lt, allLt_gp, memNat_mt, memNat_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBaReorder]) <;> (repeat' split) <;> first | rfl | grind [seqMod, seqHalf, memNat, distinctNat, allLt, shiftDown, countBelow, drainHead, memNat_iff, allLt_cat, allLt_mono, allLt_lt, allLt_gp, memNat_mt, memNat_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBaReorder]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [seqMod, seqHalf, memNat, distinctNat, allLt, shiftDown, countBelow, drainHead, memNat_iff, allLt_cat, allLt_mono, allLt_lt, allLt_gp, memNat_mt, memNat_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBaReorder]) <;> (repeat' split) <;> first | rfl | grind [seqMod, seqHalf, memNat, distinctNat, allLt, shiftDown, countBelow, drainHead, memNat_iff, allLt_cat, allLt_mono, allLt_lt, allLt_gp, memNat_mt, memNat_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBaReorder]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [seqMod, seqHalf, memNat, distinctNat, allLt, shiftDown, countBelow, drainHead, memNat_iff, allLt_cat, allLt_mono, allLt_lt, allLt_gp, memNat_mt, memNat_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBaReorder]) <;> (repeat' split) <;> first | rfl | grind [seqMod, seqHalf, memNat, distinctNat, allLt, shiftDown, countBelow, drainHead, memNat_iff, allLt_cat, allLt_mono, allLt_lt, allLt_gp, memNat_mt, memNat_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBaReorder]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [seqMod, seqHalf, memNat, distinctNat, allLt, shiftDown, countBelow, drainHead, memNat_iff, allLt_cat, allLt_mono, allLt_lt, allLt_gp, memNat_mt, memNat_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBaReorder]) <;> (repeat' split) <;> first | rfl | grind [seqMod, seqHalf, memNat, distinctNat, allLt, shiftDown, countBelow, drainHead, memNat_iff, allLt_cat, allLt_mono, allLt_lt, allLt_gp, memNat_mt, memNat_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBaReorder]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [seqMod, seqHalf, memNat, distinctNat, allLt, shiftDown, countBelow, drainHead, memNat_iff, allLt_cat, allLt_mono, allLt_lt, allLt_gp, memNat_mt, memNat_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBaReorder]) <;> (repeat' split) <;> first | rfl | grind [seqMod, seqHalf, memNat, distinctNat, allLt, shiftDown, countBelow, drainHead, memNat_iff, allLt_cat, allLt_mono, allLt_lt, allLt_gp, memNat_mt, memNat_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBaReorder]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [seqMod, seqHalf, memNat, distinctNat, allLt, shiftDown, countBelow, drainHead, memNat_iff, allLt_cat, allLt_mono, allLt_lt, allLt_gp, memNat_mt, memNat_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBaReorder]) <;> (repeat' split) <;> first | rfl | grind [seqMod, seqHalf, memNat, distinctNat, allLt, shiftDown, countBelow, drainHead, memNat_iff, allLt_cat, allLt_mono, allLt_lt, allLt_gp, memNat_mt, memNat_app_or]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
