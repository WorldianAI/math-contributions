/-
  AutoPrize (autoprize.org), problem linux-net-ip-frag-reasm-interval-fsm
  Accepted 2026-12-31, proof id 60119, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumLen_append (l m : List Frag) : sumLen (l ++ m) = sumLen l + sumLen m := by
  induction l <;> first | grind [sumLen] | grind (splits := 20) [sumLen, Option.isSome]
theorem insertFrag_ins_len (nf : Frag) (l : List Frag) : (insertFrag nf l).length = l.length + 1 := by
  induction l <;> first | grind [insertFrag] | grind (splits := 20) [insertFrag, Option.isSome]
theorem insertFrag_ins (nf : Frag) (l : List Frag) (x : Frag) : x ∈ insertFrag nf l ↔ x = nf ∨ x ∈ l := by
  induction l <;> first | grind [insertFrag] | grind (splits := 20) [insertFrag, Option.isSome]
theorem sumLen_insertFrag (nf : Frag) (l : List Frag) : sumLen (insertFrag nf l) = sumLen l + (nf.len) := by
  induction l <;> first | grind [insertFrag, sumLen] | grind (splits := 20) [insertFrag, sumLen, Option.isSome]
theorem allEndLe_cat (k : Nat) (l m : List Frag) : allEndLe k (l ++ m) ↔ allEndLe k l ∧ allEndLe k m := by
  induction l <;> first | grind [allEndLe] | grind (splits := 20) [allEndLe, Option.isSome]
theorem allEndLe_mono (k j : Nat) (l : List Frag) (h : allEndLe k l) (hj : k ≤ j) : allEndLe j l := by
  induction l <;> first | grind [allEndLe] | grind (splits := 20) [allEndLe, Option.isSome]
theorem allEndLe_gp (bound : Nat) (l : List Frag) : allEndLe bound l ↔ ∀ x ∈ l, (x.off + x.len ≤ bound) := by
  induction l <;> first | grind [allEndLe] | grind (splits := 20) [allEndLe, Option.isSome]
theorem hasOverlap_gx (off len : Nat) (l : List Frag) : hasOverlap off len l = true ↔ ∃ x ∈ l, ((off < x.off + x.len && x.off < off + len)) := by
  induction l <;> first | grind [hasOverlap] | grind (splits := 20) [hasOverlap, Option.isSome]
theorem sumLen_app_add  (l m : List Frag) : sumLen  (l ++ m) = sumLen  l + sumLen  m := by
  induction l <;> first | grind [sumLen] | grind (splits := 20) [sumLen, Option.isSome]
theorem hasOverlap_app_or (off len : Nat) (l m : List Frag) : hasOverlap off len (l ++ m) = (hasOverlap off len l || hasOverlap off len m) := by
  induction l <;> first | grind [hasOverlap] | grind (splits := 20) [hasOverlap, Option.isSome]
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
theorem sumLen_ml_hh  (l : List Frag) (e : Frag) (h : e ∈ l) : sumLen  [e] ≤ sumLen  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumLen]; omega
                    · have := ih g; simp only [sumLen] at *; omega
grind_pattern sumLen_ml_hh => sumLen  l, e ∈ l
theorem insertFrag_ip_hh (nf0 : Frag) (l : List Frag) : (insertFrag nf0 l).Perm (nf0 :: l) := by
  induction l with
  | nil => simp [insertFrag]
  | cons a0 t ih => simp only [insertFrag]; split <;> first | exact List.Perm.refl _ | exact (ih.cons a0).trans (List.Perm.swap _ _ _)
theorem insertFrag_im_hh (nf0 : Frag) (l : List Frag) (x : Frag) : x ∈ insertFrag nf0 l ↔ x = nf0 ∨ x ∈ l := by
  rw [(insertFrag_ip_hh nf0 l).mem_iff, List.mem_cons]
grind_pattern insertFrag_im_hh => x ∈ insertFrag nf0 l
theorem insertFrag_il_hh (nf0 : Frag) (l : List Frag) : (insertFrag nf0 l).length = l.length + 1 := by
  rw [(insertFrag_ip_hh nf0 l).length_eq, List.length_cons]
grind_pattern insertFrag_il_hh => (insertFrag nf0 l).length
theorem sumLen_insertFrag_is_hh  (nf0 : Frag) (l : List Frag) : sumLen  (insertFrag nf0 l) = sumLen  l + sumLen  [nf0] := by
  induction l with
  | nil => simp [insertFrag, sumLen]
  | cons a0 t ih => simp only [insertFrag]; split <;> simp only [sumLen] at * <;> omega
grind_pattern sumLen_insertFrag_is_hh => sumLen  (insertFrag nf0 l)
--auto
theorem ct (fs : List Frag) : ∀ c t, contiguousFrom c t fs = true → c + sumLen fs = t ∧ ∀ b, c ≤ b → b < t → ∃ f ∈ fs, byteInFrag b f := by
  induction fs with
  | nil => intro c t h; simp [contiguousFrom] at h; subst h; exact ⟨rfl, fun b h1 h2 => by omega⟩
  | cons a u ih =>
    intro c t h; simp only [contiguousFrom, Bool.and_eq_true, beq_iff_eq] at h; have i := ih _ _ h.2
    refine ⟨by simp only [sumLen]; omega, fun b h1 h2 => ?_⟩
    by_cases g : b < a.off + a.len
    · exact ⟨a, by simp, by unfold byteInFrag; omega⟩
    · obtain ⟨f, q1, q2⟩ := i.2 b (by omega) h2; exact ⟨f, by simp [q1], q2⟩
theorem da (fs : List Frag) : ∀ c, allDisjointAfter c fs → ∀ f ∈ fs, c ≤ f.off := by
  induction fs with
  | nil => simp
  | cons a u ih => intro c h f hf; simp only [allDisjointAfter] at h; rcases List.mem_cons.1 hf with g | g
                   · subst g; exact h.1
                   · have := ih _ h.2.2 f g; omega
theorem uq (fs : List Frag) (b : Nat) (f g : Frag) (hf : byteInFrag b f) (hg : byteInFrag b g) : ∀ c, allDisjointAfter c fs → f ∈ fs → g ∈ fs → f = g := by
  unfold byteInFrag at *
  induction fs with
  | nil => intro c _ h; simp at h
  | cons a u ih => intro c h h1 h2; simp only [allDisjointAfter] at h; have q := da _ _ h.2.2; rcases List.mem_cons.1 h1 with k | k <;> rcases List.mem_cons.1 h2 with j | j
                   · rw [k, j]
                   · subst k; have := q g j; omega
                   · subst j; have := q f k; omega
                   · exact ih _ h.2.2 k j
theorem ae (B : Nat) (fs : List Frag) : allEndLe B fs ↔ ∀ f ∈ fs, f.off + f.len ≤ B := by
  induction fs with
  | nil => simp [allEndLe]
  | cons a u ih => simp [allEndLe, ih]
theorem im (n : Frag) (fs : List Frag) (f : Frag) (h : f ∈ insertFrag n fs) : f = n ∨ f ∈ fs := by
  induction fs with
  | nil => simp [insertFrag] at h; exact Or.inl h
  | cons a u ih => simp only [insertFrag] at h; split at h
                   · exact List.mem_cons.1 h
                   · rcases List.mem_cons.1 h with g | g
                     · simp [g]
                     · rcases ih g with q | q <;> simp [q]
theorem is (n : Frag) (fs : List Frag) : sumLen (insertFrag n fs) = n.len + sumLen fs := by
  induction fs with
  | nil => simp [insertFrag, sumLen]
  | cons a u ih => simp only [insertFrag]; split <;> simp only [sumLen, ih]; omega
theorem ia (n : Frag) (hn : 1 ≤ n.len) (fs : List Frag) : ∀ c, allDisjointAfter c fs → c ≤ n.off → hasOverlap n.off n.len fs = false → allDisjointAfter c (insertFrag n fs) := by
  induction fs with
  | nil => intro c _ hc _; simp [insertFrag, allDisjointAfter]; omega
  | cons a u ih =>
    intro c h hc ho; simp only [hasOverlap, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at ho; simp only [allDisjointAfter] at h
    simp only [insertFrag]; split
    · simp only [allDisjointAfter]; exact ⟨hc, hn, by omega, h.2.1, h.2.2⟩
    · simp only [allDisjointAfter]; exact ⟨h.1, h.2.1, ih _ h.2.2 (by omega) ho.2⟩
theorem sl (B : Nat) (fs : List Frag) : ∀ c, allDisjointAfter c fs → allEndLe B fs → c ≤ B → c + sumLen fs ≤ B := by
  induction fs with
  | nil => intro c _ _ h; exact h
  | cons a u ih => intro c h e _; simp only [allDisjointAfter] at h; simp only [allEndLe] at e; have := ih _ h.2.2 e.2 e.1; simp only [sumLen]; omega
theorem gg (T M : Nat) (o n : Nat) (fs : List Frag) (h1 : allDisjointAfter 0 fs) (h2 : hasOverlap o n fs = false) (h3 : ∀ f ∈ fs, f.off + f.len ≤ T) (h4 : o + n ≤ T) (h5 : 1 ≤ n) (h6 : T ≤ M) : T ≤ M ∧ allEndLe T (insertFrag { off := o, len := n } fs) ∧ sumLen fs + n ≤ T := by
  have e : allEndLe T (insertFrag { off := o, len := n } fs) := by
    rw [ae]; intro f hf; rcases im _ _ _ hf with g | g
    · subst g; exact h4
    · exact h3 f g
  have q := sl T _ 0 (ia { off := o, len := n } h5 fs 0 h1 (Nat.zero_le _) h2) e (Nat.zero_le _); rw [is] at q; simp only at q; exact ⟨h6, e, by omega⟩
theorem ina (ops : List FragOp) : ∀ s : FragQState, s.active = false → (runFragQ s ops).frags = s.frags ∧ (runFragQ s ops).bytesStored = s.bytesStored ∧ (runFragQ s ops).accepted = s.accepted := by
  induction ops with
  | nil => intro s _; exact ⟨rfl, rfl, rfl⟩
  | cons o t ih => intro s h; have e : stepFragQ s o = { s with stateRejects := s.stateRejects + 1 } := by cases o <;> simp [stepFragQ, h]
                   simp only [runFragQ, e]; exact ih _ h
--nohint ct
--nohint da
--nohint uq
--nohint ae
--nohint im
--nohint is
--nohint ia
--nohint sl
--nohint gg
--nohint ina

set_option maxHeartbeats 0 in
theorem step_ok (s : FragQState) (op : FragOp) (h : ValidFragQ s) : ValidFragQ (stepFragQ s op) := by
  simp only [ValidFragQ] at h
  cases op <;> (try simp only [stepFragQ]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidFragQ]); (repeat' apply And.intro)))
  · omega
  · omega
  · rename_i a _ d b c; simp at a; exact ia _ (by simp only; omega) _ 0 h.2.2.1 (Nat.zero_le _) (by simpa using b)
  · grind [sortedDisjoint, allEndLe, hasOverlap, insertFrag, insertFrag_ins_len, insertFrag_ins, allEndLe_cat, allEndLe_mono, allEndLe_gp, hasOverlap_gx, hasOverlap_app_or]
  · rename_i a _ d b c; intro _
    simp at a
    rw [h.2.2.2.2.2.1]; exact gg _ _ _ _ _ h.2.2.1 (by simpa using b) (by simp_all) (Nat.le_refl _) (by omega) a.2
  · grind [sumLen, sortedDisjoint, hasOverlap, insertFrag, sumLen_append, insertFrag_ins_len, insertFrag_ins, sumLen_insertFrag, hasOverlap_gx, sumLen_app_add, hasOverlap_app_or]
  · grind [sortedDisjoint, hasOverlap, insertFrag, insertFrag_ins_len, insertFrag_ins, hasOverlap_gx, hasOverlap_app_or]
  · grind [sortedDisjoint, hasOverlap, insertFrag, insertFrag_ins_len, insertFrag_ins, hasOverlap_gx, hasOverlap_app_or]
  · omega
  · omega
  · rename_i a _ d b c; simp at a; exact ia _ (by simp only; omega) _ 0 h.2.2.1 (Nat.zero_le _) (by simpa using b)
  · grind [sortedDisjoint, allEndLe, hasOverlap, insertFrag, insertFrag_ins_len, insertFrag_ins, allEndLe_cat, allEndLe_mono, allEndLe_gp, hasOverlap_gx, hasOverlap_app_or]
  · rename_i a _ d b c; intro z
    have l : s.hasLast = true := by cases g : s.hasLast <;> simp_all
    have v := h.2.2.2.2.1 l; simp at a; simp [l] at *; rw [h.2.2.2.2.2.1]; exact gg _ _ _ _ _ h.2.2.1 (by simpa using b) ((ae _ _).1 v.2.1) (by omega) (by omega) v.1
  · grind [sumLen, sortedDisjoint, hasOverlap, insertFrag, sumLen_append, insertFrag_ins_len, insertFrag_ins, sumLen_insertFrag, hasOverlap_gx, sumLen_app_add, hasOverlap_app_or]
  · grind [sortedDisjoint, hasOverlap, insertFrag, insertFrag_ins_len, insertFrag_ins, hasOverlap_gx, hasOverlap_app_or]
  · grind [sortedDisjoint, hasOverlap, insertFrag, insertFrag_ins_len, insertFrag_ins, hasOverlap_gx, hasOverlap_app_or]
  · omega
  · omega
  · grind [allDisjointAfter, sortedDisjoint, contiguousFrom]
  · grind [sortedDisjoint, allEndLe, contiguousFrom, allEndLe_cat, allEndLe_mono, allEndLe_gp]
  · grind [sortedDisjoint, allEndLe, contiguousFrom, allEndLe_cat, allEndLe_mono, allEndLe_gp]
  · grind [sumLen, sortedDisjoint, contiguousFrom, sumLen_append, sumLen_app_add]
  · grind [sortedDisjoint, contiguousFrom]
  · grind [sortedDisjoint, contiguousFrom]
  · omega
  · omega
  · grind [allDisjointAfter, sortedDisjoint]
  · grind [sortedDisjoint, allEndLe, allEndLe_cat, allEndLe_mono, allEndLe_gp]
  · grind [sortedDisjoint, allEndLe, allEndLe_cat, allEndLe_mono, allEndLe_gp]
  · grind [sumLen, sortedDisjoint, sumLen_append, sumLen_app_add]
  · grind [sortedDisjoint]
  · grind [sortedDisjoint]
theorem run_ok (ops : List FragOp) : ∀ s, ValidFragQ s → ValidFragQ (runFragQ s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) : ValidFragQ (initFragQ cap) := by
  first | (simp [ValidFragQ, initFragQ, ipFragMaxCap, sumLen, allDisjointAfter, sortedDisjoint, allEndLe, hasOverlap, insertFrag, contiguousFrom, byteInFrag, sumLen_append, insertFrag_ins_len, insertFrag_ins, sumLen_insertFrag, allEndLe_cat, allEndLe_mono, allEndLe_gp, hasOverlap_gx, sumLen_app_add, hasOverlap_app_or]; done) | grind [ValidFragQ, initFragQ, ipFragMaxCap, sumLen, allDisjointAfter, sortedDisjoint, allEndLe, hasOverlap, insertFrag, contiguousFrom, byteInFrag, sumLen_append, insertFrag_ins_len, insertFrag_ins, sumLen_insertFrag, allEndLe_cat, allEndLe_mono, allEndLe_gp, hasOverlap_gx, sumLen_app_add, hasOverlap_app_or] | (simp [ValidFragQ, initFragQ, ipFragMaxCap, sumLen, allDisjointAfter, sortedDisjoint, allEndLe, hasOverlap, insertFrag, contiguousFrom, byteInFrag, sumLen_append, insertFrag_ins_len, insertFrag_ins, sumLen_insertFrag, allEndLe_cat, allEndLe_mono, allEndLe_gp, hasOverlap_gx, sumLen_app_add, hasOverlap_app_or]; omega)
theorem reach_ok (cap : Nat) (ops : List FragOp) : ValidFragQ (runFragQ (initFragQ cap) ops) := run_ok ops _ (init_ok cap)
grind_pattern reach_ok => runFragQ (initFragQ cap) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidFragQ, initFragQ, ipFragMaxCap, sumLen, allDisjointAfter, sortedDisjoint, allEndLe, hasOverlap, insertFrag, contiguousFrom, byteInFrag, sumLen_append, insertFrag_ins_len, insertFrag_ins, sumLen_insertFrag, allEndLe_cat, allEndLe_mono, allEndLe_gp, hasOverlap_gx, sumLen_app_add, hasOverlap_app_or]; done) | grind [ValidFragQ, initFragQ, ipFragMaxCap, sumLen, allDisjointAfter, sortedDisjoint, allEndLe, hasOverlap, insertFrag, contiguousFrom, byteInFrag, sumLen_append, insertFrag_ins_len, insertFrag_ins, sumLen_insertFrag, allEndLe_cat, allEndLe_mono, allEndLe_gp, hasOverlap_gx, sumLen_app_add, hasOverlap_app_or] | (simp [ValidFragQ, initFragQ, ipFragMaxCap, sumLen, allDisjointAfter, sortedDisjoint, allEndLe, hasOverlap, insertFrag, contiguousFrom, byteInFrag, sumLen_append, insertFrag_ins_len, insertFrag_ins, sumLen_insertFrag, allEndLe_cat, allEndLe_mono, allEndLe_gp, hasOverlap_gx, sumLen_app_add, hasOverlap_app_or]; omega))
  · grind [ValidFragQ, stepFragQ, ipFragMaxCap, sumLen, allDisjointAfter, sortedDisjoint, allEndLe, hasOverlap, insertFrag, contiguousFrom, byteInFrag, sumLen_append, insertFrag_ins_len, insertFrag_ins, sumLen_insertFrag, allEndLe_cat, allEndLe_mono, allEndLe_gp, hasOverlap_gx, sumLen_app_add, hasOverlap_app_or]
  · grind [ValidFragQ, stepFragQ, ipFragMaxCap, sumLen, allDisjointAfter, sortedDisjoint, allEndLe, hasOverlap, insertFrag, contiguousFrom, byteInFrag, sumLen_append, insertFrag_ins_len, insertFrag_ins, sumLen_insertFrag, allEndLe_cat, allEndLe_mono, allEndLe_gp, hasOverlap_gx, sumLen_app_add, hasOverlap_app_or]
  · grind [ValidFragQ, stepFragQ, ipFragMaxCap, sumLen, allDisjointAfter, sortedDisjoint, allEndLe, hasOverlap, insertFrag, contiguousFrom, byteInFrag, sumLen_append, insertFrag_ins_len, insertFrag_ins, sumLen_insertFrag, allEndLe_cat, allEndLe_mono, allEndLe_gp, hasOverlap_gx, sumLen_app_add, hasOverlap_app_or]
  · have q := (ct _ _ _ ‹contiguousFrom _ _ _ = true›).1; omega
  · exact (ct _ _ _ ‹contiguousFrom _ _ _ = true›).2 _ (Nat.zero_le _) (by assumption)
  · exact uq _ _ _ _ ‹byteInFrag _ _› (by assumption) 0 (by assumption) (by assumption) (by assumption)
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | (simp_all [runFragQ]; done)
       | cons op t ih =>
         simp only [runFragQ] at *
         apply ih <;> (cases op <;> (try simp only [stepFragQ]) <;> (repeat' split) <;> first | assumption | omega | (simp_all; done) | grind [ValidFragQ, Option.isSome, ipFragMaxCap, sumLen, allDisjointAfter, sortedDisjoint, allEndLe, hasOverlap, insertFrag, contiguousFrom, byteInFrag, sumLen_append, insertFrag_ins_len, insertFrag_ins, sumLen_insertFrag, allEndLe_cat, allEndLe_mono, allEndLe_gp, hasOverlap_gx, sumLen_app_add, hasOverlap_app_or]))
  · rw [(ina _ _ (by assumption)).1]; have v := ‹ValidFragQ _›; exact (v.2.2.2.2.2.2.1 (by assumption)).1
  · rw [(ina _ _ (by assumption)).2.1]; have v := ‹ValidFragQ _›; exact (v.2.2.2.2.2.2.1 (by assumption)).2
  · exact (ina _ _ (by assumption)).2.2
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFragQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [ipFragMaxCap, sumLen, allDisjointAfter, sortedDisjoint, allEndLe, hasOverlap, insertFrag, contiguousFrom, byteInFrag, sumLen_append, insertFrag_ins_len, insertFrag_ins, sumLen_insertFrag, allEndLe_cat, allEndLe_mono, allEndLe_gp, hasOverlap_gx, sumLen_app_add, hasOverlap_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFragQ]) <;> (repeat' split) <;> first | rfl | grind [ipFragMaxCap, sumLen, allDisjointAfter, sortedDisjoint, allEndLe, hasOverlap, insertFrag, contiguousFrom, byteInFrag, sumLen_append, insertFrag_ins_len, insertFrag_ins, sumLen_insertFrag, allEndLe_cat, allEndLe_mono, allEndLe_gp, hasOverlap_gx, sumLen_app_add, hasOverlap_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFragQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [ipFragMaxCap, sumLen, allDisjointAfter, sortedDisjoint, allEndLe, hasOverlap, insertFrag, contiguousFrom, byteInFrag, sumLen_append, insertFrag_ins_len, insertFrag_ins, sumLen_insertFrag, allEndLe_cat, allEndLe_mono, allEndLe_gp, hasOverlap_gx, sumLen_app_add, hasOverlap_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFragQ]) <;> (repeat' split) <;> first | rfl | grind [ipFragMaxCap, sumLen, allDisjointAfter, sortedDisjoint, allEndLe, hasOverlap, insertFrag, contiguousFrom, byteInFrag, sumLen_append, insertFrag_ins_len, insertFrag_ins, sumLen_insertFrag, allEndLe_cat, allEndLe_mono, allEndLe_gp, hasOverlap_gx, sumLen_app_add, hasOverlap_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFragQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [ipFragMaxCap, sumLen, allDisjointAfter, sortedDisjoint, allEndLe, hasOverlap, insertFrag, contiguousFrom, byteInFrag, sumLen_append, insertFrag_ins_len, insertFrag_ins, sumLen_insertFrag, allEndLe_cat, allEndLe_mono, allEndLe_gp, hasOverlap_gx, sumLen_app_add, hasOverlap_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFragQ]) <;> (repeat' split) <;> first | rfl | grind [ipFragMaxCap, sumLen, allDisjointAfter, sortedDisjoint, allEndLe, hasOverlap, insertFrag, contiguousFrom, byteInFrag, sumLen_append, insertFrag_ins_len, insertFrag_ins, sumLen_insertFrag, allEndLe_cat, allEndLe_mono, allEndLe_gp, hasOverlap_gx, sumLen_app_add, hasOverlap_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFragQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [ipFragMaxCap, sumLen, allDisjointAfter, sortedDisjoint, allEndLe, hasOverlap, insertFrag, contiguousFrom, byteInFrag, sumLen_append, insertFrag_ins_len, insertFrag_ins, sumLen_insertFrag, allEndLe_cat, allEndLe_mono, allEndLe_gp, hasOverlap_gx, sumLen_app_add, hasOverlap_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFragQ]) <;> (repeat' split) <;> first | rfl | grind [ipFragMaxCap, sumLen, allDisjointAfter, sortedDisjoint, allEndLe, hasOverlap, insertFrag, contiguousFrom, byteInFrag, sumLen_append, insertFrag_ins_len, insertFrag_ins, sumLen_insertFrag, allEndLe_cat, allEndLe_mono, allEndLe_gp, hasOverlap_gx, sumLen_app_add, hasOverlap_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFragQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [ipFragMaxCap, sumLen, allDisjointAfter, sortedDisjoint, allEndLe, hasOverlap, insertFrag, contiguousFrom, byteInFrag, sumLen_append, insertFrag_ins_len, insertFrag_ins, sumLen_insertFrag, allEndLe_cat, allEndLe_mono, allEndLe_gp, hasOverlap_gx, sumLen_app_add, hasOverlap_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFragQ]) <;> (repeat' split) <;> first | rfl | grind [ipFragMaxCap, sumLen, allDisjointAfter, sortedDisjoint, allEndLe, hasOverlap, insertFrag, contiguousFrom, byteInFrag, sumLen_append, insertFrag_ins_len, insertFrag_ins, sumLen_insertFrag, allEndLe_cat, allEndLe_mono, allEndLe_gp, hasOverlap_gx, sumLen_app_add, hasOverlap_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFragQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [ipFragMaxCap, sumLen, allDisjointAfter, sortedDisjoint, allEndLe, hasOverlap, insertFrag, contiguousFrom, byteInFrag, sumLen_append, insertFrag_ins_len, insertFrag_ins, sumLen_insertFrag, allEndLe_cat, allEndLe_mono, allEndLe_gp, hasOverlap_gx, sumLen_app_add, hasOverlap_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFragQ]) <;> (repeat' split) <;> first | rfl | grind [ipFragMaxCap, sumLen, allDisjointAfter, sortedDisjoint, allEndLe, hasOverlap, insertFrag, contiguousFrom, byteInFrag, sumLen_append, insertFrag_ins_len, insertFrag_ins, sumLen_insertFrag, allEndLe_cat, allEndLe_mono, allEndLe_gp, hasOverlap_gx, sumLen_app_add, hasOverlap_app_or]))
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
