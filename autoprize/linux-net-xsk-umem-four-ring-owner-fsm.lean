/-
  AutoPrize (autoprize.org), problem linux-net-xsk-umem-four-ring-owner-fsm
  Accepted 2026-12-31, proof id 60846, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasNat_iff (k : Nat) (l : List Nat) : hasNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_f (k : Nat) (l : List Nat) (h : hasNat k l = false) : k ∉ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_app (k : Nat) (l m : List Nat) : hasNat k (l ++ m) = (hasNat k l || hasNat k m) := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem removeFirst_hasNat_len (k : Nat) (l : List Nat) (h : hasNat k l = true) : (removeFirst k l).length + 1 = l.length := by
  induction l <;> first | grind [hasNat, removeFirst] | grind (splits := 20) [hasNat, removeFirst, Option.isSome]
theorem removeFirst_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeFirst k l) : x ∈ l := by
  induction l <;> first | grind [removeFirst] | grind (splits := 20) [removeFirst, Option.isSome]
theorem removeFirst_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removeFirst k l).length + 1 = l.length := by
  induction l <;> first | grind [removeFirst] | grind (splits := 20) [removeFirst, Option.isSome]
theorem removeFirst_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removeFirst k l = l := by
  induction l <;> first | grind [removeFirst] | grind (splits := 20) [removeFirst, Option.isSome]
theorem removeFirst_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removeFirst k l := by
  induction l <;> first | grind [removeFirst] | grind (splits := 20) [removeFirst, Option.isSome]
theorem noDupNat_removeFirst (k : Nat) (l : List Nat) (h : noDupNat l) : noDupNat (removeFirst k l) := by
  induction l <;> first | grind [removeFirst, noDupNat, removeFirst_mem, hasNat_iff] | grind (splits := 20) [removeFirst, noDupNat, removeFirst_mem, hasNat_iff, Option.isSome]
theorem removeFirst_not (k : Nat) (l : List Nat) (h : noDupNat l) : k ∉ removeFirst k l := by
  induction l <;> first | grind [removeFirst, noDupNat, removeFirst_mem, hasNat_iff] | grind (splits := 20) [removeFirst, noDupNat, removeFirst_mem, hasNat_iff, Option.isSome]
theorem noDupNat_cat (l m : List Nat) : noDupNat (l ++ m) ↔ noDupNat l ∧ noDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDupNat, hasNat_iff] | grind (splits := 20) [noDupNat, hasNat_iff, Option.isSome]
theorem allLt_cat (k : Nat) (l m : List Nat) : allLt k (l ++ m) ↔ allLt k l ∧ allLt k m := by
  induction l <;> first | grind [allLt] | grind (splits := 20) [allLt, Option.isSome]
theorem allLt_removeFirst_p (k : Nat) (q : Nat) (l : List Nat) (h : allLt k l) : allLt k (removeFirst q l) := by
  induction l <;> first | grind [allLt, removeFirst] | grind (splits := 20) [allLt, removeFirst, Option.isSome]
theorem allLt_mono (k j : Nat) (l : List Nat) (h : allLt k l) (hj : k ≤ j) : allLt j l := by
  induction l <;> first | grind [allLt] | grind (splits := 20) [allLt, Option.isSome]
theorem allLt_lt (k : Nat) (l : List Nat) (e : Nat) (h : allLt k l) (hm : e ∈ l) : e < k := by
  induction l <;> first | grind [allLt] | grind (splits := 20) [allLt, Option.isSome]
theorem allLt_gp (bound : Nat) (l : List Nat) : allLt bound l ↔ ∀ x ∈ l, (x < bound) := by
  induction l <;> first | grind [allLt] | grind (splits := 20) [allLt, Option.isSome]
theorem hasNat_mt (k : Nat) (l : List Nat) : hasNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem removeFirst_sub (k x : Nat) (l : List Nat) (h : x ∈ removeFirst k l) : x ∈ l := by
  induction l <;> first | grind [removeFirst] | grind (splits := 20) [removeFirst, Option.isSome]
theorem removeFirst_noDupNat_hr (k : Nat) (l : List Nat) (h : noDupNat l) : noDupNat (removeFirst k l) := by
  induction l <;> first | grind [removeFirst, noDupNat, hasNat_mt, removeFirst_sub] | grind (splits := 20) [removeFirst, noDupNat, hasNat_mt, removeFirst_sub, Option.isSome]
theorem hasNat_app_or (x : Nat) (l m : List Nat) : hasNat x (l ++ m) = (hasNat x l || hasNat x m) := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem countNat_app_add (x : Nat) (l m : List Nat) : countNat x (l ++ m) = countNat x l + countNat x m := by
  induction l <;> first | grind [countNat] | grind (splits := 20) [countNat, Option.isSome]
theorem removeFirst_hasNat_z (k : Nat) (l : List Nat) (h : hasNat k l = false) : removeFirst k l = l := by
  induction l <;> first | grind [removeFirst, hasNat] | grind (splits := 20) [removeFirst, hasNat, Option.isSome]
theorem removeFirst_hasNat_r (k x : Nat) (l : List Nat) (h : hasNat x l = false) : hasNat x (removeFirst k l) = false := by
  induction l <;> first | grind [removeFirst, hasNat] | grind (splits := 20) [removeFirst, hasNat, Option.isSome]
theorem noDupNat_removeFirst_u (k : Nat) (l : List Nat) (h : noDupNat l) : noDupNat (removeFirst k l) := by
  induction l <;> first | grind [noDupNat, removeFirst, removeFirst_hasNat_r] | grind (splits := 20) [noDupNat, removeFirst, removeFirst_hasNat_r, Option.isSome]
theorem removeFirst_hasNat_l (k : Nat) (l : List Nat) (h : noDupNat l) (h2 : hasNat k l = true) : (removeFirst k l).length + 1 = l.length := by
  induction l <;> first | grind [noDupNat, removeFirst, hasNat, removeFirst_hasNat_z] | grind (splits := 20) [noDupNat, removeFirst, hasNat, removeFirst_hasNat_z, Option.isSome]
theorem hasNat_m_hh (k : Nat) (l : List Nat) : hasNat k l = false ↔ k ∉ l := by
  induction l with
  | nil => simp [hasNat]
  | cons a0 t ih => simp only [hasNat]; first | grind | (split <;> grind)
theorem noDupNat_n_hh (l : List Nat) : (noDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons a0 t ih => first | (simp only [noDupNat, List.nodup_cons, ih, hasNat_m_hh]; done) | grind [noDupNat, List.nodup_cons, hasNat_m_hh]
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
theorem countNat_removeFirst_lx_hh (x1 : Nat) (x0 : Nat) (l : List Nat) : countNat x1 (removeFirst x0 l) ≤ countNat x1 l := by
  induction l with
  | nil => simp [removeFirst, countNat]
  | cons a0 t ih => simp only [removeFirst, countNat]; (repeat' split) <;> simp_all [countNat] <;> omega
grind_pattern countNat_removeFirst_lx_hh => countNat x1 (removeFirst x0 l)
--auto
theorem ca (f : Nat) (l k : List Nat) : countNat f (l ++ k) = countNat f l + countNat f k := by
  induction l with
  | nil => simp [countNat]
  | cons a t ih => simp only [List.cons_append, countNat, ih]; omega
theorem hc (x : Nat) (l : List Nat) : hasNat x l = false ↔ countNat x l = 0 := by
  induction l with
  | nil => simp [hasNat, countNat]
  | cons a t ih => simp only [hasNat, countNat]; split
                   · simp
                   · rw [ih]; omega
theorem rf (x : Nat) (l : List Nat) (h : hasNat x l = true) : (∀ f, countNat f (removeFirst x l) + countNat f [x] = countNat f l) ∧ (removeFirst x l).length + 1 = l.length := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [hasNat] at h; simp only [removeFirst]; split at h
                   · rename_i z; rw [if_pos z]; simp only [beq_iff_eq] at z; subst z
                     exact ⟨fun f => (by simp only [countNat]; omega), rfl⟩
                   · rename_i z; rw [if_neg z]; obtain ⟨a1, a2⟩ := ih h
                     exact ⟨fun f => (by have := a1 f; simp only [countNat] at this ⊢; omega), by simp only [List.length_cons]; omega⟩
theorem nd (l : List Nat) : noDupNat l ↔ ∀ f, countNat f l ≤ 1 := by
  induction l with
  | nil => simp [noDupNat, countNat]
  | cons a t ih => simp only [noDupNat, ih, hc, countNat]; constructor
                   · intro h f; have := h.2 f; split
                     · rename_i z; simp only [beq_iff_eq] at z; subst z; omega
                     · omega
                   · intro h; refine ⟨?_, fun f => by have := h f; omega⟩
                     have := h a; rw [if_pos (by simp)] at this; omega
theorem al (n : Nat) (l : List Nat) : allLt n l ↔ ∀ f, countNat f l ≠ 0 → f < n := by
  induction l with
  | nil => simp [allLt, countNat]
  | cons a t ih => simp only [allLt, ih, countNat]; constructor
                   · intro h f k; by_cases z : a = f
                     · rw [← z]; exact h.1
                     · rw [if_neg (by simpa using z)] at k; exact h.2 f (by omega)
                   · intro h; exact ⟨h a (by rw [if_pos (by simp)]; omega), fun f k => h f (by omega)⟩
theorem pu (r : XskRing) (a : Nat) (h : ValidRing r) (c : ringCanProduce r = true) : ValidRing (ringPush r a) := by
  obtain ⟨h1, h2, h3, h4⟩ := h; have c := of_decide_eq_true c
  have e : ringUsed (ringPush r a) = ringUsed r + 1 := by
    simp only [ringUsed, ringPush, UInt32.toNat_sub, UInt32.toNat_add, MAX_XSK_RING] at *
    have := r.prod.toNat_lt; have := r.cons.toNat_lt; have : (1 : UInt32).toNat = 1 := rfl; omega
  exact ⟨h1, h2, by rw [e, h3]; simp [ringPush], by simp only [ringPush, List.length_append, List.length_cons, List.length_nil]; omega⟩
theorem po (r : XskRing) (a : Nat) (r' : XskRing) (h : ValidRing r) (e : ringPop r = some (a, r')) : ValidRing r' := by
  obtain ⟨h1, h2, h3, h4⟩ := h; simp only [ringPop] at e; split at e
  · cases e
  · rename_i x t c; cases e; rw [c] at h3 h4; simp only [List.length_cons] at h3 h4
    have e : ringUsed { r with cons := r.cons + 1, descs := t } + 1 = ringUsed r := by
      simp only [ringUsed, UInt32.toNat_sub, UInt32.toNat_add, MAX_XSK_RING] at *
      have := r.prod.toNat_lt; have := r.cons.toNat_lt; have : (1 : UInt32).toNat = 1 := rfl; omega
    exact ⟨h1, h2, by show _ = t.length; omega, by show t.length ≤ r.size; omega⟩
theorem pd (r : XskRing) (a : Nat) (r' : XskRing) (e : ringPop r = some (a, r')) : r.descs = a :: r'.descs := by
  simp only [ringPop] at e; split at e
  · cases e
  · rename_i x t c; cases e; exact c
def T (s : XskState) : Nat := s.userFree.length + s.fill.descs.length + s.rx.descs.length + s.tx.descs.length + s.comp.descs.length
theorem c1 (f a : Nat) (l : List Nat) : countNat f (a :: l) = countNat f [a] + countNat f l := ca f [a] l
theorem tt (s : XskState) (o : XskOp) : (∀ f, ownerCount f (stepXsk s o) = ownerCount f s) ∧ T (stepXsk s o) = T s ∧ (stepXsk s o).numFrames = s.numFrames := by
  cases o <;> simp only [stepXsk] <;> repeat' split
  all_goals first
    | exact ⟨fun _ => rfl, rfl, rfl⟩
    | (rename_i z; rw [Bool.and_eq_true] at z; obtain ⟨a1, a2⟩ := rf _ _ z.1
       refine ⟨fun f => ?_, ?_, rfl⟩
       · have := a1 f; simp only [ownerCount, ringPush, ca]; omega
       · simp only [T, ringPush, List.length_append, List.length_cons, List.length_nil]; omega)
    | (rename_i e; have d := pd _ _ _ e
       refine ⟨fun f => ?_, ?_, rfl⟩
       · have k := congrArg (countNat f) d; rw [c1] at k; simp only [ownerCount, ringPush, ca]; omega
       · have k := congrArg List.length d; simp only [List.length_cons] at k; simp only [T, ringPush, List.length_append, List.length_cons, List.length_nil]; omega)
theorem oc (f : Nat) (s : XskState) : countNat f (allFrames s) = ownerCount f s := by simp only [allFrames, ownerCount, ca]
theorem ol (s : XskState) : (allFrames s).length = T s := by simp only [allFrames, T, List.length_append]
theorem step_ok (s : XskState) (o : XskOp) (h : ValidXsk s) : ValidXsk (stepXsk s o) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h; obtain ⟨t1, t2, t3⟩ := tt s o
  have R : ValidRing (stepXsk s o).fill ∧ ValidRing (stepXsk s o).rx ∧ ValidRing (stepXsk s o).tx ∧ ValidRing (stepXsk s o).comp := by
    cases o <;> simp only [stepXsk]
    · split
      · rename_i z; rw [Bool.and_eq_true] at z; exact ⟨pu _ _ h1 z.2, h2, h3, h4⟩
      · exact ⟨h1, h2, h3, h4⟩
    · split
      · rename_i z; split
        · exact ⟨h1, h2, h3, h4⟩
        · rename_i e; exact ⟨po _ _ _ h1 e, pu _ _ h2 z, h3, h4⟩
      · exact ⟨h1, h2, h3, h4⟩
    · split
      · exact ⟨h1, h2, h3, h4⟩
      · rename_i e; exact ⟨h1, po _ _ _ h2 e, h3, h4⟩
    · split
      · rename_i z; rw [Bool.and_eq_true] at z; exact ⟨h1, h2, pu _ _ h3 z.2, h4⟩
      · exact ⟨h1, h2, h3, h4⟩
    · split
      · rename_i z; split
        · exact ⟨h1, h2, h3, h4⟩
        · rename_i e; exact ⟨h1, h2, po _ _ _ h3 e, pu _ _ h4 z⟩
      · exact ⟨h1, h2, h3, h4⟩
    · split
      · exact ⟨h1, h2, h3, h4⟩
      · rename_i e; exact ⟨h1, h2, h3, po _ _ _ h4 e⟩
  refine ⟨R.1, R.2.1, R.2.2.1, R.2.2.2, (nd _).2 (fun f => ?_), (al _ _).2 (fun f k => ?_), by rw [ol, t2, t3, ← ol, h7]⟩
  · rw [oc, t1, ← oc]; exact (nd _).1 h5 f
  · rw [oc, t1, ← oc] at k; rw [t3]; exact (al _ _).1 h6 f k
theorem mf (n k : Nat) : (∀ f, countNat f (mkFramesAux n k) = if k ≤ f ∧ f < k + n then 1 else 0) ∧ (mkFramesAux n k).length = n := by
  induction n generalizing k with
  | zero => exact ⟨fun f => (by rw [if_neg (by omega)]; rfl), rfl⟩
  | succ n ih => obtain ⟨a1, a2⟩ := ih (k + 1); refine ⟨fun f => ?_, congrArg (· + 1) a2⟩
                 simp only [mkFramesAux, countNat, a1, beq_iff_eq]; repeat' split
                 all_goals omega
theorem ic (n r : Nat) (i : UInt32) (f : Nat) : ownerCount f (initXsk n r i) = if f < n then 1 else 0 := by
  show countNat f (mkFramesAux n 0) + 0 + 0 + 0 + 0 = _; rw [(mf n 0).1]; simp
theorem ir (r : Nat) (i : UInt32) : ValidRing (initRing r i) := by
  refine ⟨Nat.le_max_left _ _, ?_, ?_, Nat.zero_le _⟩
  · simp only [initRing, MAX_XSK_RING]; omega
  · simp [ringUsed, initRing]
theorem ini (n r : Nat) (i : UInt32) : ValidXsk (initXsk n r i) := by
  refine ⟨ir r i, ir r i, ir r i, ir r i, (nd _).2 (fun f => ?_), (al _ _).2 (fun f k => ?_), ?_⟩
  · rw [oc, ic]; split <;> omega
  · rw [oc, ic] at k; split at k
    · assumption
    · exact absurd rfl k
  · rw [ol]; show (mkFramesAux n 0).length + 0 + 0 + 0 + 0 = n; rw [(mf n 0).2]; rfl
theorem rr (ops : List XskOp) (s : XskState) : (∀ f, ownerCount f (runXsk s ops) = ownerCount f s) ∧ (runXsk s ops).numFrames = s.numFrames := by
  induction ops generalizing s with
  | nil => exact ⟨fun _ => rfl, rfl⟩
  | cons o t ih => exact ⟨fun f => ((ih _).1 f).trans ((tt s o).1 f), (ih _).2.trans (tt s o).2.2⟩
--nohint ca
--nohint hc
--nohint rf
--nohint nd
--nohint al
--nohint pu
--nohint po
--nohint pd
--nohint T
--nohint c1
--nohint tt
--nohint oc
--nohint ol
--nohint mf
--nohint ic
--nohint ir
--nohint ini
--nohint rr



theorem run_ok (ops : List XskOp) : ∀ s, ValidXsk s → ValidXsk (runXsk s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i n r i ops; exact run_ok ops _ (ini n r i)
  · rename_i n r i ops f; rw [(rr ops _).1, ic]; split <;> omega
  · rename_i n r i ops f; rw [(rr ops _).1, (rr ops _).2, ic]; show f < n ↔ _; split <;> simp [*]
  · (simp_all [MAX_XSK_RING, hasNat, countNat, removeFirst, noDupNat, allLt, mkFramesAux, initRing, initXsk, ringUsed, ringCanProduce, ringPush, ringPop, stepXsk, runXsk, allFrames, ownerCount, ValidRing, ValidXsk, xskWitnessOps, hasNat_iff, hasNat_f, hasNat_app, removeFirst_hasNat_len, removeFirst_mem, removeFirst_len, removeFirst_len0, removeFirst_memne, noDupNat_removeFirst, removeFirst_not, noDupNat_cat, allLt_cat, allLt_removeFirst_p, allLt_mono, allLt_lt, allLt_gp, hasNat_mt, removeFirst_sub, removeFirst_noDupNat_hr, hasNat_app_or, countNat_app_add, removeFirst_hasNat_z, removeFirst_hasNat_r, noDupNat_removeFirst_u, removeFirst_hasNat_l]; done)
  · (simp_all [MAX_XSK_RING, hasNat, countNat, removeFirst, noDupNat, allLt, mkFramesAux, initRing, initXsk, ringUsed, ringCanProduce, ringPush, ringPop, stepXsk, runXsk, allFrames, ownerCount, ValidRing, ValidXsk, xskWitnessOps, hasNat_iff, hasNat_f, hasNat_app, removeFirst_hasNat_len, removeFirst_mem, removeFirst_len, removeFirst_len0, removeFirst_memne, noDupNat_removeFirst, removeFirst_not, noDupNat_cat, allLt_cat, allLt_removeFirst_p, allLt_mono, allLt_lt, allLt_gp, hasNat_mt, removeFirst_sub, removeFirst_noDupNat_hr, hasNat_app_or, countNat_app_add, removeFirst_hasNat_z, removeFirst_hasNat_r, noDupNat_removeFirst_u, removeFirst_hasNat_l]; done)
  · (simp_all [MAX_XSK_RING, hasNat, countNat, removeFirst, noDupNat, allLt, mkFramesAux, initRing, initXsk, ringUsed, ringCanProduce, ringPush, ringPop, stepXsk, runXsk, allFrames, ownerCount, ValidRing, ValidXsk, xskWitnessOps, hasNat_iff, hasNat_f, hasNat_app, removeFirst_hasNat_len, removeFirst_mem, removeFirst_len, removeFirst_len0, removeFirst_memne, noDupNat_removeFirst, removeFirst_not, noDupNat_cat, allLt_cat, allLt_removeFirst_p, allLt_mono, allLt_lt, allLt_gp, hasNat_mt, removeFirst_sub, removeFirst_noDupNat_hr, hasNat_app_or, countNat_app_add, removeFirst_hasNat_z, removeFirst_hasNat_r, noDupNat_removeFirst_u, removeFirst_hasNat_l]; done)
  · (simp_all [MAX_XSK_RING, hasNat, countNat, removeFirst, noDupNat, allLt, mkFramesAux, initRing, initXsk, ringUsed, ringCanProduce, ringPush, ringPop, stepXsk, runXsk, allFrames, ownerCount, ValidRing, ValidXsk, xskWitnessOps, hasNat_iff, hasNat_f, hasNat_app, removeFirst_hasNat_len, removeFirst_mem, removeFirst_len, removeFirst_len0, removeFirst_memne, noDupNat_removeFirst, removeFirst_not, noDupNat_cat, allLt_cat, allLt_removeFirst_p, allLt_mono, allLt_lt, allLt_gp, hasNat_mt, removeFirst_sub, removeFirst_noDupNat_hr, hasNat_app_or, countNat_app_add, removeFirst_hasNat_z, removeFirst_hasNat_r, noDupNat_removeFirst_u, removeFirst_hasNat_l]; done)
  · (with_reducible apply run_ok; first | (simp [ValidXsk, initXsk, MAX_XSK_RING, hasNat, countNat, removeFirst, noDupNat, allLt, mkFramesAux, initRing, ringUsed, ringCanProduce, ringPush, ringPop, allFrames, ownerCount, ValidRing, hasNat_iff, hasNat_f, hasNat_app, removeFirst_hasNat_len, removeFirst_mem, removeFirst_len, removeFirst_len0, removeFirst_memne, noDupNat_removeFirst, removeFirst_not, noDupNat_cat, allLt_cat, allLt_removeFirst_p, allLt_mono, allLt_lt, allLt_gp, hasNat_mt, removeFirst_sub, removeFirst_noDupNat_hr, hasNat_app_or, countNat_app_add, removeFirst_hasNat_z, removeFirst_hasNat_r, noDupNat_removeFirst_u, removeFirst_hasNat_l]; done) | grind [ValidXsk, initXsk, MAX_XSK_RING, hasNat, countNat, removeFirst, noDupNat, allLt, mkFramesAux, initRing, ringUsed, ringCanProduce, ringPush, ringPop, allFrames, ownerCount, ValidRing, hasNat_iff, hasNat_f, hasNat_app, removeFirst_hasNat_len, removeFirst_mem, removeFirst_len, removeFirst_len0, removeFirst_memne, noDupNat_removeFirst, removeFirst_not, noDupNat_cat, allLt_cat, allLt_removeFirst_p, allLt_mono, allLt_lt, allLt_gp, hasNat_mt, removeFirst_sub, removeFirst_noDupNat_hr, hasNat_app_or, countNat_app_add, removeFirst_hasNat_z, removeFirst_hasNat_r, noDupNat_removeFirst_u, removeFirst_hasNat_l] | (simp [ValidXsk, initXsk, MAX_XSK_RING, hasNat, countNat, removeFirst, noDupNat, allLt, mkFramesAux, initRing, ringUsed, ringCanProduce, ringPush, ringPop, allFrames, ownerCount, ValidRing, hasNat_iff, hasNat_f, hasNat_app, removeFirst_hasNat_len, removeFirst_mem, removeFirst_len, removeFirst_len0, removeFirst_memne, noDupNat_removeFirst, removeFirst_not, noDupNat_cat, allLt_cat, allLt_removeFirst_p, allLt_mono, allLt_lt, allLt_gp, hasNat_mt, removeFirst_sub, removeFirst_noDupNat_hr, hasNat_app_or, countNat_app_add, removeFirst_hasNat_z, removeFirst_hasNat_r, noDupNat_removeFirst_u, removeFirst_hasNat_l]; omega))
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
  · decide +kernel
  · decide +kernel
