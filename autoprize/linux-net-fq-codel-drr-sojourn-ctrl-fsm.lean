/-
  AutoPrize (autoprize.org), problem linux-net-fq-codel-drr-sojourn-ctrl-fsm
  Accepted 2026-12-31, proof id 60940, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findFlow_mem (k : Nat) (l : List FlowRec) (e : FlowRec) (h : findFlow k l = some e) : e ∈ l ∧ e.fid = k := by
  induction l <;> first | grind [findFlow] | grind (splits := 20) [findFlow, Option.isSome]
theorem findFlow_none (k : Nat) (l : List FlowRec) (h : findFlow k l = none) : ∀ e ∈ l, e.fid ≠ k := by
  induction l <;> first | grind [findFlow] | grind (splits := 20) [findFlow, Option.isSome]
theorem findFlow_isNone (k : Nat) (l : List FlowRec) (h : (findFlow k l).isSome = false) : findFlow k l = none := by
  induction l <;> first | grind [findFlow, Option.isSome] | grind (splits := 20) [findFlow, Option.isSome, Option.isSome]
theorem totalQlen_findFlow_le (k : Nat) (l : List FlowRec) (e : FlowRec) (h : findFlow k l = some e) : (e.qlen) ≤ totalQlen l := by
  induction l <;> first | grind [findFlow, totalQlen] | grind (splits := 20) [findFlow, totalQlen, Option.isSome]
theorem hasNat_iff (k : Nat) (l : List Nat) : hasNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_f (k : Nat) (l : List Nat) (h : hasNat k l = false) : k ∉ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_app (k : Nat) (l m : List Nat) : hasNat k (l ++ m) = (hasNat k l || hasNat k m) := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem totalQlen_append (l m : List FlowRec) : totalQlen (l ++ m) = totalQlen l + totalQlen m := by
  induction l <;> first | grind [totalQlen] | grind (splits := 20) [totalQlen, Option.isSome]
theorem noDupNat_cat (l m : List Nat) : noDupNat (l ++ m) ↔ noDupNat l ∧ noDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDupNat, hasNat_iff] | grind (splits := 20) [noDupNat, hasNat_iff, Option.isSome]
theorem allDeficitBounded_cat (k : Nat) (l m : List FlowRec) : allDeficitBounded k (l ++ m) ↔ allDeficitBounded k l ∧ allDeficitBounded k m := by
  induction l <;> first | grind [allDeficitBounded] | grind (splits := 20) [allDeficitBounded, Option.isSome]
theorem allDeficitBounded_mono (k j : Nat) (l : List FlowRec) (h : allDeficitBounded k l) (hj : k ≤ j) : allDeficitBounded j l := by
  induction l <;> first | grind [allDeficitBounded] | grind (splits := 20) [allDeficitBounded, Option.isSome]
theorem findFlow_gs (fid : Nat) (l : List FlowRec) (x : FlowRec) (h : findFlow fid l = some x) : x ∈ l ∧ (x.fid == fid) := by
  induction l <;> first | grind [findFlow] | grind (splits := 20) [findFlow, Option.isSome]
theorem findFlow_gn (fid : Nat) (l : List FlowRec) (h : findFlow fid l = none) : ∀ x ∈ l, ¬(x.fid == fid) := by
  induction l <;> first | grind [findFlow] | grind (splits := 20) [findFlow, Option.isSome]
theorem allDeficitBounded_gp (q : Nat) (l : List FlowRec) : allDeficitBounded q l ↔ ∀ x ∈ l, (x.deficit ≤ Int.ofNat q) := by
  induction l <;> first | grind [allDeficitBounded] | grind (splits := 20) [allDeficitBounded, Option.isSome]
theorem hasNat_mt (k : Nat) (l : List Nat) : hasNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_app_or (x : Nat) (l m : List Nat) : hasNat x (l ++ m) = (hasNat x l || hasNat x m) := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem totalQlen_app_add  (l m : List FlowRec) : totalQlen  (l ++ m) = totalQlen  l + totalQlen  m := by
  induction l <;> first | grind [totalQlen] | grind (splits := 20) [totalQlen, Option.isSome]
theorem hasNat_m_hh (k : Nat) (l : List Nat) : hasNat k l = false ↔ k ∉ l := by
  induction l with
  | nil => simp [hasNat]
  | cons a0 t ih => simp only [hasNat]; first | grind | (split <;> grind)
theorem noDupNat_n_hh (l : List Nat) : (noDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons a0 t ih => first | (simp only [noDupNat, List.nodup_cons, ih, hasNat_m_hh]; done) | grind [noDupNat, List.nodup_cons, hasNat_m_hh]
theorem totalQlen_findFlow_fle  (k0 : Nat) (l0 : List FlowRec) (e0 : FlowRec) (h : findFlow k0 l0 = some e0) : e0.qlen ≤ totalQlen l0 := by
  induction l0 with
  | nil => simp [findFlow] at h
  | cons a0 t0 ih =>
    simp only [findFlow] at h; split at h
    · cases h; simp only [totalQlen]; omega
    · have := ih h; simp only [totalQlen]; omega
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
theorem findFlow_pk_hh (fid0 : Nat) (l : List FlowRec) (e : FlowRec) (h : findFlow fid0 l = some e) : e ∈ l ∧ (e.fid == fid0) := by
  induction l generalizing e with
  | nil => simp [findFlow] at h
  | cons a0 t ih => first | grind [findFlow] | (simp only [findFlow] at h; (repeat' split at h) <;> grind)
grind_pattern findFlow_pk_hh => findFlow fid0 l, some e
theorem findFlow_pk (fid0 : Nat) (l : List FlowRec) (e : FlowRec) (h : findFlow fid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findFlow] at h
  | cons a0 t ih => first | grind [findFlow] | (simp only [findFlow] at h; (repeat' split at h) <;> grind)
theorem totalQlen_ml_hh  (l : List FlowRec) (e : FlowRec) (h : e ∈ l) : totalQlen  [e] ≤ totalQlen  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [totalQlen]; omega
                    · have := ih g; simp only [totalQlen] at *; omega
grind_pattern totalQlen_ml_hh => totalQlen  l, e ∈ l
--auto
def countNat (x : Nat) : List Nat → Nat
  | [] => 0 | y :: ys => (if y == x then 1 else 0) + countNat x ys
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
theorem nd (l : List Nat) : noDupNat l ↔ ∀ f, countNat f l ≤ 1 := by
  induction l with
  | nil => simp [noDupNat, countNat]
  | cons a t ih => simp only [noDupNat, ih, hc, countNat]; constructor
                   · intro h f; have := h.2 f; split
                     · rename_i z; simp only [beq_iff_eq] at z; subst z; omega
                     · omega
                   · intro h; refine ⟨?_, fun f => by have := h f; omega⟩
                     have := h a; rw [if_pos (by simp)] at this; omega
theorem dj (a b : List Nat) : disjointNat a b ↔ ∀ f, countNat f a = 0 ∨ countNat f b = 0 := by
  induction a with
  | nil => simp [disjointNat, countNat]
  | cons x t ih => simp only [disjointNat, ih, hc, countNat]; constructor
                   · intro h f; by_cases z : x = f
                     · rw [← z]; exact Or.inr h.1
                     · rw [if_neg (by simpa using z), Nat.zero_add]; exact h.2 f
                   · intro h; refine ⟨(h x).resolve_left (by rw [if_pos (by simp)]; omega), fun f => (h f).imp (fun e => by omega) id⟩
theorem c1 (f a : Nat) (l : List Nat) : countNat f (a :: l) = countNat f [a] + countNat f l := ca f [a] l
theorem iq (f n : Nat) : isqrtAux f n * isqrtAux f n ≤ n ∧ ∀ k, k ≤ f → k * k ≤ n → k ≤ isqrtAux f n := by
  induction f with
  | zero => exact ⟨Nat.zero_le _, fun k h _ => h⟩
  | succ f ih => simp only [isqrtAux]; split
                 · rename_i z; exact ⟨z, fun k h _ => h⟩
                 · rename_i z; refine ⟨ih.1, fun k h m => ?_⟩; rcases Nat.lt_or_ge f k with q | q
                   · have : k = f + 1 := by omega
                     subst this; exact absurd m z
                   · exact ih.2 k q m
theorem iu (n k : Nat) (h : k * k ≤ n) : k ≤ isqrt n := by
  refine (iq n n).2 k (Nat.le_trans ?_ h) h
  cases k with
  | zero => exact Nat.zero_le _
  | succ k => exact Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
theorem im (a b : Nat) (h : a ≤ b) : isqrt a ≤ isqrt b := iu _ _ (Nat.le_trans (iq a a).1 h)
theorem ie (k : Nat) : isqrt (k * k) = k := by
  refine Nat.le_antisymm (Nat.le_of_not_lt fun q => ?_) (iu _ _ (Nat.le_refl _))
  have a := (iq (k * k) (k * k)).1; have q : k + 1 ≤ isqrtAux (k * k) (k * k) := q; have c := Nat.le_trans (Nat.mul_le_mul q q) a
  simp only [Nat.add_mul, Nat.mul_add] at c; omega
theorem cl (now iv c1 c2 : Nat) (h : c1 ≤ c2) : codelControlLaw now iv c2 ≤ codelControlLaw now iv c1 :=
  Nat.add_le_add_left (Nat.div_le_div_left (im _ _ (by omega)) (iu _ 1 (by omega))) _
theorem vk (s : FqState) : ValidFqCodel s ↔ 1 ≤ s.quantum ∧ (∀ f, countNat f s.newFlows + countNat f s.oldFlows ≤ 1) ∧ allDeficitBounded s.quantum s.flows ∧ s.enqueued = totalQlen s.flows + s.dequeued + s.dropped := by
  simp only [ValidFqCodel, nd, dj]; constructor
  · intro ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨h1, fun f => by have := h2 f; have := h3 f; have := h4 f; omega, h5, h6⟩
  · intro ⟨h1, h2, h5, h6⟩; exact ⟨h1, fun f => by have := h2 f; omega, fun f => by have := h2 f; omega, fun f => by have := h2 f; omega, h5, h6⟩
def q0 (i : Nat) (l : List FlowRec) : Nat := match findFlow i l with | some f => f.qlen | none => 0
theorem ff (i : Nat) (l : List FlowRec) (f : FlowRec) (h : findFlow i l = some f) : f.fid = i := by
  induction l with
  | nil => cases h
  | cons a r ih => simp only [findFlow] at h; split at h
                   · rename_i z; cases h; simpa using z
                   · exact ih h
theorem q1 (i : Nat) (l : List FlowRec) (f : FlowRec) (h : findFlow i l = some f) : q0 f.fid l = f.qlen := by rw [ff _ _ _ h, q0, h]
theorem bf (q i : Nat) (l : List FlowRec) (f : FlowRec) (h : allDeficitBounded q l) (e : findFlow i l = some f) : f.deficit ≤ Int.ofNat q := by
  induction l with
  | nil => cases e
  | cons a r ih => simp only [findFlow] at e; split at e
                   · cases e; exact h.1
                   · exact ih h.2 e
theorem ub (q : Nat) (l : List FlowRec) (f : FlowRec) (h : allDeficitBounded q l) (e : f.deficit ≤ Int.ofNat q) : allDeficitBounded q (upsertFlow f l) := by
  induction l with
  | nil => exact ⟨e, trivial⟩
  | cons a r ih => simp only [upsertFlow]; split
                   · exact ⟨e, h.2⟩
                   · exact ⟨h.1, ih h.2⟩
theorem ut (l : List FlowRec) (f : FlowRec) : totalQlen (upsertFlow f l) + q0 f.fid l = totalQlen l + f.qlen := by
  induction l with
  | nil => simp [upsertFlow, totalQlen, q0, findFlow]
  | cons a r ih => simp only [upsertFlow]; by_cases z : (a.fid == f.fid) = true
                   · have : q0 f.fid (a :: r) = a.qlen := by simp only [q0, findFlow, if_pos z]
                     rw [if_pos z, this]; simp only [totalQlen]; omega
                   · have : q0 f.fid (a :: r) = q0 f.fid r := by simp only [q0, findFlow, if_neg z]
                     rw [if_neg z, this]; simp only [totalQlen]; omega
theorem B (s t : FqState) (h : ValidFqCodel s) (hq : t.quantum = s.quantum) (k : ∀ f, countNat f t.newFlows + countNat f t.oldFlows ≤ 1) (f1 : FlowRec) (hf : t.flows = upsertFlow f1 s.flows) (d : f1.deficit ≤ Int.ofNat s.quantum) (e : t.enqueued + q0 f1.fid s.flows + s.dequeued + s.dropped = s.enqueued + f1.qlen + t.dequeued + t.dropped) : ValidFqCodel t := by
  obtain ⟨h1, h2, h3, h4⟩ := (vk _).1 h; have := ut s.flows f1
  exact (vk _).2 ⟨by rw [hq]; exact h1, k, by rw [hq, hf]; exact ub _ _ _ h3 d, by rw [hf]; omega⟩
theorem cs (tg iv now sj : Nat) (f : FlowRec) : (codelStep tg iv now sj f).1.deficit = f.deficit ∧ (codelStep tg iv now sj f).1.fid = f.fid ∧ (codelStep tg iv now sj f).1.qlen = f.qlen := by
  simp only [codelStep]; repeat' split
  all_goals exact ⟨rfl, rfl, rfl⟩
theorem step_ok (s : FqState) (o : FqOp) (h : ValidFqCodel s) : ValidFqCodel (stepFq s o) := by
  obtain ⟨h1, k, h3, h4⟩ := (vk _).1 h
  cases o with
  | enqueue i =>
    have K : ∀ f, countNat f (if (hasNat i s.newFlows || hasNat i s.oldFlows) = true then s.newFlows else s.newFlows ++ [i]) + countNat f s.oldFlows ≤ 1 := by
      intro f; split
      · exact k f
      · rename_i z; have z : (hasNat i s.newFlows || hasNat i s.oldFlows) = false := by simpa using z
        obtain ⟨a, b⟩ := Bool.or_eq_false_iff.1 z; rw [hc] at a b; rw [ca]; have k := k f
        by_cases e : i = f
        · subst e; simp [countNat]; omega
        · have : countNat f [i] = 0 := by simp [countNat, e]
          omega
    cases c : findFlow i s.flows with
    | none =>
      have q : q0 i s.flows = 0 := by rw [q0, c]
      simp only [stepFq, c]; refine B s _ h rfl K _ rfl ?_ ?_
      · split <;> exact Int.le_refl _
      · split <;> (show s.enqueued + 1 + q0 i s.flows + s.dequeued + s.dropped = s.enqueued + 1 + s.dequeued + s.dropped; rw [q])
    | some f =>
      have q := q1 _ _ _ c
      simp only [stepFq, c]; refine B s _ h rfl K _ rfl ?_ ?_
      · split
        · show f.deficit ≤ _; exact bf _ _ _ f h3 c
        · exact Int.le_refl _
      · split <;> (show s.enqueued + 1 + q0 f.fid s.flows + s.dequeued + s.dropped = s.enqueued + (f.qlen + 1) + s.dequeued + s.dropped; rw [q]; omega)
  | dequeue now pl sj =>
    obtain ⟨q, tg, iv, nw, ol, fl, en, de, dr⟩ := s
    simp only [] at h1 k h3 h4
    cases nw with
    | cons a r =>
      simp only [stepFq]; split
      · exact (vk _).2 ⟨h1, fun f => by have k := k f; show countNat f r + countNat f ol ≤ 1; first | omega | (rw [c1] at k; first | omega | (rw [ca]; omega)), h3, h4⟩
      · rename_i f e; have fi := q1 _ _ _ e; have bd := (bf _ _ _ _ h3 e); split
        · rename_i z; refine B _ _ h rfl (fun f => by have k := k f; show countNat f r + countNat f (ol ++ [a]) ≤ 1; first | omega | (rw [c1] at k; first | omega | (rw [ca]; omega))) _ rfl (by show f.deficit + Int.ofNat q ≤ Int.ofNat q; omega) (by show en + q0 f.fid fl + de + dr = en + f.qlen + de + dr; rw [fi])
        · split
          · exact (vk _).2 ⟨h1, fun f => by have k := k f; show countNat f r + countNat f (ol ++ [a]) ≤ 1; first | omega | (rw [c1] at k; first | omega | (rw [ca]; omega)), h3, h4⟩
          · rename_i z; have z : f.qlen ≠ 0 := fun e => z (by rw [e]; rfl)
            have c := cs tg iv now sj f; rcases g : codelStep tg iv now sj f with ⟨f1, dd⟩; rw [g] at c; simp only [] at c; obtain ⟨c1', c2', c3'⟩ := c
            refine B _ _ h rfl (fun f => by have k := k f; show countNat f (a :: r) + countNat f ol ≤ 1; first | omega | (rw [c1] at k; first | omega | (rw [ca]; omega))) _ rfl (by show f1.deficit - Int.ofNat pl ≤ Int.ofNat q; rw [c1']; have : (0:Int) ≤ Int.ofNat pl := Int.ofNat_nonneg _; omega) ?_
            cases dd
            · show en + q0 f1.fid fl + de + dr = en + (f1.qlen - 1) + (de + 1) + dr; rw [c2', c3', fi]; omega
            · show en + q0 f1.fid fl + de + dr = en + (f1.qlen - 1) + de + (dr + 1); rw [c2', c3', fi]; omega
    | nil => cases ol with
     | nil => exact h
     | cons a r =>
      simp only [stepFq]; split
      · exact (vk _).2 ⟨h1, fun f => by have k := k f; show countNat f [] + countNat f r ≤ 1; first | omega | (rw [c1] at k; first | omega | (rw [ca]; omega)), h3, h4⟩
      · rename_i f e; have fi := q1 _ _ _ e; have bd := (bf _ _ _ _ h3 e); split
        · rename_i z; refine B _ _ h rfl (fun f => by have k := k f; show countNat f [] + countNat f (r ++ [a]) ≤ 1; first | omega | (rw [c1] at k; first | omega | (rw [ca]; omega))) _ rfl (by show f.deficit + Int.ofNat q ≤ Int.ofNat q; omega) (by show en + q0 f.fid fl + de + dr = en + f.qlen + de + dr; rw [fi])
        · split
          · exact (vk _).2 ⟨h1, fun f => by have k := k f; show countNat f [] + countNat f r ≤ 1; first | omega | (rw [c1] at k; first | omega | (rw [ca]; omega)), h3, h4⟩
          · rename_i z; have z : f.qlen ≠ 0 := fun e => z (by rw [e]; rfl)
            have c := cs tg iv now sj f; rcases g : codelStep tg iv now sj f with ⟨f1, dd⟩; rw [g] at c; simp only [] at c; obtain ⟨c1', c2', c3'⟩ := c
            refine B _ _ h rfl (fun f => by have k := k f; show countNat f [] + countNat f (a :: r) ≤ 1; first | omega | (rw [c1] at k; first | omega | (rw [ca]; omega))) _ rfl (by show f1.deficit - Int.ofNat pl ≤ Int.ofNat q; rw [c1']; have : (0:Int) ≤ Int.ofNat pl := Int.ofNat_nonneg _; omega) ?_
            cases dd
            · show en + q0 f1.fid fl + de + dr = en + (f1.qlen - 1) + (de + 1) + dr; rw [c2', c3', fi]; omega
            · show en + q0 f1.fid fl + de + dr = en + (f1.qlen - 1) + de + (dr + 1); rw [c2', c3', fi]; omega
def M (s t : FqState) : Prop := s.enqueued ≤ t.enqueued ∧ s.dequeued ≤ t.dequeued ∧ s.dropped ≤ t.dropped
theorem m1 (s : FqState) (o : FqOp) : M s (stepFq s o) := by
  cases o with
  | enqueue i => exact ⟨Nat.le_succ _, Nat.le_refl _, Nat.le_refl _⟩
  | dequeue now pl sj =>
    obtain ⟨q, tg, iv, nw, ol, fl, en, de, dr⟩ := s
    cases nw <;> cases ol <;> simp only [stepFq] <;> repeat' split
    all_goals refine ⟨?_, ?_, ?_⟩ <;> first | exact Nat.le_refl _ | exact Nat.le_succ _ | (simp only []; split <;> omega)
theorem mm (ops : List FqOp) (s : FqState) : M s (runFq s ops) := by
  induction ops generalizing s with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | cons o t ih => have a := m1 s o; have b := ih (stepFq s o); exact ⟨Nat.le_trans a.1 b.1, Nat.le_trans a.2.1 b.2.1, Nat.le_trans a.2.2 b.2.2⟩
theorem ini (q t iv : Nat) : ValidFqCodel (initFq q t iv) := ⟨Nat.le_max_left _ _, trivial, trivial, trivial, trivial, rfl⟩
--nohint countNat
--nohint ca
--nohint hc
--nohint nd
--nohint dj
--nohint c1
--nohint iq
--nohint iu
--nohint im
--nohint ie
--nohint cl
--nohint vk
--nohint q0
--nohint ff
--nohint q1
--nohint bf
--nohint ub
--nohint ut
--nohint B
--nohint cs
--nohint M
--nohint m1
--nohint mm
--nohint ini



theorem run_ok (ops : List FqOp) : ∀ s, ValidFqCodel s → ValidFqCodel (runFq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (quantum target interval : Nat) : ValidFqCodel (initFq quantum target interval) := by
  first | (simp [ValidFqCodel, initFq, isqrtAux, isqrt, codelControlLaw, hasNat, noDupNat, disjointNat, findFlow, upsertFlow, totalQlen, allDeficitBounded, codelStep, findFlow_mem, findFlow_none, findFlow_isNone, totalQlen_findFlow_le, hasNat_iff, hasNat_f, hasNat_app, totalQlen_append, noDupNat_cat, allDeficitBounded_cat, allDeficitBounded_mono, findFlow_gs, findFlow_gn, allDeficitBounded_gp, hasNat_mt, hasNat_app_or, totalQlen_app_add, totalQlen_findFlow_fle, findFlow_pk]; done) | grind [ValidFqCodel, initFq, isqrtAux, isqrt, codelControlLaw, hasNat, noDupNat, disjointNat, findFlow, upsertFlow, totalQlen, allDeficitBounded, codelStep, findFlow_mem, findFlow_none, findFlow_isNone, totalQlen_findFlow_le, hasNat_iff, hasNat_f, hasNat_app, totalQlen_append, noDupNat_cat, allDeficitBounded_cat, allDeficitBounded_mono, findFlow_gs, findFlow_gn, allDeficitBounded_gp, hasNat_mt, hasNat_app_or, totalQlen_app_add, totalQlen_findFlow_fle, findFlow_pk] | (simp [ValidFqCodel, initFq, isqrtAux, isqrt, codelControlLaw, hasNat, noDupNat, disjointNat, findFlow, upsertFlow, totalQlen, allDeficitBounded, codelStep, findFlow_mem, findFlow_none, findFlow_isNone, totalQlen_findFlow_le, hasNat_iff, hasNat_f, hasNat_app, totalQlen_append, noDupNat_cat, allDeficitBounded_cat, allDeficitBounded_mono, findFlow_gs, findFlow_gn, allDeficitBounded_gp, hasNat_mt, hasNat_app_or, totalQlen_app_add, totalQlen_findFlow_fle, findFlow_pk]; omega)
theorem reach_ok (quantum target interval : Nat) (ops : List FqOp) : ValidFqCodel (runFq (initFq quantum target interval) ops) := run_ok ops _ (init_ok quantum target interval)
grind_pattern reach_ok => runFq (initFq quantum target interval) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact im _ _ (by assumption)
  · exact ie _
  · exact cl _ _ _ _ (by assumption)
  · exact run_ok _ _ (ini _ _ _)
  · (simp_all [isqrtAux, isqrt, codelControlLaw, hasNat, noDupNat, disjointNat, findFlow, upsertFlow, totalQlen, allDeficitBounded, codelStep, initFq, stepFq, runFq, ValidFqCodel, fqWitnessOps, findFlow_mem, findFlow_none, findFlow_isNone, totalQlen_findFlow_le, hasNat_iff, hasNat_f, hasNat_app, totalQlen_append, noDupNat_cat, allDeficitBounded_cat, allDeficitBounded_mono, findFlow_gs, findFlow_gn, allDeficitBounded_gp, hasNat_mt, hasNat_app_or, totalQlen_app_add, totalQlen_findFlow_fle, findFlow_pk]; done)
  · (simp_all [isqrtAux, isqrt, codelControlLaw, hasNat, noDupNat, disjointNat, findFlow, upsertFlow, totalQlen, allDeficitBounded, codelStep, initFq, stepFq, runFq, ValidFqCodel, fqWitnessOps, findFlow_mem, findFlow_none, findFlow_isNone, totalQlen_findFlow_le, hasNat_iff, hasNat_f, hasNat_app, totalQlen_append, noDupNat_cat, allDeficitBounded_cat, allDeficitBounded_mono, findFlow_gs, findFlow_gn, allDeficitBounded_gp, hasNat_mt, hasNat_app_or, totalQlen_app_add, totalQlen_findFlow_fle, findFlow_pk]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isqrtAux, isqrt, codelControlLaw, hasNat, noDupNat, disjointNat, findFlow, upsertFlow, totalQlen, allDeficitBounded, codelStep, findFlow_mem, findFlow_none, findFlow_isNone, totalQlen_findFlow_le, hasNat_iff, hasNat_f, hasNat_app, totalQlen_append, noDupNat_cat, allDeficitBounded_cat, allDeficitBounded_mono, findFlow_gs, findFlow_gn, allDeficitBounded_gp, hasNat_mt, hasNat_app_or, totalQlen_app_add, totalQlen_findFlow_fle, findFlow_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFq]) <;> (repeat' split) <;> first | rfl | grind [isqrtAux, isqrt, codelControlLaw, hasNat, noDupNat, disjointNat, findFlow, upsertFlow, totalQlen, allDeficitBounded, codelStep, findFlow_mem, findFlow_none, findFlow_isNone, totalQlen_findFlow_le, hasNat_iff, hasNat_f, hasNat_app, totalQlen_append, noDupNat_cat, allDeficitBounded_cat, allDeficitBounded_mono, findFlow_gs, findFlow_gn, allDeficitBounded_gp, hasNat_mt, hasNat_app_or, totalQlen_app_add, totalQlen_findFlow_fle, findFlow_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isqrtAux, isqrt, codelControlLaw, hasNat, noDupNat, disjointNat, findFlow, upsertFlow, totalQlen, allDeficitBounded, codelStep, findFlow_mem, findFlow_none, findFlow_isNone, totalQlen_findFlow_le, hasNat_iff, hasNat_f, hasNat_app, totalQlen_append, noDupNat_cat, allDeficitBounded_cat, allDeficitBounded_mono, findFlow_gs, findFlow_gn, allDeficitBounded_gp, hasNat_mt, hasNat_app_or, totalQlen_app_add, totalQlen_findFlow_fle, findFlow_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFq]) <;> (repeat' split) <;> first | rfl | grind [isqrtAux, isqrt, codelControlLaw, hasNat, noDupNat, disjointNat, findFlow, upsertFlow, totalQlen, allDeficitBounded, codelStep, findFlow_mem, findFlow_none, findFlow_isNone, totalQlen_findFlow_le, hasNat_iff, hasNat_f, hasNat_app, totalQlen_append, noDupNat_cat, allDeficitBounded_cat, allDeficitBounded_mono, findFlow_gs, findFlow_gn, allDeficitBounded_gp, hasNat_mt, hasNat_app_or, totalQlen_app_add, totalQlen_findFlow_fle, findFlow_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isqrtAux, isqrt, codelControlLaw, hasNat, noDupNat, disjointNat, findFlow, upsertFlow, totalQlen, allDeficitBounded, codelStep, findFlow_mem, findFlow_none, findFlow_isNone, totalQlen_findFlow_le, hasNat_iff, hasNat_f, hasNat_app, totalQlen_append, noDupNat_cat, allDeficitBounded_cat, allDeficitBounded_mono, findFlow_gs, findFlow_gn, allDeficitBounded_gp, hasNat_mt, hasNat_app_or, totalQlen_app_add, totalQlen_findFlow_fle, findFlow_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFq]) <;> (repeat' split) <;> first | rfl | grind [isqrtAux, isqrt, codelControlLaw, hasNat, noDupNat, disjointNat, findFlow, upsertFlow, totalQlen, allDeficitBounded, codelStep, findFlow_mem, findFlow_none, findFlow_isNone, totalQlen_findFlow_le, hasNat_iff, hasNat_f, hasNat_app, totalQlen_append, noDupNat_cat, allDeficitBounded_cat, allDeficitBounded_mono, findFlow_gs, findFlow_gn, allDeficitBounded_gp, hasNat_mt, hasNat_app_or, totalQlen_app_add, totalQlen_findFlow_fle, findFlow_pk]))
  · (with_reducible apply run_ok; first | (simp [ValidFqCodel, initFq, isqrtAux, isqrt, codelControlLaw, hasNat, noDupNat, disjointNat, findFlow, upsertFlow, totalQlen, allDeficitBounded, codelStep, findFlow_mem, findFlow_none, findFlow_isNone, totalQlen_findFlow_le, hasNat_iff, hasNat_f, hasNat_app, totalQlen_append, noDupNat_cat, allDeficitBounded_cat, allDeficitBounded_mono, findFlow_gs, findFlow_gn, allDeficitBounded_gp, hasNat_mt, hasNat_app_or, totalQlen_app_add, totalQlen_findFlow_fle, findFlow_pk]; done) | grind [ValidFqCodel, initFq, isqrtAux, isqrt, codelControlLaw, hasNat, noDupNat, disjointNat, findFlow, upsertFlow, totalQlen, allDeficitBounded, codelStep, findFlow_mem, findFlow_none, findFlow_isNone, totalQlen_findFlow_le, hasNat_iff, hasNat_f, hasNat_app, totalQlen_append, noDupNat_cat, allDeficitBounded_cat, allDeficitBounded_mono, findFlow_gs, findFlow_gn, allDeficitBounded_gp, hasNat_mt, hasNat_app_or, totalQlen_app_add, totalQlen_findFlow_fle, findFlow_pk] | (simp [ValidFqCodel, initFq, isqrtAux, isqrt, codelControlLaw, hasNat, noDupNat, disjointNat, findFlow, upsertFlow, totalQlen, allDeficitBounded, codelStep, findFlow_mem, findFlow_none, findFlow_isNone, totalQlen_findFlow_le, hasNat_iff, hasNat_f, hasNat_app, totalQlen_append, noDupNat_cat, allDeficitBounded_cat, allDeficitBounded_mono, findFlow_gs, findFlow_gn, allDeficitBounded_gp, hasNat_mt, hasNat_app_or, totalQlen_app_add, totalQlen_findFlow_fle, findFlow_pk]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
