/-
  AutoPrize (autoprize.org), problem linux-iouring-cancel-async-scan-no-double
  Accepted 2026-12-31, proof id 61252, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getReq_mem (k : Nat) (l : List IoReq) (e : IoReq) (h : getReq k l = some e) : e ∈ l ∧ e.reqId = k := by
  induction l <;> first | grind [getReq] | grind (splits := 20) [getReq, Option.isSome]
theorem getReq_none (k : Nat) (l : List IoReq) (h : getReq k l = none) : ∀ e ∈ l, e.reqId ≠ k := by
  induction l <;> first | grind [getReq] | grind (splits := 20) [getReq, Option.isSome]
theorem getReq_isNone (k : Nat) (l : List IoReq) (h : (getReq k l).isSome = false) : getReq k l = none := by
  induction l <;> first | grind [getReq, Option.isSome] | grind (splits := 20) [getReq, Option.isSome, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getReq_gs (rid : Nat) (l : List IoReq) (x : IoReq) (h : getReq rid l = some x) : x ∈ l ∧ (x.reqId == rid) := by
  induction l <;> first | grind [getReq] | grind (splits := 20) [getReq, Option.isSome]
theorem getReq_gn (rid : Nat) (l : List IoReq) (h : getReq rid l = none) : ∀ x ∈ l, ¬(x.reqId == rid) := by
  induction l <;> first | grind [getReq] | grind (splits := 20) [getReq, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem countStatus_app_add (st : ReqStatus) (l m : List IoReq) : countStatus st (l ++ m) = countStatus st l + countStatus st m := by
  induction l <;> first | grind [countStatus] | grind (splits := 20) [countStatus, Option.isSome]
theorem countStatus_getReq_ge (st : ReqStatus) (k : Nat) (l : List IoReq) (e : IoReq) (h : getReq k l = some e) : ((if e.status == st then 1 else 0)) ≤ countStatus st l := by
  induction l <;> first | grind [getReq, countStatus] | grind (splits := 20) [getReq, countStatus, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_reqId_ap_id (a : IoReq) (l : List IoReq) (h : NoDupNat (l.map (·.reqId))) (h2 : ∀ x ∈ l, x.reqId ≠ a.reqId) : NoDupNat ((l ++ [a]).map (·.reqId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem countStatus_getReq_fle (st : ReqStatus) (k0 : Nat) (l0 : List IoReq) (e0 : IoReq) (h : getReq k0 l0 = some e0) : (if e0.status == st then 1 else 0) ≤ countStatus st l0 := by
  induction l0 with
  | nil => simp [getReq] at h
  | cons a0 t0 ih =>
    simp only [getReq] at h; split at h
    · cases h; simp only [countStatus]; omega
    · have := ih h; simp only [countStatus]; omega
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
theorem NoDupNat_IoReq_reqId_uq_hh (l : List IoReq) (hn : NoDupNat (l.map (·.reqId))) (x y : IoReq) (hx : x ∈ l) (hy : y ∈ l) (e : x.reqId = y.reqId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_IoReq_reqId_ax_hh (l : List IoReq) (a : IoReq) (hn : NoDupNat (l.map (·.reqId))) (h : ∀ y ∈ l, y.reqId ≠ a.reqId) : NoDupNat ((l ++ [a]).map (·.reqId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem getReq_pk_hh (rid0 : Nat) (l : List IoReq) (e : IoReq) (h : getReq rid0 l = some e) : e ∈ l ∧ (e.reqId == rid0) := by
  induction l generalizing e with
  | nil => simp [getReq] at h
  | cons a0 t ih => first | grind [getReq] | (simp only [getReq] at h; (repeat' split at h) <;> grind)
grind_pattern getReq_pk_hh => getReq rid0 l, some e
theorem getReq_pk (rid0 : Nat) (l : List IoReq) (e : IoReq) (h : getReq rid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getReq] at h
  | cons a0 t ih => first | grind [getReq] | (simp only [getReq] at h; (repeat' split at h) <;> grind)
theorem countStatus_ml_hh (st0 : ReqStatus) (l : List IoReq) (e : IoReq) (h : e ∈ l) : countStatus st0 [e] ≤ countStatus st0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countStatus]; omega
                    · have := ih g; simp only [countStatus] at *; omega
grind_pattern countStatus_ml_hh => countStatus st0 l, e ∈ l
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
def mp (i : Nat) (f : IoReq → IoReq) : List IoReq → List IoReq | [] => [] | a :: t => (if a.reqId == i then f a else a) :: mp i f t
theorem me (i : Nat) (f : IoReq → IoReq) (l : List IoReq) : l.map (fun x => if x.reqId == i then f x else x) = mp i f l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, mp, ih]
def cn (g : IoReq → Nat) : List IoReq → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : IoReq → Nat) (l : List IoReq) (x : IoReq) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem uo (i : Nat) (f : IoReq → IoReq) (l : List IoReq) (h : i ∉ l.map (·.reqId)) : mp i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [mp]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem ku (i : Nat) (f : IoReq → IoReq) (l : List IoReq) (p : IoReq) (h : getReq i l = some p) (n : NoDupNat (l.map (·.reqId))) (hk : (f p).reqId = p.reqId) : (p ∈ l ∧ p.reqId = i) ∧ (mp i f l).map (·.reqId) = l.map (·.reqId) ∧ (∀ x ∈ mp i f l, x = f p ∨ (x ∈ l ∧ x.reqId ≠ i)) ∧ (∀ g : IoReq → Nat, cn g (mp i f l) + g p = cn g l + g (f p)) ∧ getReq i (mp i f l) = some (f p) ∧ f p ∈ mp i f l ∧ ∀ y ∈ l, y.reqId ≠ i → y ∈ mp i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getReq] at h; simp only [mp]; split at h
    · rename_i z; cases h; have z' : p.reqId = i := by simpa using z
      rw [if_pos z, uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [getReq]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.reqId ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [getReq]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem gn (i : Nat) (l : List IoReq) (h : getReq i l = none) : ∀ r ∈ l, r.reqId ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getReq] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List IoReq) (h : getReq i l = none) : i ∉ l.map (·.reqId) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem bq (a b : ReqStatus) : (a == b) = decide (a = b) := by cases a <;> cases b <;> rfl
def J (t : ReqStatus) (r : IoReq) : Nat := if r.status == t then 1 else 0
theorem s1 (t : ReqStatus) (l : List IoReq) : countStatus t l = cn (J t) l := by
  induction l with
  | nil => rfl
  | cons a r ih => simp only [countStatus, cn, ih, J]
def cx (r : IoReq) : IoReq := { r with status := .canceled, cancelCount := r.cancelCount + 1 }
theorem sc (c : CancelCriteria) (a : Bool) (r : IoReq) (t : List IoReq) : scanCancel c a (r :: t) = if r.status == .pending && matchesCriteria c r then (if a then (cx r :: (scanCancel c a t).1, (scanCancel c a t).2 + 1) else (cx r :: t, 1)) else (r :: (scanCancel c a t).1, (scanCancel c a t).2) := by
  cases a <;> rfl
def B (r : IoReq) : Prop := (r.status = .canceled ↔ r.cancelCount = 1) ∧ (r.status ≠ .canceled → r.cancelCount = 0) ∧ r.cancelCount ≤ 1
theorem cb (r : IoReq) (h : B r) (p : r.status = .pending) : B (cx r) ∧ J .completed (cx r) = J .completed r ∧ J .canceled (cx r) = J .canceled r + 1 ∧ J .pending (cx r) + 1 = J .pending r := by
  have := h.2.1 (by rw [p]; intro k; cases k); refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp [cx, J, bq, p, this]
theorem sn (c : CancelCriteria) (a : Bool) (l : List IoReq) (h : ∀ x ∈ l, B x) : (scanCancel c a l).1.map (·.reqId) = l.map (·.reqId) ∧ cn (J .completed) (scanCancel c a l).1 = cn (J .completed) l ∧ cn (J .canceled) (scanCancel c a l).1 = cn (J .canceled) l + (scanCancel c a l).2 ∧ cn (J .pending) (scanCancel c a l).1 + (scanCancel c a l).2 = cn (J .pending) l ∧ ∀ x ∈ (scanCancel c a l).1, B x := by
  induction l with
  | nil => exact ⟨rfl, rfl, rfl, rfl, h⟩
  | cons r t ih =>
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih fun x m => h x (List.mem_cons_of_mem _ m); rw [sc]; split
    · rename_i z; have z : r.status = .pending := by simp only [Bool.and_eq_true, bq, decide_eq_true_eq] at z; exact z.1
      obtain ⟨b1, b2, b3, b4⟩ := cb r (h r List.mem_cons_self) z
      split
      · refine ⟨by simp only [List.map_cons, i1]; rfl, by simp only [cn]; omega, by simp only [cn]; omega, by simp only [cn]; omega, fun x m => ?_⟩
        rcases List.mem_cons.1 m with m | m
        · rw [m]; exact b1
        · exact i5 x m
      · refine ⟨rfl, by simp only [cn]; omega, by simp only [cn]; omega, by simp only [cn]; omega, fun x m => ?_⟩
        rcases List.mem_cons.1 m with m | m
        · rw [m]; exact b1
        · exact h x (List.mem_cons_of_mem _ m)
    · refine ⟨by simp only [List.map_cons, i1], by simp only [cn]; omega, by simp only [cn]; omega, by simp only [cn]; omega, fun x m => ?_⟩
      rcases List.mem_cons.1 m with m | m
      · rw [m]; exact h r List.mem_cons_self
      · exact i5 x m
theorem sz (c : CancelCriteria) (a : Bool) (l : List IoReq) (h : (scanCancel c a l).2 = 0) : (scanCancel c a l).1 = l := by
  induction l with
  | nil => rfl
  | cons r t ih => rw [sc] at h ⊢; split
                   · rename_i z; rw [if_pos z] at h; cases a <;> simp at h
                   · rename_i z; rw [if_neg z] at h; (try dsimp only at h ⊢); rw [ih h]
theorem sa (c : CancelCriteria) (l : List IoReq) : ∀ x ∈ (scanCancel c true l).1, matchesCriteria c x = true → x.status ≠ .pending := by
  induction l with
  | nil => intro x m; cases m
  | cons r t ih => rw [sc]; split
                   · intro x m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; intro _ k; cases k
                     · exact ih x m
                   · rename_i z; intro x m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; intro k q; exact z (by rw [k, q]; rfl)
                     · exact ih x m
theorem se (c : CancelCriteria) (l : List IoReq) (h : ∃ r ∈ l, r.status = .pending ∧ matchesCriteria c r = true) : (scanCancel c false l).2 = 1 := by
  induction l with
  | nil => obtain ⟨r, m, -⟩ := h; cases m
  | cons a t ih => rw [sc]; split
                   · rfl
                   · rename_i z; obtain ⟨r, m, q1, q2⟩ := h; rcases List.mem_cons.1 m with m | m
                     · rw [m] at q1 q2; exact absurd (by rw [q1, q2]; rfl) z
                     · exact ih ⟨r, m, q1, q2⟩
theorem sf (c : CancelCriteria) (a : Bool) (l : List IoReq) (h : ∀ x ∈ l, matchesCriteria c x = true → x.status ≠ .pending) : scanCancel c a l = (l, 0) := by
  induction l with
  | nil => rfl
  | cons r t ih => rw [sc, if_neg, ih fun x m => h x (List.mem_cons_of_mem _ m)]
                   simp only [Bool.and_eq_true, bq, decide_eq_true_eq]; exact fun k => h r List.mem_cons_self k.2 k.1
theorem ac (s : CancelState) (c : CancelCriteria) (a : Bool) : stepCancel s (.asyncCancel c a) = if (scanCancel c a s.reqs).2 == 0 then { s with enoentCount := s.enoentCount + 1 } else { s with reqs := (scanCancel c a s.reqs).1, canceledCount := s.canceledCount + (scanCancel c a s.reqs).2 } := rfl
theorem ini : ValidCancel initCancel := ⟨trivial, rfl, rfl, rfl, fun r m => (by cases m)⟩
theorem step_ok (s : CancelState) (o : CancelOp) (h : ValidCancel s) : ValidCancel (stepCancel s o) := by
  have ⟨h1, h2, h3, h4, h5⟩ := h; rw [s1] at h2 h3 h4
  cases o with
  | submitReq i u f =>
    simp only [stepCancel]; split
    · exact h
    · rename_i z; refine ⟨by (try dsimp only); rw [List.map_append]; exact na _ _ h1 (gk _ _ (oi _ (Bool.eq_false_iff.2 z))), ?_, ?_, ?_, fun x m => ?_⟩
      · rw [s1, ca]; simp [J, bq]; exact h2
      · rw [s1, ca]; simp [J, bq]; exact h3
      · rw [s1, ca]; simp [J, bq]; omega
      · rcases List.mem_append.1 m with m | m
        · exact h5 x m
        · rw [List.mem_singleton.1 m]; exact ⟨⟨fun k => (by cases k), fun k => (by cases k)⟩, fun _ => rfl, Nat.zero_le _⟩
  | completeReq i =>
    simp only [stepCancel]; split
    · rename_i p e; split
      · exact h
      · rename_i z; have z : p.status = .pending := by simpa [bne, bq] using z
        obtain ⟨⟨a1, -⟩, a2, a3, a4, -⟩ := ku i (fun x => { x with status := .completed }) _ p e h1 rfl
        have p5 := h5 p a1; have q0 := p5.2.1 (by rw [z]; intro k; cases k)
        have w1 := a4 (J .completed); have w2 := a4 (J .canceled); have w3 := a4 (J .pending); simp [J, bq, z] at w1 w2 w3
        refine ⟨?_, ?_, ?_, ?_, fun x m => ?_⟩
        · (try dsimp only); rw [me, a2]; exact h1
        · (try dsimp only); rw [me, s1, w1, h2]
        · (try dsimp only); rw [me, s1, w2, h3]
        · (try dsimp only); rw [me, s1]; omega
        · (try dsimp only at m); rw [me] at m; rcases a3 x m with q | q
          · rw [q]; exact ⟨⟨fun k => (by cases k), fun k => (by rw [show p.cancelCount = 1 from k] at q0; cases q0)⟩, fun _ => q0, p5.2.2⟩
          · exact h5 x q.1
    · exact h
  | asyncCancel c a =>
    rw [ac]; split
    · exact ⟨h1, by rw [s1]; exact h2, by rw [s1]; exact h3, by rw [s1]; exact h4, h5⟩
    · obtain ⟨i1, i2, i3, i4, i5⟩ := sn c a s.reqs h5
      exact ⟨by (try dsimp only); rw [i1]; exact h1, by (try dsimp only); rw [s1, i2]; exact h2, by (try dsimp only); rw [s1, i3, h3], by (try dsimp only); rw [s1]; omega, i5⟩
theorem c1 (s : CancelState) (c : CancelCriteria) : ∀ r ∈ (stepCancel s (.asyncCancel c true)).reqs, matchesCriteria c r = true → r.status ≠ .pending := by
  rw [ac]; split
  · rename_i z; have := sa c s.reqs; rw [sz _ _ _ (by simpa using z)] at this; exact this
  · exact sa c s.reqs
theorem c4 (s : CancelState) (c : CancelCriteria) : stepCancel (stepCancel s (.asyncCancel c true)) (.asyncCancel c true) = { stepCancel s (.asyncCancel c true) with enoentCount := (stepCancel s (.asyncCancel c true)).enoentCount + 1 } := by
  have := c1 s c; generalize stepCancel s (.asyncCancel c true) = t at *; rw [ac, sf _ _ _ this]; rfl
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint mp
--nohint me
--nohint cn
--nohint ca
--nohint uo
--nohint ku
--nohint gn
--nohint gk
--nohint bq
--nohint J
--nohint s1
--nohint cx
--nohint sc
--nohint B
--nohint cb
--nohint sn
--nohint sz
--nohint sa
--nohint se
--nohint sf
--nohint ac
--nohint ini
--nohint c1
--nohint c4



theorem run_ok (ops : List CancelOp) : ∀ s, ValidCancel s → ValidCancel (runCancel s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidCancel (initCancel ) := by
  first | (simp [ValidCancel, initCancel, NoDupNat, getReq, matchesCriteria, countStatus, scanCancel, getReq_mem, getReq_none, getReq_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReq_gs, getReq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countStatus_app_add, countStatus_getReq_ge, NoDupNat_reqId_ap_id, countStatus_getReq_fle, getReq_pk]; done) | grind [ValidCancel, initCancel, NoDupNat, getReq, matchesCriteria, countStatus, scanCancel, getReq_mem, getReq_none, getReq_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReq_gs, getReq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countStatus_app_add, countStatus_getReq_ge, NoDupNat_reqId_ap_id, countStatus_getReq_fle, getReq_pk] | (simp [ValidCancel, initCancel, NoDupNat, getReq, matchesCriteria, countStatus, scanCancel, getReq_mem, getReq_none, getReq_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReq_gs, getReq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countStatus_app_add, countStatus_getReq_ge, NoDupNat_reqId_ap_id, countStatus_getReq_fle, getReq_pk]; omega)
theorem reach_ok  (ops : List CancelOp) : ValidCancel (runCancel (initCancel ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runCancel (initCancel ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ ini
  · first | (rename_i m k; exact c1 _ _ _ m k) | (rename_i m k q; exact c1 _ _ _ m k q)
  · rename_i h e; rw [ac, se _ _ e]; rfl
  · rename_i h e; rw [ac, se _ _ e]; rfl
  · rw [c4]
  · rw [c4]
  · rw [c4]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
