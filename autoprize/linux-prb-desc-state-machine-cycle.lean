/-
  AutoPrize (autoprize.org), problem linux-prb-desc-state-machine-cycle
  Accepted 2026-12-31, proof id 61198, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getSlot_mem (k : Nat) (l : List PrbDesc) (e : PrbDesc) (h : getSlot k l = some e) : e ∈ l ∧ e.slot = k := by
  induction l <;> first | grind [getSlot] | grind (splits := 20) [getSlot, Option.isSome]
theorem getSlot_none (k : Nat) (l : List PrbDesc) (h : getSlot k l = none) : ∀ e ∈ l, e.slot ≠ k := by
  induction l <;> first | grind [getSlot] | grind (splits := 20) [getSlot, Option.isSome]
theorem getSlot_isNone (k : Nat) (l : List PrbDesc) (h : (getSlot k l).isSome = false) : getSlot k l = none := by
  induction l <;> first | grind [getSlot, Option.isSome] | grind (splits := 20) [getSlot, Option.isSome, Option.isSome]
theorem setSlot_len_le (idx : Nat) (f : PrbDesc → PrbDesc) (l : List PrbDesc) : (setSlot idx f l).length ≤ l.length := by
  induction l <;> first | grind [setSlot] | grind (splits := 20) [setSlot, Option.isSome]
theorem setSlot_len_eq (idx : Nat) (f : PrbDesc → PrbDesc) (l : List PrbDesc) : (setSlot idx f l).length = l.length := by
  induction l <;> first | grind [setSlot] | grind (splits := 20) [setSlot, Option.isSome]
theorem getSlot_gs (idx : Nat) (l : List PrbDesc) (x : PrbDesc) (h : getSlot idx l = some x) : x ∈ l ∧ (x.slot == idx) := by
  induction l <;> first | grind [getSlot] | grind (splits := 20) [getSlot, Option.isSome]
theorem getSlot_gn (idx : Nat) (l : List PrbDesc) (h : getSlot idx l = none) : ∀ x ∈ l, ¬(x.slot == idx) := by
  induction l <;> first | grind [getSlot] | grind (splits := 20) [getSlot, Option.isSome]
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
theorem setSlot_yw (idx0 : Nat) (f0 : PrbDesc → PrbDesc) (l : List PrbDesc) (x : PrbDesc) (h : x ∈ setSlot idx0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.slot = idx0 ∧ x = f0 y := by
  induction l with
  | nil => simp [setSlot] at h
  | cons a0 t ih => simp only [setSlot] at h; grind
theorem setSlot_yz_hh (idx0 : Nat) (f0 : PrbDesc → PrbDesc) (l : List PrbDesc) (h : ∀ y ∈ l, y.slot ≠ idx0) : setSlot idx0 f0 l = l := by
  induction l with
  | nil => simp [setSlot]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [setSlot, *]
theorem setSlot_slot_yk_hh (idx0 : Nat) (f0 : PrbDesc → PrbDesc) (l : List PrbDesc) (hf : ∀ y, (f0 y).slot = y.slot) (hn : (l.map (·.slot)).Nodup) (x : PrbDesc) (h : x ∈ setSlot idx0 f0 l) : (x ∈ l ∧ x.slot ≠ idx0) ∨ ∃ y ∈ l, y.slot = idx0 ∧ x = f0 y := by
  induction l with
  | nil => simp [setSlot] at h
  | cons a0 t ih => have hz := setSlot_yz_hh idx0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [setSlot] at h; grind
theorem setSlot_getSlot_fs (idx0 : Nat) (f0 : PrbDesc → PrbDesc) (l : List PrbDesc) (hf : ∀ y, (f0 y).slot = y.slot) : getSlot idx0 (setSlot idx0 f0 l) = (getSlot idx0 l).map f0 := by
  induction l with
  | nil => simp [setSlot, getSlot]
  | cons a0 t ih => by_cases c : a0.slot = idx0 <;> simp [setSlot, getSlot, c, hf, ih]
theorem setSlot_getSlot_fo (idx0 : Nat) (f0 : PrbDesc → PrbDesc) (l : List PrbDesc) (j : Nat) (hf : ∀ y, (f0 y).slot = y.slot) (hj : j ≠ idx0) : getSlot j (setSlot idx0 f0 l) = getSlot j l := by
  induction l with
  | nil => simp [setSlot, getSlot]
  | cons a0 t ih => by_cases c : a0.slot = idx0 <;> by_cases c2 : a0.slot = j <;> first | (simp [setSlot, getSlot, c, c2, hf, ih]; done) | (simp [setSlot, getSlot, c, c2, hf, ih] <;> simp_all; done) | grind [setSlot, getSlot]
theorem getSlot_pk_hh (idx0 : Nat) (l : List PrbDesc) (e : PrbDesc) (h : getSlot idx0 l = some e) : e ∈ l ∧ (e.slot == idx0) := by
  induction l generalizing e with
  | nil => simp [getSlot] at h
  | cons a0 t ih => first | grind [getSlot] | (simp only [getSlot] at h; (repeat' split at h) <;> grind)
grind_pattern getSlot_pk_hh => getSlot idx0 l, some e
theorem getSlot_pk (idx0 : Nat) (l : List PrbDesc) (e : PrbDesc) (h : getSlot idx0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getSlot] at h
  | cons a0 t ih => first | grind [getSlot] | (simp only [getSlot] at h; (repeat' split at h) <;> grind)
theorem setSlot_mp_hh (idx0 : Nat) (f0 : PrbDesc → PrbDesc) (l : List PrbDesc) : setSlot idx0 f0 l = l.map (fun y => (if y.slot == idx0 then f0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [setSlot, List.map_cons, ih]
theorem setSlot_mp_e_hh (idx0 : Nat) (f0 : PrbDesc → PrbDesc) (l : List PrbDesc) (x : PrbDesc) (h : x ∈ setSlot idx0 f0 l) : ∃ y ∈ l, x = (if y.slot == idx0 then f0 y else y) := by
  rw [setSlot_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern setSlot_mp_e_hh => x ∈ setSlot idx0 f0 l
--auto
def NoDupNat : List Nat → Prop | [] => True | x :: xs => x ∉ xs ∧ NoDupNat xs
theorem bq (a b : DescState) : (a == b) = decide (a = b) := by cases a <;> cases b <;> rfl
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
def cn (g : PrbDesc → Nat) : List PrbDesc → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : PrbDesc → Nat) (l : List PrbDesc) (x : PrbDesc) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem uo (i : Nat) (f : PrbDesc → PrbDesc) (l : List PrbDesc) (h : i ∉ l.map (·.slot)) : setSlot i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [setSlot]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem ku (i : Nat) (f : PrbDesc → PrbDesc) (l : List PrbDesc) (p : PrbDesc) (h : getSlot i l = some p) (n : NoDupNat (l.map (·.slot))) (hk : (f p).slot = p.slot) : (p ∈ l ∧ p.slot = i) ∧ (setSlot i f l).map (·.slot) = l.map (·.slot) ∧ (∀ x ∈ setSlot i f l, x = f p ∨ (x ∈ l ∧ x.slot ≠ i)) ∧ (∀ g : PrbDesc → Nat, cn g (setSlot i f l) + g p = cn g l + g (f p)) ∧ getSlot i (setSlot i f l) = some (f p) ∧ f p ∈ setSlot i f l ∧ ∀ y ∈ l, y.slot ≠ i → y ∈ setSlot i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getSlot] at h; simp only [setSlot]; split at h
    · rename_i z; cases h; have z' : p.slot = i := by simpa using z
      rw [if_pos z, uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [getSlot]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.slot ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [getSlot]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem mf (l : List PrbDesc) (h : NoDupNat (l.map (·.slot))) (d : PrbDesc) (m : d ∈ l) : getSlot d.slot l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [getSlot]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
def A (x : DescState) (d : PrbDesc) : Nat := if d.state = x then 1 else 0
def D (c h : Nat) (d : PrbDesc) : Prop := d.slot < c ∧ (d.occupied = true → d.descId < h ∧ d.descId % c = d.slot ∧ d.state ≠ .miss)
def K (s : PrbState) : Prop := s.cap > 0 ∧ NoDupNat (s.descs.map (·.slot)) ∧ s.descs.length = s.cap ∧ s.tailId ≤ s.headId ∧ s.headId - s.tailId ≤ s.cap ∧ s.headId = s.reserveCount ∧ (∀ d ∈ s.descs, D s.cap s.headId d) ∧ (∀ i, i < s.cap → ∃ d ∈ s.descs, d.slot = i) ∧ (∀ i, s.tailId ≤ i → i < s.headId → ∃ d ∈ s.descs, d.occupied = true ∧ d.descId = i) ∧ s.commitCount + cn (A .reserved) s.descs ≤ s.reserveCount ∧ s.finalizeCount + cn (A .committed) s.descs ≤ s.commitCount ∧ s.reusableCount + cn (A .finalized) s.descs ≤ s.finalizeCount
theorem kv (s : PrbState) (h : K s) : ValidPrb s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ha, hb, hc⟩ := h
  refine ⟨h1, h3, h4, h5, h6, by omega, by omega, by omega, fun i m => ?_, fun i a b => ?_⟩
  · obtain ⟨d, d1, d2⟩ := h8 i m; have := h7 d d1; exact ⟨d, by rw [← d2]; exact mf _ h2 d d1, d2, by rw [← d2]; exact this.2⟩
  · obtain ⟨d, d1, d2, d3⟩ := h9 i a b; have := (h7 d d1).2 d2; exact ⟨d, by rw [← d3, this.2.1]; exact mf _ h2 d d1, d2, d3, this.2.2⟩
theorem st (s : PrbState) (h : K s) (i : Nat) (x y : DescState) (e : getDescState s i = x) (nx : x ≠ .miss) (ny : y ≠ .miss) (c f r j : Nat) (H : ∀ a b d a' b' d', a' + (if x = .reserved then 1 else 0) = a + (if y = .reserved then 1 else 0) → b' + (if x = .committed then 1 else 0) = b + (if y = .committed then 1 else 0) → d' + (if x = .finalized then 1 else 0) = d + (if y = .finalized then 1 else 0) → s.commitCount + a ≤ s.reserveCount → s.finalizeCount + b ≤ s.commitCount → s.reusableCount + d ≤ s.finalizeCount → c + a' ≤ s.reserveCount ∧ f + b' ≤ c ∧ r + d' ≤ f) : K { s with descs := setSlot (i % s.cap) (fun d => { d with state := y }) s.descs, commitCount := c, finalizeCount := f, reusableCount := r, rejectCount := j } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ha, hb, hc⟩ := h
  simp only [getDescState] at e; rw [if_neg (by simp; omega)] at e; split at e
  · exact absurd e.symm nx
  · rename_i p g; split at e
    · rename_i z; simp only [Bool.and_eq_true, beq_iff_eq] at z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku (i % s.cap) (fun d => { d with state := y }) _ p g h2 rfl
      have L : (setSlot (i % s.cap) (fun d => { d with state := y }) s.descs).length = s.descs.length := by have := congrArg List.length a2; simpa using this
      have E := H _ _ _ _ _ _ (by have := a4 (A .reserved); simp only [A, e] at this; exact this) (by have := a4 (A .committed); simp only [A, e] at this; exact this) (by have := a4 (A .finalized); simp only [A, e] at this; exact this) ha hb hc
      refine ⟨h1, by (try dsimp only); rw [a2]; exact h2, by (try dsimp only); rw [L]; exact h3, h4, h5, h6, fun d m => ?_, fun k m => ?_, fun k u v => ?_, E.1, E.2.1, E.2.2⟩
      · rcases a3 d m with q | q
        · rw [q]; have w := h7 p a1; exact ⟨w.1, fun o => ⟨(w.2 o).1, (w.2 o).2.1, ny⟩⟩
        · exact h7 d q.1
      · obtain ⟨d, d1, d2⟩ := h8 k m; by_cases q : d.slot = i % s.cap
        · exact ⟨_, a6, by rw [← d2, q]; exact a0⟩
        · exact ⟨d, a7 d d1 q, d2⟩
      · obtain ⟨d, d1, d2, d3⟩ := h9 k u v; by_cases q : d.slot = i % s.cap
        · have := mf _ h2 d d1; rw [q, g] at this; cases this; exact ⟨_, a6, d2, d3⟩
        · exact ⟨d, a7 d d1 q, d2, d3⟩
    · exact absurd e.symm nx
theorem md (a b c : Nat) (h : a < b) (g : b - a < c) : a % c ≠ b % c := fun e => by
  have := Nat.sub_mod_eq_zero_of_mod_eq e.symm; rw [Nat.mod_eq_of_lt g] at this; omega
theorem rv (s : PrbState) (h : K s) (n t r : Nat) (t1 : s.tailId ≤ t) (t2 : t ≤ s.headId) (t3 : s.headId + 1 - t ≤ s.cap) : K { s with descs := setSlot (s.headId % s.cap) (fun d => { d with occupied := true, descId := s.headId, state := .reserved, dataLen := n }) s.descs, headId := s.headId + 1, tailId := t, reserveCount := s.reserveCount + 1, recycleCount := r } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ha, hb, hc⟩ := h; have M := Nat.mod_lt s.headId h1
  obtain ⟨p, p1, p2⟩ := h8 _ M; have g := mf _ h2 p p1; rw [p2] at g
  obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku (s.headId % s.cap) (fun d => { d with occupied := true, descId := s.headId, state := .reserved, dataLen := n }) _ p g h2 rfl
  have L : (setSlot (s.headId % s.cap) (fun d => { d with occupied := true, descId := s.headId, state := .reserved, dataLen := n }) s.descs).length = s.descs.length := by have := congrArg List.length a2; simpa using this
  have c1 := a4 (A .reserved); have c2 := a4 (A .committed); have c3 := a4 (A .finalized)
  have k1 : A .reserved { p with occupied := true, descId := s.headId, state := .reserved, dataLen := n } = 1 := rfl
  have k2 : A .committed { p with occupied := true, descId := s.headId, state := .reserved, dataLen := n } = 0 := rfl
  have k3 : A .finalized { p with occupied := true, descId := s.headId, state := .reserved, dataLen := n } = 0 := rfl
  (try dsimp only at c1 c2 c3); rw [k1] at c1; rw [k2] at c2; rw [k3] at c3
  refine ⟨h1, by (try dsimp only); rw [a2]; exact h2, by (try dsimp only); rw [L]; exact h3, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, fun d m => ?_, fun k m => ?_, fun k u v => ?_, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega⟩
  · rcases a3 d m with q | q
    · rw [q]; exact ⟨(h7 p a1).1, fun _ => ⟨Nat.lt_succ_self _, a0.symm, fun k => (by cases k)⟩⟩
    · have w := h7 d q.1; exact ⟨w.1, fun o => ⟨Nat.lt_succ_of_lt (w.2 o).1, (w.2 o).2⟩⟩
  · obtain ⟨d, d1, d2⟩ := h8 k m; by_cases q : d.slot = s.headId % s.cap
    · exact ⟨_, a6, by rw [← d2, q]; exact a0⟩
    · exact ⟨d, a7 d d1 q, d2⟩
  · (try dsimp only at u v); by_cases z : k = s.headId
    · exact ⟨_, a6, rfl, z.symm⟩
    · obtain ⟨d, d1, d2, d3⟩ := h9 k (by omega) (by omega); refine ⟨d, a7 d d1 ?_, d2, d3⟩; rw [← ((h7 d d1).2 d2).2.1, d3]; exact md _ _ _ (by omega) (by omega)
theorem sk (s : PrbState) (o : PrbOp) (h : K s) : K (stepPrb s o) := by
  cases o with
  | reserve n =>
    simp only [stepPrb]; split
    · exact h
    · split
      · rename_i z; have z : s.headId - s.tailId = s.cap := by simpa using z
        split
        · exact h
        · have := h.1; exact rv s h n _ _ (Nat.le_succ _) (by omega) (by omega)
      · rename_i z; have z : s.headId - s.tailId ≠ s.cap := by simpa using z
        have := h.2.2.2.1; have := h.2.2.2.2.1; exact rv s h n _ _ (Nat.le_refl _) (by omega) (by omega)
  | commit i =>
    simp only [stepPrb]; split
    · exact h
    · rename_i z; simp only [bne, bq, Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] at z
      exact st s h i _ .committed z (by decide) (by decide) _ _ _ _ (fun a b d a' b' d' u v w x y k => by simp only [reduceCtorEq, if_true, if_false] at u v w; omega)
  | finalize i =>
    simp only [stepPrb]; split
    · exact h
    · rename_i z; simp only [bne, bq, Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] at z
      exact st s h i _ .finalized z (by decide) (by decide) _ _ _ _ (fun a b d a' b' d' u v w x y k => by simp only [reduceCtorEq, if_true, if_false] at u v w; omega)
  | makeReusable i =>
    simp only [stepPrb]; split
    · exact h
    · rename_i z; simp only [bne, bq, Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] at z
      exact st s h i _ .reusable z (by decide) (by decide) _ _ _ _ (fun a b d a' b' d' u v w x y k => by simp only [reduceCtorEq, if_true, if_false] at u v w; omega)
theorem iz (x : DescState) (h : x ≠ .miss) (l : List Nat) : cn (A x) (l.map (fun i => { slot := i, occupied := false, descId := 0, state := .miss, dataLen := 0 })) = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, cn, ih, A]; rw [if_neg (Ne.symm h)]
theorem ini (c : Nat) (h : c > 0) : K (initPrb c) := by
  refine ⟨h, ?_, by simp [initPrb, initDescs], Nat.le_refl _, Nat.zero_le _, rfl, fun d m => ?_, fun i m => ?_, fun i a b => absurd b (Nat.not_lt_zero _), ?_, ?_, ?_⟩
  · simp only [initPrb, initDescs]; rw [List.map_map]; refine (nd _).2 ?_; exact (List.map_id (List.range c)).symm ▸ List.nodup_range
  · obtain ⟨i, m, q⟩ := List.mem_map.1 m; rw [← q]; exact ⟨List.mem_range.1 m, fun k => (by cases k)⟩
  · exact ⟨_, List.mem_map.2 ⟨i, List.mem_range.2 m, rfl⟩, rfl⟩
  · exact Nat.le_of_eq ((Nat.zero_add _).trans (iz .reserved (by decide) _))
  · exact Nat.le_of_eq ((Nat.zero_add _).trans (iz .committed (by decide) _))
  · exact Nat.le_of_eq ((Nat.zero_add _).trans (iz .finalized (by decide) _))
theorem V (ops : List PrbOp) (s : PrbState) (h : K s) : ValidPrb (runPrb s ops) := by
  induction ops generalizing s with
  | nil => exact kv s h
  | cons o r ih => exact ih _ (sk s o h)
theorem c1 (s : PrbState) (i : Nat) (h : ValidPrb s) (g : i ≥ s.headId) : getDescState s i = .miss := by
  have h1 := h.1; simp only [getDescState]; rw [if_neg (by simp; omega)]; obtain ⟨d, d1, d2, d3⟩ := h.2.2.2.2.2.2.2.2.1 (i % s.cap) (Nat.mod_lt _ h1); rw [d1]; dsimp only
  rw [if_neg]; simp only [Bool.and_eq_true, beq_iff_eq]; intro k; have := (d3 k.1).1; omega
--nostep
--nohint NoDupNat
--nohint bq
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint cn
--nohint ca
--nohint uo
--nohint ku
--nohint mf
--nohint A
--nohint D
--nohint K
--nohint kv
--nohint st
--nohint md
--nohint rv
--nohint sk
--nohint iz
--nohint ini
--nohint V
--nohint c1



theorem run_ok (ops : List PrbOp) (s : PrbState) (h : ValidPrb s) (hf : False) : ValidPrb (runPrb s ops) := hf.elim

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i a; exact V _ _ (ini _ a)
  · rename_i a b; exact c1 _ _ a b
  · grind [ValidPrb, stepPrb, initDescs, getSlot, setSlot, getDescState, rejPrb, getSlot_mem, getSlot_none, getSlot_isNone, setSlot_len_le, setSlot_len_eq, getSlot_gs, getSlot_gn, setSlot_yw, setSlot_getSlot_fs, setSlot_getSlot_fo, getSlot_pk]
  · (simp_all [initDescs, getSlot, setSlot, getDescState, initPrb, rejPrb, stepPrb, runPrb, ValidPrb, prbWitness, getSlot_mem, getSlot_none, getSlot_isNone, setSlot_len_le, setSlot_len_eq, getSlot_gs, getSlot_gn, setSlot_yw, setSlot_getSlot_fs, setSlot_getSlot_fo, getSlot_pk]; done)
  · (simp_all [initDescs, getSlot, setSlot, getDescState, initPrb, rejPrb, stepPrb, runPrb, ValidPrb, prbWitness, getSlot_mem, getSlot_none, getSlot_isNone, setSlot_len_le, setSlot_len_eq, getSlot_gs, getSlot_gn, setSlot_yw, setSlot_getSlot_fs, setSlot_getSlot_fo, getSlot_pk]; done)
  · (simp_all [initDescs, getSlot, setSlot, getDescState, initPrb, rejPrb, stepPrb, runPrb, ValidPrb, prbWitness, getSlot_mem, getSlot_none, getSlot_isNone, setSlot_len_le, setSlot_len_eq, getSlot_gs, getSlot_gn, setSlot_yw, setSlot_getSlot_fs, setSlot_getSlot_fo, getSlot_pk]; done)
  · (simp_all [initDescs, getSlot, setSlot, getDescState, initPrb, rejPrb, stepPrb, runPrb, ValidPrb, prbWitness, getSlot_mem, getSlot_none, getSlot_isNone, setSlot_len_le, setSlot_len_eq, getSlot_gs, getSlot_gn, setSlot_yw, setSlot_getSlot_fs, setSlot_getSlot_fo, getSlot_pk]; done)
  · grind [ValidPrb, stepPrb, initDescs, getSlot, setSlot, getDescState, rejPrb, getSlot_mem, getSlot_none, getSlot_isNone, setSlot_len_le, setSlot_len_eq, getSlot_gs, getSlot_gn, setSlot_yw, setSlot_getSlot_fs, setSlot_getSlot_fo, getSlot_pk]
  · grind [ValidPrb, stepPrb, initDescs, getSlot, setSlot, getDescState, rejPrb, getSlot_mem, getSlot_none, getSlot_isNone, setSlot_len_le, setSlot_len_eq, getSlot_gs, getSlot_gn, setSlot_yw, setSlot_getSlot_fs, setSlot_getSlot_fo, getSlot_pk]
  · grind [ValidPrb, stepPrb, initDescs, getSlot, setSlot, getDescState, rejPrb, getSlot_mem, getSlot_none, getSlot_isNone, setSlot_len_le, setSlot_len_eq, getSlot_gs, getSlot_gn, setSlot_yw, setSlot_getSlot_fs, setSlot_getSlot_fo, getSlot_pk]
  · grind [ValidPrb, stepPrb, initDescs, getSlot, setSlot, getDescState, rejPrb, getSlot_mem, getSlot_none, getSlot_isNone, setSlot_len_le, setSlot_len_eq, getSlot_gs, getSlot_gn, setSlot_yw, setSlot_getSlot_fs, setSlot_getSlot_fo, getSlot_pk]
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
