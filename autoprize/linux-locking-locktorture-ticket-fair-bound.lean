/-
  AutoPrize (autoprize.org), problem linux-locking-locktorture-ticket-fair-bound
  Accepted 2026-12-31, proof id 60222, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getContender_mem (k : Nat) (l : List Contender) (e : Contender) (h : getContender k l = some e) : e ∈ l ∧ e.tid = k := by
  induction l <;> first | grind [getContender] | grind (splits := 20) [getContender, Option.isSome]
theorem getContender_none (k : Nat) (l : List Contender) (h : getContender k l = none) : ∀ e ∈ l, e.tid ≠ k := by
  induction l <;> first | grind [getContender] | grind (splits := 20) [getContender, Option.isSome]
theorem getContender_isNone (k : Nat) (l : List Contender) (h : (getContender k l).isSome = false) : getContender k l = none := by
  induction l <;> first | grind [getContender, Option.isSome] | grind (splits := 20) [getContender, Option.isSome, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getContender_gs (tid : Nat) (l : List Contender) (x : Contender) (h : getContender tid l = some x) : x ∈ l ∧ (x.tid == tid) := by
  induction l <;> first | grind [getContender] | grind (splits := 20) [getContender, Option.isSome]
theorem getContender_gn (tid : Nat) (l : List Contender) (h : getContender tid l = none) : ∀ x ∈ l, ¬(x.tid == tid) := by
  induction l <;> first | grind [getContender] | grind (splits := 20) [getContender, Option.isSome]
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
theorem NoDupNat_tid_ap_id (a : Contender) (l : List Contender) (h : NoDupNat (l.map (·.tid))) (h2 : ∀ x ∈ l, x.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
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
theorem NoDupNat_Contender_tid_uq_hh (l : List Contender) (hn : NoDupNat (l.map (·.tid))) (x y : Contender) (hx : x ∈ l) (hy : y ∈ l) (e : x.tid = y.tid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_Contender_tid_ax_hh (l : List Contender) (a : Contender) (hn : NoDupNat (l.map (·.tid))) (h : ∀ y ∈ l, y.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem getContender_pk_hh (tid0 : Nat) (l : List Contender) (e : Contender) (h : getContender tid0 l = some e) : e ∈ l ∧ (e.tid == tid0) := by
  induction l generalizing e with
  | nil => simp [getContender] at h
  | cons a0 t ih => first | grind [getContender] | (simp only [getContender] at h; (repeat' split at h) <;> grind)
grind_pattern getContender_pk_hh => getContender tid0 l, some e
theorem getContender_pk (tid0 : Nat) (l : List Contender) (e : Contender) (h : getContender tid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getContender] at h
  | cons a0 t ih => first | grind [getContender] | (simp only [getContender] at h; (repeat' split at h) <;> grind)
--auto
theorem nn (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp only [NoDupNat, List.nodup_cons, ih]
theorem be (a b : LockStatus) : (a == b) = true ↔ a = b := by cases a <;> cases b <;> simp <;> rfl
theorem uq (l : List Contender) (n : (l.map (·.tid)).Nodup) (x y : Contender) (hx : x ∈ l) (hy : y ∈ l) (e : x.tid = y.tid) : x = y := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at n; rcases List.mem_cons.1 hx with p | p <;> rcases List.mem_cons.1 hy with q | q
    · rw [p, q]
    · subst p; exact absurd (List.mem_map.2 ⟨y, q, e.symm⟩) n.1
    · subst q; exact absurd (List.mem_map.2 ⟨x, p, e⟩) n.1
    · exact ih n.2 p q
theorem gc (i : Nat) (l : List Contender) (c : Contender) (h : getContender i l = some c) : c ∈ l ∧ c.tid = i := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [getContender] at h; split at h
                   · rename_i z; cases h; exact ⟨by simp, by simpa using z⟩
                   · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
theorem gn (i : Nat) (l : List Contender) (h : getContender i l = none) : i ∉ l.map (·.tid) := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [getContender] at h; split at h
                   · cases h
                   · rename_i z; rw [List.map_cons, List.mem_cons, not_or]; exact ⟨fun e => z (by simp [e]), ih h⟩
theorem gm (l : List Contender) (n : (l.map (·.tid)).Nodup) (c : Contender) (m : c ∈ l) : getContender c.tid l = some c := by
  cases e : getContender c.tid l with
  | none => exact absurd (List.mem_map.2 ⟨c, m, rfl⟩) (gn _ _ e)
  | some d => have q := gc _ _ _ e; rw [uq l n d c q.1 m q.2]
def J (l : List Contender) (hd tl : Nat) : Prop :=
  (l.map (·.tid)).Nodup ∧ hd ≤ tl ∧ (∀ c ∈ l, c.status = .holding → c.ticket = hd ∧ hd < tl) ∧
  (∀ c ∈ l, c.status = .waiting → hd < c.ticket ∧ c.ticket < tl) ∧
  (∀ t, hd ≤ t → t < tl → ∃ c ∈ l, c.status ≠ .idle ∧ c.ticket = t) ∧
  (∀ c1 ∈ l, ∀ c2 ∈ l, c1.status ≠ .idle → c2.status ≠ .idle → c1.ticket = c2.ticket → c1.tid = c2.tid)
theorem rg (l : List Contender) (hd tl : Nat) (h : J l hd tl) (c : Contender) (m : c ∈ l) (n : c.status ≠ .idle) : hd ≤ c.ticket ∧ c.ticket < tl := by
  cases e : c.status with
  | idle => exact absurd e n
  | waiting => have := h.2.2.2.1 c m e; omega
  | holding => have := h.2.2.1 c m e; omega
theorem al (c : Contender) (l : List Contender) (n : l.Nodup) (h : ∀ x ∈ l, x = c) (m : c ∈ l) : l.length = 1 := by
  cases l with
  | nil => cases m
  | cons a t => cases t with
    | nil => rfl
    | cons b u => rw [List.nodup_cons] at n; exact absurd (show a ∈ b :: u by rw [h a (by simp), ← h b (by simp)]; simp) n.1
theorem ln (l : List Contender) (n : (l.map (·.tid)).Nodup) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih => rw [List.map_cons, List.nodup_cons] at n; exact List.nodup_cons.2 ⟨fun m => n.1 (List.mem_map.2 ⟨a, m, rfl⟩), ih n.2⟩
theorem hc (l : List Contender) (hd tl : Nat) (h : J l hd tl) : countHolding l = if hd < tl then 1 else 0 := by
  unfold countHolding; split
  · rename_i c; obtain ⟨x, m, n, e⟩ := h.2.2.2.2.1 hd (Nat.le_refl _) c
    have z : x.status = .holding := by
      cases q : x.status with
      | idle => exact absurd q n
      | waiting => have := h.2.2.2.1 x m q; omega
      | holding => rfl
    refine al x _ ((ln l h.1).filter _) (fun y my => ?_) (List.mem_filter.2 ⟨m, (be _ _).2 z⟩)
    have my := List.mem_filter.1 my; have w := (be _ _).1 my.2
    exact uq l h.1 y x my.1 m (h.2.2.2.2.2 y my.1 x m (by rw [w]; simp) n ((h.2.2.1 y my.1 w).1.trans e.symm))
  · rename_i c; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro x m q; exact c (h.2.2.1 x m ((be _ _).1 q)).2
theorem hw (l : List Contender) : countHolding l + countWaiting l = (l.filter (fun c => c.status != .idle)).length := by
  unfold countHolding countWaiting; induction l with
  | nil => rfl
  | cons a t ih => simp only [List.filter_cons]; cases a.status <;> simp only [show (LockStatus.idle == LockStatus.holding) = false from rfl, show (LockStatus.idle == LockStatus.waiting) = false from rfl, show (LockStatus.idle != LockStatus.idle) = false from rfl, show (LockStatus.waiting == LockStatus.holding) = false from rfl, show (LockStatus.waiting == LockStatus.waiting) = true from rfl, show (LockStatus.waiting != LockStatus.idle) = true from rfl, show (LockStatus.holding == LockStatus.holding) = true from rfl, show (LockStatus.holding == LockStatus.waiting) = false from rfl, show (LockStatus.holding != LockStatus.idle) = true from rfl, if_true, Bool.false_eq_true, if_false, List.length_cons] <;> omega
theorem pn (l : List Contender) (n : l.Nodup) (h : ∀ x ∈ l, ∀ y ∈ l, x.ticket = y.ticket → x = y) : (l.map (·.ticket)).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at n; rw [List.map_cons, List.nodup_cons]; refine ⟨fun m => ?_, ih n.2 (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    obtain ⟨y, my, e⟩ := List.mem_map.1 m; exact n.1 (h a (by simp) y (List.mem_cons_of_mem _ my) e.symm ▸ my)
theorem ni (c : Contender) : (c.status != .idle) = true ↔ c.status ≠ .idle := by cases c.status <;> simp <;> rfl
theorem hl (l : List Contender) (hd tl : Nat) (h : J l hd tl) : tl - hd = countHolding l + countWaiting l := by
  rw [hw]; have p : ((l.filter (fun c => c.status != .idle)).map (·.ticket)).Perm (List.range' hd (tl - hd)) := by
    refine (List.perm_ext_iff_of_nodup (pn _ ((ln l h.1).filter _) (fun x hx y hy e => ?_)) List.nodup_range').2 (fun t => ?_)
    · have hx := List.mem_filter.1 hx; have hy := List.mem_filter.1 hy
      exact uq l h.1 x y hx.1 hy.1 (h.2.2.2.2.2 x hx.1 y hy.1 ((ni _).1 hx.2) ((ni _).1 hy.2) e)
    · rw [List.mem_map, List.mem_range'_1]; constructor
      · rintro ⟨x, m, e⟩; have m := List.mem_filter.1 m; have := rg l hd tl h x m.1 ((ni _).1 m.2); omega
      · intro m; obtain ⟨x, a, b, c⟩ := h.2.2.2.2.1 t m.1 (by omega); exact ⟨x, List.mem_filter.2 ⟨a, (ni _).2 b⟩, c⟩
  have := p.length_eq; rw [List.length_map, List.length_range'] at this; exact this.symm
theorem vj (s : TicketLockState) (h : ValidTicketLock s) : J s.contenders s.head s.tail := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨(nn _).1 h1, h2, fun c m e => ⟨h6 c m e, ?_⟩, h7, h8, h9⟩
  have : 0 < countHolding s.contenders := List.length_pos_of_mem (List.mem_filter.2 ⟨m, (be _ _).2 e⟩)
  rw [h4] at this; split at this
  · assumption
  · omega
theorem jv (s : TicketLockState) (h : J s.contenders s.head s.tail) (e : s.totalAcquires = s.totalReleases + if s.head < s.tail then 1 else 0) : ValidTicketLock s :=
  ⟨(nn _).2 h.1, h.2.1, hl _ _ _ h, hc _ _ _ h, by rw [hc _ _ _ h]; exact e, fun c m e => (h.2.2.1 c m e).1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
theorem mt (G : Contender → Contender) (hG : ∀ x, (G x).tid = x.tid) (l : List Contender) : (l.map G).map (·.tid) = l.map (·.tid) := by
  rw [List.map_map]; exact List.map_congr_left (fun x _ => hG x)
def G1 (s : TicketLockState) (tid : Nat) : Contender → Contender := (fun x => if x.tid == tid then if (s.tail == s.head) then { x with status := .holding, ticket := s.tail, acqCount := x.acqCount + 1 } else { x with status := .waiting, ticket := s.tail } else x)
def G2 (s : TicketLockState) (tid : Nat) : Contender → Contender := (fun x => if x.tid == tid then { x with status := .idle } else if (decide (s.head + 1 < s.tail)) && x.status == .waiting && x.ticket == s.head + 1 then { x with status := .holding, acqCount := x.acqCount + 1 } else x)
theorem g1 (s : TicketLockState) (i : Nat) (x : Contender) : (G1 s i x).tid = x.tid ∧ (x.tid = i → (G1 s i x).ticket = s.tail ∧ ((s.tail = s.head ∧ (G1 s i x).status = .holding) ∨ (s.tail ≠ s.head ∧ (G1 s i x).status = .waiting))) ∧ (x.tid ≠ i → G1 s i x = x) := by
  unfold G1; by_cases c : x.tid = i
  · rw [if_pos (by simpa using c)]; by_cases d : s.tail = s.head
    · rw [if_pos (by simpa using d)]; exact ⟨rfl, fun _ => ⟨rfl, Or.inl ⟨d, rfl⟩⟩, fun n => absurd c n⟩
    · rw [if_neg (by simpa using d)]; exact ⟨rfl, fun _ => ⟨rfl, Or.inr ⟨d, rfl⟩⟩, fun n => absurd c n⟩
  · rw [if_neg (by simpa using c)]; exact ⟨rfl, fun n => absurd n c, fun _ => rfl⟩
theorem g2 (s : TicketLockState) (i : Nat) (x : Contender) : (G2 s i x).tid = x.tid ∧ (G2 s i x).ticket = x.ticket ∧ (x.tid = i → (G2 s i x).status = .idle) ∧ (x.tid ≠ i → (s.head + 1 < s.tail ∧ x.status = .waiting ∧ x.ticket = s.head + 1 → (G2 s i x).status = .holding) ∧ (¬ (s.head + 1 < s.tail ∧ x.status = .waiting ∧ x.ticket = s.head + 1) → G2 s i x = x)) := by
  unfold G2; by_cases c : x.tid = i
  · rw [if_pos (by simpa using c)]; exact ⟨rfl, rfl, fun _ => rfl, fun n => absurd c n⟩
  · rw [if_neg (by simpa using c)]; by_cases d : s.head + 1 < s.tail ∧ x.status = .waiting ∧ x.ticket = s.head + 1
    · rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq, be, beq_iff_eq]; exact ⟨⟨d.1, d.2.1⟩, d.2.2⟩)]; exact ⟨rfl, rfl, fun n => absurd n c, fun _ => ⟨fun _ => rfl, fun n => absurd d n⟩⟩
    · rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq, be, beq_iff_eq]; exact fun z => d ⟨z.1.1, z.1.2, z.2⟩)]; exact ⟨rfl, rfl, fun n => absurd n c, fun _ => ⟨fun n => absurd n d, fun _ => rfl⟩⟩
theorem j1 (s : TicketLockState) (h : J s.contenders s.head s.tail) (i : Nat) (c : Contender) (e : getContender i s.contenders = some c) (z : c.status = .idle) : J (s.contenders.map (G1 s i)) s.head (s.tail + 1) := by
  have q := gc _ _ _ e; have O : ∀ x ∈ s.contenders, x.status ≠ .idle → x.tid ≠ i := fun x m n y => n (by rw [uq _ h.1 x c m q.1 (y.trans q.2.symm)]; exact z)
  refine ⟨by rw [mt _ (fun x => (g1 s i x).1)]; exact h.1, Nat.le_succ_of_le h.2.1, ?_, ?_, ?_, ?_⟩
  · intro y m a; obtain ⟨x, mz, r⟩ := List.mem_map.1 m; subst r; clear m; have m := mz; have g := g1 s i x; have := h.2.1
    by_cases d : x.tid = i
    · have g := g.2.1 d; rcases g.2 with w | w
      · rw [g.1]; omega
      · rw [w.2] at a; cases a
    · rw [g.2.2 d] at a ⊢; have := h.2.2.1 x m a; omega
  · intro y m a; obtain ⟨x, mz, r⟩ := List.mem_map.1 m; subst r; clear m; have m := mz; have g := g1 s i x; have := h.2.1
    by_cases d : x.tid = i
    · have g := g.2.1 d; rcases g.2 with w | w
      · rw [w.2] at a; cases a
      · rw [g.1]; omega
    · rw [g.2.2 d] at a ⊢; have := h.2.2.2.1 x m a; omega
  · intro t a b; by_cases d : t = s.tail
    · have g := (g1 s i c).2.1 q.2; refine ⟨_, List.mem_map.2 ⟨c, q.1, rfl⟩, ?_, g.1.trans d.symm⟩
      rcases g.2 with w | w <;> rw [w.2] <;> simp
    · obtain ⟨x, m, n, r⟩ := h.2.2.2.2.1 t a (by omega); exact ⟨x, List.mem_map.2 ⟨x, m, (g1 s i x).2.2 (O x m n)⟩, n, r⟩
  · intro y1 m1 y2 m2 n1 n2 t; obtain ⟨x1, m1z, r⟩ := List.mem_map.1 m1; subst r; clear m1; have m1 := m1z; obtain ⟨x2, m2z, r⟩ := List.mem_map.1 m2; subst r; clear m2; have m2 := m2z
    have a := g1 s i x1; have b := g1 s i x2; rw [a.1, b.1]
    by_cases d1 : x1.tid = i <;> by_cases d2 : x2.tid = i
    · rw [d1, d2]
    · rw [(a.2.1 d1).1, b.2.2 d2] at t; rw [b.2.2 d2] at n2; have := rg _ _ _ h x2 m2 n2; omega
    · rw [(b.2.1 d2).1, a.2.2 d1] at t; rw [a.2.2 d1] at n1; have := rg _ _ _ h x1 m1 n1; omega
    · rw [a.2.2 d1] at t n1; rw [b.2.2 d2] at t n2; exact h.2.2.2.2.2 x1 m1 x2 m2 n1 n2 t
theorem j2 (s : TicketLockState) (h : J s.contenders s.head s.tail) (i : Nat) (c : Contender) (e : getContender i s.contenders = some c) (z : c.status = .holding) : J (s.contenders.map (G2 s i)) (s.head + 1) s.tail := by
  have q := gc _ _ _ e; have u := h.2.2.1 c q.1 z
  have O : ∀ x ∈ s.contenders, x.tid ≠ i → x.status ≠ .holding := fun x m n y => n ((h.2.2.2.2.2 x m c q.1 (by rw [y]; simp) (by rw [z]; simp) ((h.2.2.1 x m y).1.trans u.1.symm)).trans q.2)
  have N : ∀ x ∈ s.contenders, (G2 s i x).status ≠ .idle → x.tid ≠ i ∧ x.status ≠ .idle := by
    intro x m n; have g := g2 s i x; have d : x.tid ≠ i := fun d => n (g.2.2.1 d); refine ⟨d, fun y => ?_⟩
    exact n (by rw [(g.2.2.2 d).2 (fun k => by rw [y] at k; cases k.2.1)]; exact y)
  refine ⟨by rw [mt _ (fun x => (g2 s i x).1)]; exact h.1, u.2, ?_, ?_, ?_, ?_⟩
  · intro y m a; obtain ⟨x, mz, r⟩ := List.mem_map.1 m; subst r; clear m; have m := mz; have g := g2 s i x; have n := N x m (by rw [a]; simp)
    by_cases d : s.head + 1 < s.tail ∧ x.status = .waiting ∧ x.ticket = s.head + 1
    · exact ⟨g.2.1.trans d.2.2, d.1⟩
    · rw [(g.2.2.2 n.1).2 d] at a; exact absurd a (O x m n.1)
  · intro y m a; obtain ⟨x, mz, r⟩ := List.mem_map.1 m; subst r; clear m; have m := mz; have g := g2 s i x; have n := N x m (by rw [a]; simp)
    by_cases d : s.head + 1 < s.tail ∧ x.status = .waiting ∧ x.ticket = s.head + 1
    · rw [(g.2.2.2 n.1).1 d] at a; cases a
    · rw [(g.2.2.2 n.1).2 d] at a ⊢; have w := h.2.2.2.1 x m a
      have : x.ticket ≠ s.head + 1 := fun k => d ⟨by omega, a, k⟩
      omega
  · intro t a b; obtain ⟨x, m, n, r⟩ := h.2.2.2.2.1 t (by omega) b; have g := g2 s i x
    have d : x.tid ≠ i := fun d => by have := uq _ h.1 x c m q.1 (d.trans q.2.symm); subst this; omega
    refine ⟨_, List.mem_map.2 ⟨x, m, rfl⟩, ?_, g.2.1.trans r⟩
    by_cases k : s.head + 1 < s.tail ∧ x.status = .waiting ∧ x.ticket = s.head + 1
    · rw [(g.2.2.2 d).1 k]; simp
    · rw [(g.2.2.2 d).2 k]; exact n
  · intro y1 m1 y2 m2 n1 n2 t; obtain ⟨x1, m1z, r⟩ := List.mem_map.1 m1; subst r; clear m1; have m1 := m1z; obtain ⟨x2, m2z, r⟩ := List.mem_map.1 m2; subst r; clear m2; have m2 := m2z
    have a := g2 s i x1; have b := g2 s i x2; rw [a.1, b.1]; rw [a.2.1, b.2.1] at t
    exact h.2.2.2.2.2 x1 m1 x2 m2 (N x1 m1 n1).2 (N x2 m2 n2).2 t
theorem j0 (s : TicketLockState) (h : J s.contenders s.head s.tail) (i : Nat) (e : i ∉ s.contenders.map (·.tid)) : J (s.contenders ++ [{ tid := i, status := .idle, ticket := 0, acqCount := 0 }]) s.head s.tail := by
  have M : ∀ x ∈ s.contenders ++ [({ tid := i, status := .idle, ticket := 0, acqCount := 0 } : Contender)], x.status ≠ .idle → x ∈ s.contenders := fun x m n => (List.mem_append.1 m).resolve_right (fun g => n (by rw [List.mem_singleton.1 g]))
  refine ⟨?_, h.2.1, fun x m a => h.2.2.1 x (M x m (by rw [a]; simp)) a, fun x m a => h.2.2.2.1 x (M x m (by rw [a]; simp)) a, fun t a b => ?_, fun x m y k a b => h.2.2.2.2.2 x (M x m a) y (M y k b) a b⟩
  · rw [List.map_append, List.map_cons, List.map_nil, (List.perm_append_singleton _ _).nodup_iff, List.nodup_cons]; exact ⟨e, h.1⟩
  · obtain ⟨x, m, r⟩ := h.2.2.2.2.1 t a b; exact ⟨x, List.mem_append.2 (Or.inl m), r⟩
theorem ea (s : TicketLockState) (h : ValidTicketLock s) : s.totalAcquires = s.totalReleases + if s.head < s.tail then 1 else 0 := by rw [← h.2.2.2.1]; exact h.2.2.2.2.1
theorem nb (a b : LockStatus) (h : ¬ (a != b) = true) : a = b := by cases a <;> cases b <;> first | rfl | exact (h rfl).elim
theorem step_ok (s : TicketLockState) (op : LockOp) (h : ValidTicketLock s) : ValidTicketLock (stepLock s op) := by
  have j := vj s h; have E := ea s h; have l := j.2.1; cases op with
  | register i =>
    simp only [stepLock]; split
    · exact h
    · rename_i c; refine jv _ (j0 s j i (gn _ _ ?_)) E; cases e : getContender i s.contenders with
      | none => rfl
      | some x => rw [e] at c; exact (c rfl).elim
  | requestLock i =>
    simp only [stepLock]; split
    · exact h
    · rename_i c e; split
      · exact h
      · rename_i z; refine jv _ (j1 s j i c e (nb _ _ z)) ?_
        show s.totalAcquires + (if (s.tail == s.head) = true then 1 else 0) = s.totalReleases + if s.head < s.tail + 1 then 1 else 0
        rw [E, if_pos (show s.head < s.tail + 1 by omega)]; by_cases k : s.tail = s.head
        · have k' : (s.tail == s.head) = true := by simpa using k
          rw [if_pos k', if_neg (show ¬ s.head < s.tail by omega)]
        · have k' : ¬ (s.tail == s.head) = true := by simpa using k
          rw [if_neg k', if_pos (show s.head < s.tail by omega)]
  | releaseLock i =>
    simp only [stepLock]; split
    · exact h
    · rename_i c e; split
      · exact h
      · rename_i z; have z := nb _ _ z; refine jv _ (j2 s j i c e z) ?_
        have u := (j.2.2.1 c (gc _ _ _ e).1 z).2; rw [if_pos u] at E
        show s.totalAcquires + (if s.head + 1 < s.tail then 1 else 0) = s.totalReleases + 1 + if s.head + 1 < s.tail then 1 else 0
        omega
theorem mo (s : TicketLockState) (op : LockOp) : s.head ≤ (stepLock s op).head ∧ s.tail ≤ (stepLock s op).tail ∧ s.totalReleases ≤ (stepLock s op).totalReleases := by
  cases op <;> simp only [stepLock] <;> repeat' split
  all_goals (refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> omega)
theorem mr (ops : List LockOp) : ∀ s : TicketLockState, s.head ≤ (runLock s ops).head ∧ s.tail ≤ (runLock s ops).tail ∧ s.totalReleases ≤ (runLock s ops).totalReleases := by
  induction ops with
  | nil => exact fun s => ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | cons a t ih => intro s; have p := mo s a; have q := ih (stepLock s a); exact ⟨Nat.le_trans p.1 q.1, Nat.le_trans p.2.1 q.2.1, Nat.le_trans p.2.2 q.2.2⟩
theorem fw (s : TicketLockState) (h : ValidTicketLock s) (a c : Contender) (ma : a ∈ s.contenders) (mc : c ∈ s.contenders) (ha : a.status = .holding) (hc : c.status = .waiting) : ∃ c', getContender c.tid (stepLock s (.releaseLock a.tid)).contenders = some c' ∧ (waitTurns s c = 1 → c'.status = .holding) ∧ (1 < waitTurns s c → c'.status = .waiting ∧ waitTurns (stepLock s (.releaseLock a.tid)) c' + 1 = waitTurns s c) := by
  have j := vj s h; have e := gm _ j.1 a ma
  have q : (stepLock s (.releaseLock a.tid)).contenders = s.contenders.map (G2 s a.tid) ∧ (stepLock s (.releaseLock a.tid)).head = s.head + 1 := by
    simp only [stepLock, e, ha]; exact ⟨rfl, rfl⟩
  have J2 := j2 s j _ a e ha; have g := g2 s a.tid c; have w := j.2.2.2.1 c mc hc
  have d : c.tid ≠ a.tid := fun d => by have := uq _ j.1 c a mc ma d; subst this; rw [ha] at hc; cases hc
  refine ⟨G2 s a.tid c, ?_, ?_, ?_⟩
  · rw [q.1]; have := gm _ J2.1 _ (List.mem_map.2 ⟨c, mc, rfl⟩); rwa [g.1] at this
  · intro y; simp only [waitTurns] at y; exact (g.2.2.2 d).1 ⟨by omega, hc, by omega⟩
  · intro y; simp only [waitTurns] at y ⊢; rw [q.2, g.2.1]; have k := (g.2.2.2 d).2 (fun k => by omega); exact ⟨by rw [k]; exact hc, by omega⟩
--nohint nn
--nohint be
--nohint uq
--nohint gc
--nohint gn
--nohint gm
--nohint J
--nohint rg
--nohint al
--nohint ln
--nohint hc
--nohint hw
--nohint pn
--nohint ni
--nohint hl
--nohint vj
--nohint jv
--nohint mt
--nohint G1
--nohint G2
--nohint g1
--nohint g2
--nohint j1
--nohint j2
--nohint j0
--nohint ea
--nohint nb
--nohint mo
--nohint mr
--nohint fw



theorem run_ok (ops : List LockOp) : ∀ s, ValidTicketLock s → ValidTicketLock (runLock s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidTicketLock (initTicketLock ) := by
  first | (simp [ValidTicketLock, initTicketLock, NoDupNat, getContender, countHolding, countWaiting, waitTurns, getContender_mem, getContender_none, getContender_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getContender_gs, getContender_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, getContender_pk]; done) | grind [ValidTicketLock, initTicketLock, NoDupNat, getContender, countHolding, countWaiting, waitTurns, getContender_mem, getContender_none, getContender_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getContender_gs, getContender_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, getContender_pk] | (simp [ValidTicketLock, initTicketLock, NoDupNat, getContender, countHolding, countWaiting, waitTurns, getContender_mem, getContender_none, getContender_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getContender_gs, getContender_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, getContender_pk]; omega)
theorem reach_ok  (ops : List LockOp) : ValidTicketLock (runLock (initTicketLock ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runLock (initTicketLock ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTicketLock, initTicketLock, NoDupNat, getContender, countHolding, countWaiting, waitTurns, getContender_mem, getContender_none, getContender_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getContender_gs, getContender_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, getContender_pk]; done) | grind [ValidTicketLock, initTicketLock, NoDupNat, getContender, countHolding, countWaiting, waitTurns, getContender_mem, getContender_none, getContender_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getContender_gs, getContender_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, getContender_pk] | (simp [ValidTicketLock, initTicketLock, NoDupNat, getContender, countHolding, countWaiting, waitTurns, getContender_mem, getContender_none, getContender_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getContender_gs, getContender_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, getContender_pk]; omega))
  · grind [ValidTicketLock, stepLock, NoDupNat, getContender, countHolding, countWaiting, waitTurns, getContender_mem, getContender_none, getContender_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getContender_gs, getContender_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, getContender_pk]
  · grind [ValidTicketLock, stepLock, NoDupNat, getContender, countHolding, countWaiting, waitTurns, getContender_mem, getContender_none, getContender_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getContender_gs, getContender_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, getContender_pk]
  · grind [ValidTicketLock, stepLock, NoDupNat, getContender, countHolding, countWaiting, waitTurns, getContender_mem, getContender_none, getContender_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getContender_gs, getContender_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, getContender_pk]
  · rename_i s c h m e; have j := vj s h; have w := j.2.2.2.1 c m e; have a := hl _ _ _ j; rw [hw] at a; have b := List.length_filter_le (fun c : Contender => c.status != .idle) s.contenders
    simp only [waitTurns]; omega
  · rename_i s a c h ma mc ha hc s'; exact fw s h a c ma mc ha hc
  · exact (mr _ _).1
  · exact (mr _ _).2.1
  · exact (mr _ _).2.2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
