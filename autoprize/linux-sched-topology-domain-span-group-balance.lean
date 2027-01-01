/-
  AutoPrize (autoprize.org), problem linux-sched-topology-domain-span-group-balance
  Accepted 2026-12-31, proof id 60876, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem mapDomainAt_length (k : Nat) (fn : SchedDomain → SchedDomain) (l : List SchedDomain) : (mapDomainAt k fn l).length = l.length := by
  induction l <;> first | grind [mapDomainAt] | grind (splits := 20) [mapDomainAt, Option.isSome]
theorem SpanNested_st (a : SchedDomain) (l : List SchedDomain) (h : SpanNested (a :: l)) : SpanNested l := by
  induction l <;> first | grind [SpanNested] | grind (splits := 20) [SpanNested, Option.isSome]
theorem ExecFlagMonotone_so (a : SchedDomain) (l : List SchedDomain) : ExecFlagMonotone (a :: l) ↔ (∀ x ∈ l, ((x.flags &&& sdBalanceExec) ≠ 0 → (a.flags &&& sdBalanceExec) ≠ 0)) ∧ ExecFlagMonotone l := by
  induction l generalizing a <;> first | grind [ExecFlagMonotone] | grind (splits := 20) [ExecFlagMonotone, Option.isSome]
theorem ExecFlagMonotone_st (a : SchedDomain) (l : List SchedDomain) (h : ExecFlagMonotone (a :: l)) : ExecFlagMonotone l := by
  induction l <;> first | grind [ExecFlagMonotone] | grind (splits := 20) [ExecFlagMonotone, Option.isSome]
theorem ExecFlagMonotone_sa (b : SchedDomain) (l : List SchedDomain) (h : ExecFlagMonotone l) (h2 : ∀ x ∈ l, ((b.flags &&& sdBalanceExec) ≠ 0 → (x.flags &&& sdBalanceExec) ≠ 0)) : ExecFlagMonotone (l ++ [b]) := by
  induction l <;> first | grind [ExecFlagMonotone, ExecFlagMonotone_so] | grind (splits := 20) [ExecFlagMonotone, ExecFlagMonotone_so, Option.isSome]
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
theorem mapDomainAt_yw (lvl0 : Nat) (f0 : SchedDomain → SchedDomain) (l : List SchedDomain) (x : SchedDomain) (h : x ∈ mapDomainAt lvl0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.level = lvl0 ∧ x = f0 y := by
  induction l with
  | nil => simp [mapDomainAt] at h
  | cons a0 t ih => simp only [mapDomainAt] at h; grind
theorem mapDomainAt_yz_hh (lvl0 : Nat) (f0 : SchedDomain → SchedDomain) (l : List SchedDomain) (h : ∀ y ∈ l, y.level ≠ lvl0) : mapDomainAt lvl0 f0 l = l := by
  induction l with
  | nil => simp [mapDomainAt]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [mapDomainAt, *]
theorem mapDomainAt_level_yk_hh (lvl0 : Nat) (f0 : SchedDomain → SchedDomain) (l : List SchedDomain) (hf : ∀ y, (f0 y).level = y.level) (hn : (l.map (·.level)).Nodup) (x : SchedDomain) (h : x ∈ mapDomainAt lvl0 f0 l) : (x ∈ l ∧ x.level ≠ lvl0) ∨ ∃ y ∈ l, y.level = lvl0 ∧ x = f0 y := by
  induction l with
  | nil => simp [mapDomainAt] at h
  | cons a0 t ih => have hz := mapDomainAt_yz_hh lvl0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [mapDomainAt] at h; grind
theorem ExecFlagMonotone_pw_hh (l : List SchedDomain) : ExecFlagMonotone l ↔ l.Pairwise (fun uu vv => ((vv.flags &&& sdBalanceExec) ≠ 0 → (uu.flags &&& sdBalanceExec) ≠ 0)) := by
  induction l with
  | nil => simp [ExecFlagMonotone]
  | cons a t ih => first | (simp only [ExecFlagMonotone, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [ExecFlagMonotone]
    | cons c u =>
      simp only [ExecFlagMonotone] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem ExecFlagMonotone_sl_hh (l m : List SchedDomain) (h : m.Sublist l) (h2 : ExecFlagMonotone l) : ExecFlagMonotone m := by
  rw [ExecFlagMonotone_pw_hh] at *; exact h2.sublist h
theorem ExecFlagMonotone_tail_sq (l : List SchedDomain) (h : ExecFlagMonotone l) : ExecFlagMonotone l.tail := ExecFlagMonotone_sl_hh _ _ (List.tail_sublist _) h
theorem ExecFlagMonotone_dropLast_sq (l : List SchedDomain) (h : ExecFlagMonotone l) : ExecFlagMonotone l.dropLast := ExecFlagMonotone_sl_hh _ _ (List.dropLast_sublist _) h
--auto
def E (f : Nat) : Prop := (f &&& sdBalanceExec) ≠ 0
theorem eo (a : Nat) : E (a ||| sdBalanceExec) := by
  have : (a ||| sdBalanceExec) &&& sdBalanceExec = sdBalanceExec := by
    apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_or]; cases a.testBit i <;> cases sdBalanceExec.testBit i <;> rfl
  intro h; rw [this] at h; exact absurd h (by decide)
theorem ec (a : Nat) : (maskClear a sdBalanceExec) &&& sdBalanceExec = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [maskClear, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]; cases a.testBit i <;> cases sdBalanceExec.testBit i <;> rfl
theorem st (a b c : Nat) (h : maskSub a b = true) (k : maskSub b c = true) : maskSub a c = true := by
  simp only [maskSub, beq_iff_eq] at *; rw [← h, Nat.and_assoc, k]
theorem sf (a : Nat) : maskSub a a = true := by simp [maskSub]
theorem li (l : List SchedDomain) (k : Nat) (h : LevelsIndexed k l) : ∀ x ∈ l, x.level < k + l.length := by
  induction l generalizing k with
  | nil => intro x m; cases m
  | cons a r ih => intro x m; have := ih _ h.2; rcases List.mem_cons.1 m with m | m
                   · rw [m, h.1, List.length_cons]; omega
                   · have := this x m; rw [List.length_cons]; omega
theorem sc (a : SchedDomain) (l : List SchedDomain) (h : SpanNested (a :: l)) : SpanNested l ∧ ∀ x ∈ l, maskSub a.span x.span = true ∧ a.level < x.level := by
  induction l generalizing a with
  | nil => exact ⟨trivial, fun x m => (by cases m)⟩
  | cons b r ih => refine ⟨h.2.2, fun x m => ?_⟩; rcases List.mem_cons.1 m with m | m
                   · rw [m]; exact ⟨h.1, h.2.1⟩
                   · have := (ih b h.2.2).2 x m; exact ⟨st _ _ _ h.1 this.1, Nat.lt_trans h.2.1 this.2⟩
theorem xc (a : SchedDomain) (l : List SchedDomain) (h : ExecFlagMonotone (a :: l)) : ExecFlagMonotone l ∧ ∀ x ∈ l, E x.flags → E a.flags := by
  induction l generalizing a with
  | nil => exact ⟨trivial, fun x m => (by cases m)⟩
  | cons b r ih => refine ⟨h.2, fun x m e => ?_⟩; rcases List.mem_cons.1 m with m | m
                   · rw [m] at e; exact h.1 e
                   · exact h.1 ((ih b h.2).2 x m e)
theorem lm (f : SchedDomain → SchedDomain) (hl : ∀ d, (f d).level = d.level) (l : List SchedDomain) (k : Nat) (h : LevelsIndexed k l) : LevelsIndexed k (l.map f) := by
  induction l generalizing k with
  | nil => trivial
  | cons a r ih => exact ⟨(hl a).trans h.1, ih _ h.2⟩
theorem sm (f : SchedDomain → SchedDomain) (hl : ∀ d, (f d).level = d.level) (hs : ∀ d, (f d).span = d.span) (l : List SchedDomain) (h : SpanNested l) : SpanNested (l.map f) := by
  induction l with
  | nil => trivial
  | cons a r ih => cases r with
    | nil => trivial
    | cons b t => exact ⟨by rw [hs, hs]; exact h.1, by rw [hl, hl]; exact h.2.1, ih h.2.2⟩
theorem xm (f : SchedDomain → SchedDomain) (hf : ∀ c p : SchedDomain, c.level < p.level → (E p.flags → E c.flags) → E (f p).flags → E (f c).flags) (l : List SchedDomain) (n : SpanNested l) (h : ExecFlagMonotone l) : ExecFlagMonotone (l.map f) := by
  induction l with
  | nil => trivial
  | cons a r ih => cases r with
    | nil => trivial
    | cons b t => exact ⟨hf a b n.2.1 h.1, ih n.2.2 h.2⟩
theorem gm (f : SchedDomain → SchedDomain) (hs : ∀ d, (f d).span = d.span) (l : List SchedDomain) : getLastSpan (l.map f) = getLastSpan l := by
  induction l with
  | nil => rfl
  | cons a r ih => cases r with
    | nil => exact congrArg some (hs a)
    | cons b t => exact ih
theorem la (l : List SchedDomain) (n : SchedDomain) (k : Nat) (h : LevelsIndexed k l) (e : n.level = k + l.length) : LevelsIndexed k (l ++ [n]) := by
  induction l generalizing k with
  | nil => exact ⟨e, trivial⟩
  | cons a r ih => exact ⟨h.1, ih _ h.2 (by rw [e, List.length_cons]; omega)⟩
theorem sa (l : List SchedDomain) (n : SchedDomain) (h : SpanNested l) (k : ∀ x ∈ l, x.level < n.level) (g : ∀ p, getLastSpan l = some p → maskSub p n.span = true) : SpanNested (l ++ [n]) := by
  induction l with
  | nil => trivial
  | cons a r ih => cases r with
    | nil => exact ⟨g _ rfl, k a (by simp), trivial⟩
    | cons b t => exact ⟨h.1, h.2.1, ih h.2.2 (fun x m => k x (List.mem_cons_of_mem _ m)) g⟩
theorem xa (l : List SchedDomain) (n : SchedDomain) (h : ExecFlagMonotone l) (k : E n.flags → ∀ x ∈ l, E x.flags) : ExecFlagMonotone (l ++ [n]) := by
  induction l with
  | nil => trivial
  | cons a r ih => cases r with
    | nil => exact ⟨fun e => k e a (by simp), trivial⟩
    | cons b t => exact ⟨h.1, ih h.2 (fun e x m => k e x (List.mem_cons_of_mem _ m))⟩
theorem dl (l : List SchedDomain) (k : Nat) : (LevelsIndexed k l → LevelsIndexed k l.dropLast) ∧ (SpanNested l → SpanNested l.dropLast) ∧ (ExecFlagMonotone l → ExecFlagMonotone l.dropLast) := by
  induction l generalizing k with
  | nil => exact ⟨id, id, id⟩
  | cons a r ih => cases r with
    | nil => exact ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩
    | cons b t => refine ⟨fun h => ⟨h.1, (ih _).1 h.2⟩, fun h => ?_, fun h => ?_⟩
                  · have := (ih 0).2.1 h.2.2; cases t with
                    | nil => trivial
                    | cons c u => exact ⟨h.1, h.2.1, this⟩
                  · have := (ih 0).2.2 h.2; cases t with
                    | nil => trivial
                    | cons c u => exact ⟨h.1, this⟩
theorem md (n : Nat) (g : List Nat) (l : List SchedDomain) (d : SchedDomain) (h : l.find? (fun d => d.level == n) = some d) : (∀ x ∈ mapDomainAt n (fun x => { x with groups := g }) l, x ∈ l ∨ x = { d with groups := g }) ∧ d ∈ l ∧ (∀ k, LevelsIndexed k l → LevelsIndexed k (mapDomainAt n (fun x => { x with groups := g }) l)) ∧ (SpanNested l → SpanNested (mapDomainAt n (fun x => { x with groups := g }) l)) ∧ (ExecFlagMonotone l → ExecFlagMonotone (mapDomainAt n (fun x => { x with groups := g }) l)) := by
  induction l with
  | nil => cases h
  | cons a r ih =>
    rw [List.find?_cons] at h; simp only [mapDomainAt]; split at h
    · rename_i z; cases h; rw [if_pos z]
      refine ⟨fun x m => ?_, by simp, fun k h => h, fun h => ?_, fun h => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inr m
        · exact Or.inl (List.mem_cons_of_mem _ m)
      · cases r with
        | nil => trivial
        | cons b t => exact h
      · cases r with
        | nil => trivial
        | cons b t => exact h
    · rename_i z; rw [if_neg (by rw [z]; decide)]; obtain ⟨a1, a2, a3, a4, a5⟩ := ih h
      refine ⟨fun x m => ?_, List.mem_cons_of_mem _ a2, fun k h => ⟨h.1, a3 _ h.2⟩, fun h => ?_, fun h => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl (by rw [m]; simp)
        · exact (a1 x m).imp (List.mem_cons_of_mem _) id
      · cases r with
        | nil => trivial
        | cons b t => have q := a4 h.2.2; revert q; simp only [mapDomainAt]; split
                      · exact fun q => ⟨h.1, h.2.1, q⟩
                      · exact fun q => ⟨h.1, h.2.1, q⟩
      · cases r with
        | nil => trivial
        | cons b t => have q := a5 h.2; revert q; simp only [mapDomainAt]; split
                      · exact fun q => ⟨h.1, q⟩
                      · exact fun q => ⟨h.1, q⟩
theorem gp (s a b : Nat) (r : List Nat) (h : groupsPartitionBool s (a :: b :: r) = true) : groupsPartitionBool s ((a ||| b) :: r) = true := by
  simp only [groupsPartitionBool, pairwiseDisjointBool, maskUnion, List.all_cons, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, List.all_eq_true, maskDisjoint] at h ⊢
  obtain ⟨⟨⟨⟨h1, _⟩, h2, h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩, h9⟩ := h
  refine ⟨⟨⟨⟨h1, rfl⟩, ?_, h4⟩, fun x m => ?_, h8⟩, by rw [Nat.or_assoc]; exact h9⟩
  · intro e; apply h2; apply Nat.eq_of_testBit_eq; intro i; have := congrArg (fun x => x.testBit i) e
    simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at this ⊢; exact this.1
  · have p := h6 x m; have q := h7 x m; apply Nat.eq_of_testBit_eq; intro i
    have p := congrArg (fun x => x.testBit i) p; have q := congrArg (fun x => x.testBit i) q
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.zero_testBit] at p q ⊢; revert p q
    cases a.testBit i <;> cases b.testBit i <;> cases x.testBit i <;> simp
theorem step_ok (s : TopoState) (o : TopoOp) (h : ValidTopo s) : ValidTopo (stepTopo s o) := by
  have h0 := h; obtain ⟨h1, h2, h3, h4⟩ := h
  have go : ∀ (f : SchedDomain → SchedDomain), (∀ d, (f d).span = d.span ∧ (f d).groups = d.groups) → ∀ d ∈ s.domains.map f, groupsPartitionBool d.span d.groups = true := by
    intro f hf d m; obtain ⟨y, k, e⟩ := List.mem_map.1 m; rw [← e, (hf y).1, (hf y).2]; exact h4 y k
  cases o with
  | addLevel sp g fl =>
    simp only [stepTopo]; split
    · exact h0
    · rename_i z; have z : groupsPartitionBool sp g = true := by simpa using z
      have M : ∀ (L : List SchedDomain), (∀ d ∈ L, groupsPartitionBool d.span d.groups = true) → ∀ d ∈ L ++ [{ level := s.domains.length, span := sp, groups := g, flags := fl }], groupsPartitionBool d.span d.groups = true := by
        intro L hL d m; rcases List.mem_append.1 m with m | m
        · exact hL d m
        · rw [List.mem_singleton.1 m]; exact z
      have MAIN : (∀ p, getLastSpan s.domains = some p → maskSub p sp = true) → ValidTopo { s with domains := (if (fl &&& sdBalanceExec) != 0 then s.domains.map (fun d => { d with flags := d.flags ||| sdBalanceExec }) else s.domains) ++ [{ level := s.domains.length, span := sp, groups := g, flags := fl }], addCount := s.addCount + 1 } := by
        intro G; by_cases w : ((fl &&& sdBalanceExec) != 0) = true
        · rw [if_pos w]; let f : SchedDomain → SchedDomain := fun d => { d with flags := d.flags ||| sdBalanceExec }
          have A := lm f (fun _ => rfl) _ _ h1
          refine ⟨la (s.domains.map f) { level := s.domains.length, span := sp, groups := g, flags := fl } _ A (by show s.domains.length = 0 + (s.domains.map f).length; rw [List.length_map]; omega), sa (s.domains.map f) _ (sm f (fun _ => rfl) (fun _ => rfl) _ h2) (fun x m => ?_) (fun p e => G p (by rw [← gm f (fun _ => rfl)]; exact e)), xa (s.domains.map f) _ (xm f (fun c p _ _ _ => eo _) _ h2 h3) (fun _ x m => ?_), M _ (go f (fun _ => ⟨rfl, rfl⟩))⟩
          · have := li _ _ A x m; rw [List.length_map] at this; show x.level < s.domains.length; omega
          · obtain ⟨y, _, e⟩ := List.mem_map.1 m; rw [← e]; exact eo _
        · rw [if_neg w]; refine ⟨la s.domains { level := s.domains.length, span := sp, groups := g, flags := fl } _ h1 (Nat.zero_add _).symm, sa _ _ h2 (fun x m => ?_) G, xa _ _ h3 (fun e => ?_), M _ h4⟩
          · have := li _ _ h1 x m; show x.level < s.domains.length; omega
          · exact absurd (by simp only [bne_iff_ne]; exact e) w
      split
      · rename_i ge; rw [if_neg (by decide)]; exact MAIN (fun p e => by rw [ge] at e; cases e)
      · rename_i pv ge; split
        · exact h0
        · rename_i y; exact MAIN (fun p e => by rw [ge] at e; cases e; simpa using y)
  | enableExecUpTo n =>
    let f : SchedDomain → SchedDomain := fun d => if d.level ≤ n then { d with flags := d.flags ||| sdBalanceExec } else d
    have hf : ∀ d, (f d).level = d.level ∧ (f d).span = d.span ∧ (f d).groups = d.groups := by intro d; show (if _ then _ else _ : SchedDomain).level = _ ∧ _; simp only [f]; split <;> exact ⟨rfl, rfl, rfl⟩
    refine ⟨lm f (fun d => (hf d).1) _ _ h1, sm f (fun d => (hf d).1) (fun d => (hf d).2.1) _ h2, xm f (fun c p l k e => ?_) _ h2 h3, go f (fun d => (hf d).2)⟩
    simp only [f] at e ⊢; by_cases z : c.level ≤ n
    · rw [if_pos z]; exact eo _
    · rw [if_neg z]; rw [if_neg (by omega)] at e; exact k e
  | clearExecFrom n =>
    let f : SchedDomain → SchedDomain := fun d => if n ≤ d.level then { d with flags := maskClear d.flags sdBalanceExec } else d
    have hf : ∀ d, (f d).level = d.level ∧ (f d).span = d.span ∧ (f d).groups = d.groups := by intro d; simp only [f]; split <;> exact ⟨rfl, rfl, rfl⟩
    refine ⟨lm f (fun d => (hf d).1) _ _ h1, sm f (fun d => (hf d).1) (fun d => (hf d).2.1) _ h2, xm f (fun c p l k e => ?_) _ h2 h3, go f (fun d => (hf d).2)⟩
    simp only [f] at e ⊢; by_cases z : n ≤ p.level
    · rw [if_pos z] at e; exact absurd (ec _) e
    · rw [if_neg z] at e; rw [if_neg (by omega)]; exact k e
  | mergeGroups n =>
    simp only [stepTopo]; split
    · exact h0
    · rename_i d e; split
      · rename_i g1 g2 r c; obtain ⟨a1, a2, a3, a4, a5⟩ := md n ((g1 ||| g2) :: r) _ _ e
        refine ⟨a3 _ h1, a4 h2, a5 h3, fun x m => ?_⟩
        rcases a1 x m with m | m
        · exact h4 x m
        · rw [m]; have := h4 d a2; rw [c] at this; exact gp _ _ _ _ this
      · exact h0
  | dropTopLevel =>
    simp only [stepTopo]; split
    · exact h0
    · have q := dl s.domains 0
      exact ⟨q.1 h1, q.2.1 h2, q.2.2 h3, fun d m => h4 d (List.dropLast_subset _ m)⟩
theorem c1 (l : List SchedDomain) (h : SpanNested l) : ∀ a ∈ l, ∀ b ∈ l, a.level ≤ b.level → maskSub a.span b.span = true := by
  induction l with
  | nil => intro a m; cases m
  | cons c r ih => obtain ⟨k1, k2⟩ := sc _ _ h; intro a m b m' e; rcases List.mem_cons.1 m with m | m <;> rcases List.mem_cons.1 m' with m' | m'
                   · rw [m, m']; exact sf _
                   · rw [m]; exact (k2 b m').1
                   · have := (k2 a m).2; rw [m'] at e; omega
                   · exact ih k1 a m b m' e
theorem hx (l : List SchedDomain) (hi : Nat) (h : highestExecLevel l = some hi) : ∃ x ∈ l, x.level = hi ∧ E x.flags := by
  induction l with
  | nil => cases h
  | cons a r ih => simp only [highestExecLevel] at h; split at h
                   · rename_i e; obtain ⟨x, m, k⟩ := ih (e.trans h); exact ⟨x, List.mem_cons_of_mem _ m, k⟩
                   · split at h
                     · rename_i z; cases h; exact ⟨a, by simp, rfl, by simp only [bne_iff_ne] at z; exact z⟩
                     · cases h
theorem c3 (l : List SchedDomain) (h : SpanNested l) (k : ExecFlagMonotone l) : ∀ a ∈ l, ∀ b ∈ l, a.level ≤ b.level → E b.flags → E a.flags := by
  induction l with
  | nil => intro a m; cases m
  | cons c r ih => obtain ⟨k1, k2⟩ := sc _ _ h; obtain ⟨j1, j2⟩ := xc _ _ k
                   intro a m b m' e x; rcases List.mem_cons.1 m with m | m <;> rcases List.mem_cons.1 m' with m' | m'
                   · rw [m]; rw [m'] at x; exact x
                   · rw [m]; exact j2 b m' x
                   · have := (k2 a m).2; rw [m'] at e; omega
                   · exact ih k1 j1 a m b m' e x
--nohint E
--nohint eo
--nohint ec
--nohint st
--nohint sf
--nohint li
--nohint sc
--nohint xc
--nohint lm
--nohint sm
--nohint xm
--nohint gm
--nohint la
--nohint sa
--nohint xa
--nohint dl
--nohint md
--nohint gp
--nohint c1
--nohint hx
--nohint c3



theorem run_ok (ops : List TopoOp) : ∀ s, ValidTopo s → ValidTopo (runTopo s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidTopo (initTopo ) := by
  first | (simp [ValidTopo, initTopo, sdBalanceExec, maskSub, maskDisjoint, maskClear, maskUnion, pairwiseDisjointBool, groupsPartitionBool, getLastSpan, highestExecLevel, mapDomainAt, SpanNested, ExecFlagMonotone, LevelsIndexed, mapDomainAt_length, SpanNested_st, ExecFlagMonotone_so, ExecFlagMonotone_st, ExecFlagMonotone_sa, mapDomainAt_yw, ExecFlagMonotone_tail_sq, ExecFlagMonotone_dropLast_sq]; done) | grind [ValidTopo, initTopo, sdBalanceExec, maskSub, maskDisjoint, maskClear, maskUnion, pairwiseDisjointBool, groupsPartitionBool, getLastSpan, highestExecLevel, mapDomainAt, SpanNested, ExecFlagMonotone, LevelsIndexed, mapDomainAt_length, SpanNested_st, ExecFlagMonotone_so, ExecFlagMonotone_st, ExecFlagMonotone_sa, mapDomainAt_yw, ExecFlagMonotone_tail_sq, ExecFlagMonotone_dropLast_sq] | (simp [ValidTopo, initTopo, sdBalanceExec, maskSub, maskDisjoint, maskClear, maskUnion, pairwiseDisjointBool, groupsPartitionBool, getLastSpan, highestExecLevel, mapDomainAt, SpanNested, ExecFlagMonotone, LevelsIndexed, mapDomainAt_length, SpanNested_st, ExecFlagMonotone_so, ExecFlagMonotone_st, ExecFlagMonotone_sa, mapDomainAt_yw, ExecFlagMonotone_tail_sq, ExecFlagMonotone_dropLast_sq]; omega)
theorem reach_ok  (ops : List TopoOp) : ValidTopo (runTopo (initTopo ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runTopo (initTopo ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTopo, initTopo, sdBalanceExec, maskSub, maskDisjoint, maskClear, maskUnion, pairwiseDisjointBool, groupsPartitionBool, getLastSpan, highestExecLevel, mapDomainAt, SpanNested, ExecFlagMonotone, LevelsIndexed, mapDomainAt_length, SpanNested_st, ExecFlagMonotone_so, ExecFlagMonotone_st, ExecFlagMonotone_sa, mapDomainAt_yw, ExecFlagMonotone_tail_sq, ExecFlagMonotone_dropLast_sq]; done) | grind [ValidTopo, initTopo, sdBalanceExec, maskSub, maskDisjoint, maskClear, maskUnion, pairwiseDisjointBool, groupsPartitionBool, getLastSpan, highestExecLevel, mapDomainAt, SpanNested, ExecFlagMonotone, LevelsIndexed, mapDomainAt_length, SpanNested_st, ExecFlagMonotone_so, ExecFlagMonotone_st, ExecFlagMonotone_sa, mapDomainAt_yw, ExecFlagMonotone_tail_sq, ExecFlagMonotone_dropLast_sq] | (simp [ValidTopo, initTopo, sdBalanceExec, maskSub, maskDisjoint, maskClear, maskUnion, pairwiseDisjointBool, groupsPartitionBool, getLastSpan, highestExecLevel, mapDomainAt, SpanNested, ExecFlagMonotone, LevelsIndexed, mapDomainAt_length, SpanNested_st, ExecFlagMonotone_so, ExecFlagMonotone_st, ExecFlagMonotone_sa, mapDomainAt_yw, ExecFlagMonotone_tail_sq, ExecFlagMonotone_dropLast_sq]; omega))
  · rename_i s a b h m n e; exact c1 _ h.2.1 a m b n e
  · rename_i s n d h m; exact (step_ok s _ h).2.2.2 d m
  · rename_i s n d h e m k z; obtain ⟨x, p, q, r⟩ := hx _ _ e; exact c3 _ h.2.1 h.2.2.1 d m x p (by omega) r z
  · grind [ValidTopo, stepTopo, sdBalanceExec, maskSub, maskDisjoint, maskClear, maskUnion, pairwiseDisjointBool, groupsPartitionBool, getLastSpan, highestExecLevel, mapDomainAt, SpanNested, ExecFlagMonotone, LevelsIndexed, mapDomainAt_length, SpanNested_st, ExecFlagMonotone_so, ExecFlagMonotone_st, ExecFlagMonotone_sa, mapDomainAt_yw, ExecFlagMonotone_tail_sq, ExecFlagMonotone_dropLast_sq]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
