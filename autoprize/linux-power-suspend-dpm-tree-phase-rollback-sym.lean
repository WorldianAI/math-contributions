/-
  AutoPrize (autoprize.org), problem linux-power-suspend-dpm-tree-phase-rollback-sym
  Accepted 2026-12-31, proof id 61146, first solver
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
--auto
theorem bq (a b : DevPmState) : (a == b) = decide (a = b) := by cases a <;> cases b <;> rfl
theorem fd (st : DevPmState) (ds : List DevNode) (k : Nat) : (firstWithStateFrom st k ds = none → ∀ x ∈ ds, x.state ≠ st) ∧ (∀ i, firstWithStateFrom st k ds = some i → ∃ a d b, ds = a ++ d :: b ∧ i = k + a.length ∧ d.state = st ∧ ∀ x ∈ a, x.state ≠ st) := by
  induction ds generalizing k with
  | nil => exact ⟨fun _ x m => (by cases m), fun i e => (by cases e)⟩
  | cons c r ih =>
    simp only [firstWithStateFrom, bq]; by_cases z : c.state = st
    · rw [if_pos (by simpa using z)]; exact ⟨fun e => (by cases e), fun i e => by cases e; exact ⟨[], c, r, rfl, rfl, z, fun x m => (by cases m)⟩⟩
    · rw [if_neg (by simpa using z)]; refine ⟨fun e x m => ?_, fun i e => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact z
        · exact (ih _).1 e x m
      · obtain ⟨a, d, b, h1, h2, h3, h4⟩ := (ih _).2 i e; refine ⟨c :: a, d, b, by rw [h1]; rfl, by simp only [List.length_cons]; omega, h3, fun x m => ?_⟩
        rcases List.mem_cons.1 m with m | m
        · rw [m]; exact z
        · exact h4 x m
theorem ld (st : DevPmState) (ds : List DevNode) (k : Nat) (acc : Option Nat) : (lastWithStateFrom st k acc ds = none → acc = none ∧ ∀ x ∈ ds, x.state ≠ st) ∧ (∀ i, lastWithStateFrom st k acc ds = some i → (acc = some i ∧ ∀ x ∈ ds, x.state ≠ st) ∨ ∃ a d b, ds = a ++ d :: b ∧ i = k + a.length ∧ d.state = st ∧ ∀ x ∈ b, x.state ≠ st) := by
  induction ds generalizing k acc with
  | nil => exact ⟨fun e => ⟨e, fun x m => (by cases m)⟩, fun i e => Or.inl ⟨e, fun x m => (by cases m)⟩⟩
  | cons c r ih =>
    simp only [lastWithStateFrom, bq]; by_cases z : c.state = st
    · rw [if_pos (by simpa using z)]; refine ⟨fun e => ?_, fun i e => ?_⟩
      · have := ((ih _ _).1 e).1; cases this
      · rcases (ih _ _).2 i e with ⟨q, h⟩ | ⟨a, d, b, h1, h2, h3, h4⟩
        · cases q; exact Or.inr ⟨[], c, r, rfl, rfl, z, h⟩
        · exact Or.inr ⟨c :: a, d, b, by rw [h1]; rfl, by simp only [List.length_cons]; omega, h3, h4⟩
    · rw [if_neg (by simpa using z)]
      have w : (∀ x ∈ r, x.state ≠ st) → ∀ x ∈ c :: r, x.state ≠ st := fun h x m => (List.mem_cons.1 m).elim (fun m => by rw [m]; exact z) (h x)
      refine ⟨fun e => ⟨((ih _ _).1 e).1, w ((ih _ _).1 e).2⟩, fun i e => ?_⟩
      rcases (ih _ _).2 i e with ⟨q, h⟩ | ⟨a, d, b, h1, h2, h3, h4⟩
      · exact Or.inl ⟨q, w h⟩
      · exact Or.inr ⟨c :: a, d, b, by rw [h1]; rfl, by simp only [List.length_cons]; omega, h3, h4⟩
theorem sd (st : DevPmState) (a b : List DevNode) (d : DevNode) : setDevState a.length st (a ++ d :: b) = a ++ { d with state := st } :: b := by
  induction a with
  | nil => rfl
  | cons c r ih => exact congrArg (c :: ·) ih
theorem di (a b : List DevNode) (d : DevNode) : devIdAt (a ++ d :: b) a.length = d.devId := by simp [devIdAt]
theorem vt (ds : List DevNode) : validTreeTopo ds ↔ ∀ i p : Nat, (ds.map (·.parentIdx))[i]? = some (some p) → p < i := by
  constructor
  · intro h i p e; rw [List.getElem?_map] at e
    cases c : ds[i]? with
    | none => rw [c] at e; cases e
    | some d => rw [c] at e; obtain ⟨l, q⟩ := List.getElem?_eq_some_iff.1 c; have := h i l; rw [q, show d.parentIdx = some p from Option.some.inj e] at this; exact this
  · intro h i hi; split
    · trivial
    · rename_i p e; exact h i p (by rw [List.getElem?_map, List.getElem?_eq_getElem hi]; exact congrArg some e)
theorem vs (st : DevPmState) (a b : List DevNode) (d : DevNode) (h : validTreeTopo (a ++ d :: b)) : validTreeTopo (a ++ { d with state := st } :: b) := by
  rw [vt] at h ⊢; simp only [List.map_append, List.map_cons] at h ⊢; exact h
theorem sa (a b : List DevNode) : suspendedIds (a ++ b) = suspendedIds a ++ suspendedIds b := by simp only [suspendedIds, List.filter_append, List.map_append]
theorem sc (d : DevNode) (b : List DevNode) : suspendedIds (d :: b) = if (d.state == .suspended || d.state == .noirq) then d.devId :: suspendedIds b else suspendedIds b := by
  simp only [suspendedIds, List.filter_cons]; split <;> rfl
def AP (ds : List DevNode) : Prop := ∀ d ∈ ds, d.state = .active ∨ d.state = .prepared
theorem z0 (ds : List DevNode) (h : AP ds) : suspendedIds ds = [] := by
  induction ds with
  | nil => rfl
  | cons d r ih => rw [sc, ih fun x m => h x (List.mem_cons_of_mem _ m)]; rcases h d (by simp) with e | e <;> rw [e] <;> rfl
def Mo (lo hi : DevPmState) (ds : List DevNode) : Prop := (∀ d ∈ ds, d.state = lo ∨ d.state = hi) ∧ ds.Pairwise (fun x y => x.state = hi → y.state = hi)
theorem mo (lo hi : DevPmState) (ds : List DevNode) : MonotoneSuffix lo hi ds ↔ Mo lo hi ds := by
  simp only [MonotoneSuffix, Mo, List.pairwise_iff_getElem]
theorem mk (lo hi : DevPmState) (n : lo ≠ hi) (a b : List DevNode) (h : ∀ x ∈ a, x.state = lo) (g : ∀ x ∈ b, x.state = hi) : Mo lo hi (a ++ b) := by
  refine ⟨fun x m => (List.mem_append.1 m).elim (fun m => Or.inl (h x m)) (fun m => Or.inr (g x m)), List.pairwise_append.2 ⟨?_, ?_, fun x _ y m _ => g y m⟩⟩
  · exact List.pairwise_of_forall_mem_list fun x m y _ e => absurd ((h x m).symm.trans e) n
  · exact List.pairwise_of_forall_mem_list fun x _ y m _ => g y m
theorem ml (lo hi : DevPmState) (n : lo ≠ hi) (a b : List DevNode) (d : DevNode) (h : ∀ x ∈ a, x.state = lo) (g : ∀ x ∈ b, x.state = hi) : Mo lo hi (a ++ { d with state := lo } :: b) := by
  have := mk lo hi n (a ++ [{ d with state := lo }]) b (fun x m => (List.mem_append.1 m).elim (h x) (fun m => by rw [List.mem_singleton.1 m])) g
  rw [List.append_assoc] at this; exact this
theorem mh (lo hi : DevPmState) (n : lo ≠ hi) (a b : List DevNode) (d : DevNode) (h : ∀ x ∈ a, x.state = lo) (g : ∀ x ∈ b, x.state = hi) : Mo lo hi (a ++ { d with state := hi } :: b) :=
  mk lo hi n a _ h fun x m => (List.mem_cons.1 m).elim (fun m => by rw [m]) (g x)
theorem ma (lo hi : DevPmState) (n : lo ≠ hi) (ds : List DevNode) (h : ∀ x ∈ ds, x.state = lo) : Mo lo hi ds := by
  have := mk lo hi n ds [] h (fun x m => (by cases m)); rw [List.append_nil] at this; exact this
theorem mb (lo hi : DevPmState) (n : lo ≠ hi) (ds : List DevNode) (h : ∀ x ∈ ds, x.state = hi) : Mo lo hi ds := mk lo hi n [] ds (fun x m => (by cases m)) h
def Q (p : SysPmPhase) (ds : List DevNode) : Prop := match p with
  | .running => ∀ d ∈ ds, d.state = .active
  | .preparing => AP ds | .completing => AP ds
  | .suspending => Mo .prepared .suspended ds | .resuming => Mo .prepared .suspended ds
  | .suspendingNoirq => Mo .suspended .noirq ds | .resumingNoirq => Mo .suspended .noirq ds
  | .inMemSleep => ∀ d ∈ ds, d.state = .noirq
def K (s : PmState) : Prop := validTreeTopo s.devices ∧ s.resumeOrder ++ suspendedIds s.devices = s.suspendOrder.reverse ∧ Q s.phase s.devices
theorem al (st : DevPmState) (ds : List DevNode) : allInState st ds = true ↔ ∀ d ∈ ds, d.state = st := by simp only [allInState, List.all_eq_true, bq, decide_eq_true_eq]
theorem pp (ds : List DevNode) (t : validTreeTopo ds) (h : ds.Pairwise (fun x y => 2 ≤ pmLevel x.state → pmLevel x.state ≤ pmLevel y.state)) : ParentPowerOrder ds := by
  intro i hi; have t := t i hi; revert t; split
  · intro _; trivial
  · rename_i p e; intro t hp; exact List.pairwise_iff_getElem.1 h p i hp hi t
theorem kv (s : PmState) (h : K s) : ValidPm s := by
  obtain ⟨ds, ph, so, ro, m, r, j⟩ := s; obtain ⟨h1, h2, h3⟩ := h; dsimp only at h1 h2 h3
  have W : ds.Pairwise (fun x y => 2 ≤ pmLevel x.state → pmLevel x.state ≤ pmLevel y.state) := by
    have A : ∀ c, (∀ d ∈ ds, d.state = c) → ds.Pairwise (fun x y => 2 ≤ pmLevel x.state → pmLevel x.state ≤ pmLevel y.state) := fun c h => List.pairwise_of_forall_mem_list fun x m y m' _ => by rw [h x m, h y m']; exact Nat.le_refl _
    have B : AP ds → ds.Pairwise (fun x y => 2 ≤ pmLevel x.state → pmLevel x.state ≤ pmLevel y.state) := fun h => List.pairwise_of_forall_mem_list fun x m y m' q => by rcases h x m with e | e <;> rw [e] at q <;> exact absurd q (by decide)
    have D : ∀ lo hi, pmLevel lo ≤ pmLevel hi → Mo lo hi ds → ds.Pairwise (fun x y => 2 ≤ pmLevel x.state → pmLevel x.state ≤ pmLevel y.state) := fun lo hi l h => h.2.imp_of_mem fun {x y} m m' q _ => by
      rcases h.1 x m with e | e
      · rcases h.1 y m' with e' | e' <;> rw [e, e']
        · exact Nat.le_refl _
        · exact l
      · rw [e, q e]; exact Nat.le_refl _
    cases ph
    · exact A _ h3
    · exact B h3
    · exact D _ _ (by decide) h3
    · exact D _ _ (by decide) h3
    · exact A _ h3
    · exact D _ _ (by decide) h3
    · exact D _ _ (by decide) h3
    · exact B h3
  simp only [ValidPm, mo, al]; refine ⟨h1, pp ds h1 W, h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro e; cases e; exact h3)
theorem vk (s : PmState) (h : ValidPm s) : K s := by
  obtain ⟨ds, ph, so, ro, m, r, j⟩ := s; simp only [ValidPm, mo, al] at h; obtain ⟨h1, _, h2, q1, q2, q3, q4, q5, q6, q7, q8⟩ := h
  refine ⟨h1, h2, ?_⟩; cases ph
  · exact q1 rfl
  · exact q2 rfl
  · exact q3 rfl
  · exact q4 rfl
  · exact q5 rfl
  · exact q6 rfl
  · exact q7 rfl
  · exact q8 rfl
def cn (st : DevPmState) (ds : List DevNode) : Nat := (ds.filter (fun d => d.state == st)).length
theorem ct (st n : DevPmState) (h : n ≠ st) (a b : List DevNode) (d : DevNode) (e : d.state = st) : cn st (a ++ { d with state := n } :: b) < cn st (a ++ d :: b) := by
  simp only [cn, List.filter_append, List.filter_cons, bq, List.length_append]; rw [if_neg (show ¬ (decide (n = st) = true) by simpa using h), if_pos (show decide (d.state = st) = true by simpa using e)]; simp only [List.length_cons]; omega
theorem fh {lo hi : DevPmState} {a b : List DevNode} {d : DevNode} (h : Mo lo hi (a ++ d :: b)) (e : d.state = hi) (g : ∀ x ∈ a, x.state ≠ hi) : (∀ x ∈ a, x.state = lo) ∧ ∀ x ∈ b, x.state = hi := by
  have q := (List.pairwise_cons.1 (List.pairwise_append.1 h.2).2.1).1
  exact ⟨fun x m => (h.1 x (List.mem_append.2 (Or.inl m))).elim id fun k => absurd k (g x m), fun x m => q x m e⟩
theorem fl {lo hi : DevPmState} (n : lo ≠ hi) {a b : List DevNode} {d : DevNode} (h : Mo lo hi (a ++ d :: b)) (e : d.state = lo) (g : ∀ x ∈ b, x.state ≠ lo) : (∀ x ∈ a, x.state = lo) ∧ ∀ x ∈ b, x.state = hi := by
  have q := (List.pairwise_append.1 h.2).2.2
  exact ⟨fun x m => (h.1 x (List.mem_append.2 (Or.inl m))).elim id fun k => absurd (e.symm.trans (q x m d (by simp) k)) n, fun x m => (h.1 x (by simp [m])).elim (fun k => absurd k (g x m)) id⟩
theorem sw (st : DevPmState) (a b : List DevNode) (d : DevNode) (h : d.state = .suspended ∨ d.state = .noirq) (g : st = .suspended ∨ st = .noirq) : suspendedIds (a ++ { d with state := st } :: b) = suspendedIds (a ++ d :: b) := by
  rw [sa, sa, sc, sc]; rcases h with h | h <;> rcases g with g | g <;> rw [h, g] <;> rfl
theorem app {a b : List DevNode} {d : DevNode} (st : DevPmState) (g : st = .active ∨ st = .prepared) (h : AP (a ++ d :: b)) : AP (a ++ { d with state := st } :: b) := by
  intro x m; rcases List.mem_append.1 m with m | m
  · exact h x (by simp [m])
  · rcases List.mem_cons.1 m with m | m
    · rw [m]; exact g
    · exact h x (by simp [m])
theorem cS (s : PmState) (h : K s) (p : s.phase = .completing) : K (stepPm s .stepComplete) ∧ ((stepPm s .stepComplete).phase = .running ∨ ((stepPm s .stepComplete).phase = .completing ∧ cn .prepared (stepPm s .stepComplete).devices < cn .prepared s.devices)) := by
  obtain ⟨ds, ph, so, ro, m, r, j⟩ := s; cases p; obtain ⟨h1, h2, h3⟩ := h; have h3 : AP ds := h3
  simp only [stepPm]; rw [if_neg (by decide)]; have L := ld .prepared ds 0 none
  cases e : lastWithStateFrom .prepared 0 none ds with
  | none => exact ⟨⟨h1, h2, fun x m => (h3 x m).elim id fun k => absurd k ((L.1 e).2 x m)⟩, Or.inl rfl⟩
  | some i =>
    rcases L.2 i e with ⟨q, _⟩ | ⟨a, d, b, q1, q2, q3, q4⟩
    · cases q
    · rw [Nat.zero_add] at q2; subst q1 q2; dsimp only at h1 h2 ⊢; rw [sd]
      have A := app .active (Or.inl rfl) h3
      exact ⟨⟨vs _ _ _ _ h1, by dsimp only; rw [z0 _ A, ← z0 _ h3]; exact h2, A⟩, Or.inr ⟨rfl, ct _ _ (by decide) _ _ _ q3⟩⟩
theorem rS (s : PmState) (h : K s) (p : s.phase = .resuming) : K (stepPm s .stepResume) ∧ ((stepPm s .stepResume).phase = .completing ∨ ((stepPm s .stepResume).phase = .resuming ∧ cn .suspended (stepPm s .stepResume).devices < cn .suspended s.devices)) := by
  obtain ⟨ds, ph, so, ro, m, r, j⟩ := s; cases p; obtain ⟨h1, h2, h3⟩ := h; have h3 : Mo .prepared .suspended ds := h3
  simp only [stepPm]; rw [if_neg (by decide)]; have L := fd .suspended ds 0
  cases e : firstWithStateFrom .suspended 0 ds with
  | none => exact ⟨⟨h1, h2, fun x m => (h3.1 x m).elim Or.inr fun k => absurd k (L.1 e x m)⟩, Or.inl rfl⟩
  | some i =>
    obtain ⟨a, d, b, q1, q2, q3, q4⟩ := L.2 i e
    rw [Nat.zero_add] at q2; subst q1 q2; dsimp only at h1 h2 ⊢; rw [sd, di]; have g := fh h3 q3 q4
    have z := z0 a fun x m => Or.inr (g.1 x m)
    refine ⟨⟨vs _ _ _ _ h1, ?_, ml _ _ (by decide) _ _ _ g.1 g.2⟩, Or.inr ⟨rfl, ct _ _ (by decide) _ _ _ q3⟩⟩
    rw [← h2]; dsimp only; rw [sa, sa, z, sc, sc, q3, List.append_assoc]; rfl
theorem nS (s : PmState) (h : K s) (p : s.phase = .resumingNoirq) : K (stepPm s .stepResumeNoirq) ∧ ((stepPm s .stepResumeNoirq).phase = .resuming ∨ ((stepPm s .stepResumeNoirq).phase = .resumingNoirq ∧ cn .noirq (stepPm s .stepResumeNoirq).devices < cn .noirq s.devices)) := by
  obtain ⟨ds, ph, so, ro, m, r, j⟩ := s; cases p; obtain ⟨h1, h2, h3⟩ := h; have h3 : Mo .suspended .noirq ds := h3
  simp only [stepPm]; rw [if_neg (by decide)]; have L := fd .noirq ds 0
  cases e : firstWithStateFrom .noirq 0 ds with
  | none => exact ⟨⟨h1, h2, mb _ _ (by decide) _ fun x m => (h3.1 x m).elim id fun k => absurd k (L.1 e x m)⟩, Or.inl rfl⟩
  | some i =>
    obtain ⟨a, d, b, q1, q2, q3, q4⟩ := L.2 i e
    rw [Nat.zero_add] at q2; subst q1 q2; dsimp only at h1 h2 ⊢; rw [sd]; have g := fh h3 q3 q4
    exact ⟨⟨vs _ _ _ _ h1, by dsimp only; rw [sw _ _ _ _ (Or.inr q3) (Or.inl rfl)]; exact h2, ml _ _ (by decide) _ _ _ g.1 g.2⟩, Or.inr ⟨rfl, ct _ _ (by decide) _ _ _ q3⟩⟩
def K2 (s : PmState) : Prop := K s ∧ (s.phase = .preparing ∨ s.phase = .suspending → s.resumeOrder = [])
theorem st2 (s : PmState) (o : PmOp) (h : K2 s) : K2 (stepPm s o) := by
  have ⟨⟨h1, h2, h3⟩, h4⟩ := h
  cases o with
  | stepComplete =>
    by_cases p : s.phase = .completing
    · have := cS s ⟨h1, h2, h3⟩ p; refine ⟨this.1, fun e => ?_⟩; rcases this.2 with q | ⟨q, _⟩ <;> rw [q] at e <;> rcases e with e | e <;> cases e
    · have z : (s.phase != .completing) = true := by revert p; cases s.phase <;> simp
      simp only [stepPm]; rw [if_pos z]; exact h
  | stepResume =>
    by_cases p : s.phase = .resuming
    · have := rS s ⟨h1, h2, h3⟩ p; refine ⟨this.1, fun e => ?_⟩; rcases this.2 with q | ⟨q, _⟩ <;> rw [q] at e <;> rcases e with e | e <;> cases e
    · have z : (s.phase != .resuming) = true := by revert p; cases s.phase <;> simp
      simp only [stepPm]; rw [if_pos z]; exact h
  | stepResumeNoirq =>
    by_cases p : s.phase = .resumingNoirq
    · have := nS s ⟨h1, h2, h3⟩ p; refine ⟨this.1, fun e => ?_⟩; rcases this.2 with q | ⟨q, _⟩ <;> rw [q] at e <;> rcases e with e | e <;> cases e
    · have z : (s.phase != .resumingNoirq) = true := by revert p; cases s.phase <;> simp
      simp only [stepPm]; rw [if_pos z]; exact h
  | enterMemSleep => simp only [stepPm]; split <;> exact h
  | wakeFromMem =>
    obtain ⟨ds, ph, so, ro, m, r, j⟩ := s; cases ph <;> try exact h
    exact ⟨⟨h1, h2, mb _ _ (by decide) _ h3⟩, fun e => (by rcases e with e | e <;> cases e)⟩
  | beginSuspend =>
    obtain ⟨ds, ph, so, ro, m, r, j⟩ := s; cases ph <;> try exact h
    have A : AP ds := fun x m => Or.inl (h3 x m)
    exact ⟨⟨h1, by show [] ++ suspendedIds ds = []; rw [z0 _ A]; rfl, A⟩, fun _ => rfl⟩
  | stepPrepare f =>
    obtain ⟨ds, ph, so, ro, m, r, j⟩ := s; cases ph <;> try exact h
    have h3 : AP ds := h3; have h4 := h4 (Or.inl rfl)
    simp only [stepPm]; rw [if_neg (by decide)]; have L := fd .active ds 0
    cases e : firstWithStateFrom .active 0 ds with
    | none => exact ⟨⟨h1, h2, ma _ _ (by decide) _ fun x m => (h3 x m).elim (fun k => absurd k (L.1 e x m)) id⟩, fun _ => h4⟩
    | some i =>
      cases f
      · obtain ⟨a, d, b, q1, q2, q3, q4⟩ := L.2 i e
        rw [Nat.zero_add] at q2; subst q1 q2; dsimp only at h1 h2 ⊢; rw [sd, if_neg (by decide)]
        have A := app .prepared (Or.inr rfl) h3
        exact ⟨⟨vs _ _ _ _ h1, by (try dsimp only); rw [z0 _ A, ← z0 _ h3]; exact h2, A⟩, fun _ => h4⟩
      · exact ⟨⟨h1, h2, h3⟩, fun e => (by rcases e with e | e <;> cases e)⟩
  | stepSuspend f =>
    obtain ⟨ds, ph, so, ro, m, r, j⟩ := s; cases ph <;> try exact h
    have h3 : Mo .prepared .suspended ds := h3; have w5 : ro = [] := h4 (Or.inr rfl); clear h4
    simp only [stepPm]; rw [if_neg (by decide)]; have L := ld .prepared ds 0 none
    cases e : lastWithStateFrom .prepared 0 none ds with
    | none => exact ⟨⟨h1, h2, ma _ _ (by decide) _ fun x m => (h3.1 x m).elim (fun k => absurd k ((L.1 e).2 x m)) id⟩, fun e => (by rcases e with e | e <;> cases e)⟩
    | some i =>
      cases f
      · rcases L.2 i e with ⟨q, _⟩ | ⟨a, d, b, q1, q2, q3, q4⟩
        · cases q
        · rw [Nat.zero_add] at q2; subst q1 q2; dsimp only at h1 h2 ⊢; rw [w5] at h2 ⊢; rw [sd, di, if_neg (by decide)]; have g := fl (by decide) h3 q3 q4
          have z := z0 a fun x m => Or.inr (g.1 x m)
          refine ⟨⟨vs _ _ _ _ h1, ?_, mh _ _ (by decide) _ _ _ g.1 g.2⟩, fun _ => rfl⟩
          (try dsimp only); rw [List.reverse_append, ← h2, sa, sa, z, sc, sc, q3]; rfl
      · exact ⟨⟨h1, h2, h3⟩, fun e => (by rcases e with e | e <;> cases e)⟩
  | stepSuspendNoirq f =>
    obtain ⟨ds, ph, so, ro, m, r, j⟩ := s; cases ph <;> try exact h
    have h3 : Mo .suspended .noirq ds := h3
    simp only [stepPm]; rw [if_neg (by decide)]; have L := ld .suspended ds 0 none
    cases e : lastWithStateFrom .suspended 0 none ds with
    | none => exact ⟨⟨h1, h2, fun x m => (h3.1 x m).elim (fun k => absurd k ((L.1 e).2 x m)) id⟩, fun e => (by rcases e with e | e <;> cases e)⟩
    | some i =>
      cases f
      · rcases L.2 i e with ⟨q, _⟩ | ⟨a, d, b, q1, q2, q3, q4⟩
        · cases q
        · rw [Nat.zero_add] at q2; subst q1 q2; dsimp only at h1 h2 ⊢; rw [sd, if_neg (by decide)]; have g := fl (by decide) h3 q3 q4
          exact ⟨⟨vs _ _ _ _ h1, by (try dsimp only); rw [sw _ _ _ _ (Or.inl q3) (Or.inr rfl)]; exact h2, mh _ _ (by decide) _ _ _ g.1 g.2⟩, fun e => (by rcases e with e | e <;> cases e)⟩
      · exact ⟨⟨h1, h2, h3⟩, fun e => (by rcases e with e | e <;> cases e)⟩
theorem rn2 (ops : List PmOp) (s : PmState) (h : K2 s) : K2 (runPm s ops) := by
  induction ops generalizing s with
  | nil => exact h
  | cons o r ih => exact ih _ (st2 s o h)
theorem ini (devs : List (Nat × Option Nat)) (h : validTreeTopo (initPm devs).devices) : K2 (initPm devs) := by
  have A : ∀ d ∈ (initPm devs).devices, d.state = .active := by
    intro d m; obtain ⟨p, _, e⟩ := List.mem_map.1 m; rw [← e]
  exact ⟨⟨h, by rw [z0 _ fun x m => Or.inl (A x m)]; rfl, A⟩, fun _ => rfl⟩
--nostep
theorem V (devs : List (Nat × Option Nat)) (ops : List PmOp) (h : validTreeTopo (initPm devs).devices) : ValidPm (runPm (initPm devs) ops) := kv _ (rn2 ops _ (ini devs h)).1
def G (s : PmState) : Prop := ∃ ops, (runPm s ops).phase = .running ∧ allInState .active (runPm s ops).devices = true ∧ (runPm s ops).resumeOrder = (runPm s ops).suspendOrder.reverse
theorem gs (s : PmState) (o : PmOp) (h : G (stepPm s o)) : G s := by obtain ⟨ops, h⟩ := h; exact ⟨o :: ops, h⟩
theorem g1 (n : Nat) (s : PmState) (h : K s) (p : s.phase = .completing) (l : cn .prepared s.devices < n) : G s := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    obtain ⟨a, b | ⟨b, c⟩⟩ := cS s h p
    · refine gs s .stepComplete ⟨[], ?_⟩; have q := a.2.2; rw [b] at q; have q : ∀ d ∈ (stepPm s .stepComplete).devices, d.state = .active := q
      have a2 := a.2.1; rw [z0 _ fun x m => Or.inl (q x m), List.append_nil] at a2; exact ⟨b, (al _ _).2 q, a2⟩
    · exact gs s .stepComplete (ih _ a b (by omega))
theorem g2 (n : Nat) (s : PmState) (h : K s) (p : s.phase = .resuming) (l : cn .suspended s.devices < n) : G s := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    obtain ⟨a, b | ⟨b, c⟩⟩ := rS s h p
    · exact gs s .stepResume (g1 _ _ a b (Nat.lt_succ_self _))
    · exact gs s .stepResume (ih _ a b (by omega))
theorem g3 (n : Nat) (s : PmState) (h : K s) (p : s.phase = .resumingNoirq) (l : cn .noirq s.devices < n) : G s := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    obtain ⟨a, b | ⟨b, c⟩⟩ := nS s h p
    · exact gs s .stepResumeNoirq (g2 _ _ a b (Nat.lt_succ_self _))
    · exact gs s .stepResumeNoirq (ih _ a b (by omega))
theorem rb (s : PmState) (h : ValidPm s) (p : s.phase = .resumingNoirq ∨ s.phase = .resuming ∨ s.phase = .completing) : G s := by
  rcases p with p | p | p
  · exact g3 _ s (vk s h) p (Nat.lt_succ_self _)
  · exact g2 _ s (vk s h) p (Nat.lt_succ_self _)
  · exact g1 _ s (vk s h) p (Nat.lt_succ_self _)
--nohint bq
--nohint fd
--nohint ld
--nohint sd
--nohint di
--nohint vt
--nohint vs
--nohint sa
--nohint sc
--nohint AP
--nohint z0
--nohint Mo
--nohint mo
--nohint mk
--nohint ml
--nohint mh
--nohint ma
--nohint mb
--nohint Q
--nohint K
--nohint al
--nohint pp
--nohint kv
--nohint vk
--nohint cn
--nohint ct
--nohint fh
--nohint fl
--nohint sw
--nohint app
--nohint cS
--nohint rS
--nohint nS
--nohint K2
--nohint st2
--nohint rn2
--nohint ini
--nohint V
--nohint G
--nohint gs
--nohint g1
--nohint g2
--nohint g3
--nohint rb



theorem run_ok (ops : List PmOp) (s : PmState) (h : ValidPm s) (hf : False) : ValidPm (runPm s ops) := hf.elim

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact V _ _ (by assumption)
  · rename_i h i hi; exact (V _ _ h).2.1 i hi
  · (simp_all [pmLevel, setDevState, firstWithStateFrom, lastWithStateFrom, allInState, validTreeTopo, initPm, devIdAt, stepPm, runPm, ParentPowerOrder, MonotoneSuffix, suspendedIds, ValidPm, pmTree3, pmRollbackTrace, pmFullCycleTrace]; done)
  · (simp_all [pmLevel, setDevState, firstWithStateFrom, lastWithStateFrom, allInState, validTreeTopo, initPm, devIdAt, stepPm, runPm, ParentPowerOrder, MonotoneSuffix, suspendedIds, ValidPm, pmTree3, pmRollbackTrace, pmFullCycleTrace]; done)
  · rename_i h p; exact rb _ h p
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [pmLevel, setDevState, firstWithStateFrom, lastWithStateFrom, allInState, validTreeTopo, devIdAt, ParentPowerOrder, MonotoneSuffix, suspendedIds, pmTree3])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPm]) <;> (repeat' split) <;> first | rfl | grind [pmLevel, setDevState, firstWithStateFrom, lastWithStateFrom, allInState, validTreeTopo, devIdAt, ParentPowerOrder, MonotoneSuffix, suspendedIds, pmTree3]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [pmLevel, setDevState, firstWithStateFrom, lastWithStateFrom, allInState, validTreeTopo, devIdAt, ParentPowerOrder, MonotoneSuffix, suspendedIds, pmTree3])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPm]) <;> (repeat' split) <;> first | rfl | grind [pmLevel, setDevState, firstWithStateFrom, lastWithStateFrom, allInState, validTreeTopo, devIdAt, ParentPowerOrder, MonotoneSuffix, suspendedIds, pmTree3]))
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
