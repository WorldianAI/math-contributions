/-
  AutoPrize (autoprize.org), problem linux-watch-queue-ring-wrap-lost-flag
  Accepted 2026-12-31, proof id 61266, first solver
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
abbrev RG := List (Option WatchNotif)
def cs (l : RG) : Nat := (l.filter Option.isSome).length
theorem c1 (a : Option WatchNotif) (l : RG) : cs (a :: l) = cs l + if a.isSome then 1 else 0 := by
  unfold cs; rw [List.filter_cons]; cases a.isSome <;> simp
theorem sg (l : RG) : ∀ i v, (setAt l i v).length = l.length ∧ (∀ j, j ≠ i → getAt (setAt l i v) j = getAt l j) ∧ (i < l.length → getAt (setAt l i v) i = v ∧ cs (setAt l i v) + (if (getAt l i).isSome then 1 else 0) = cs l + if v.isSome then 1 else 0) := by
  induction l with
  | nil => intro i v; exact ⟨rfl, fun j _ => rfl, fun h => absurd h (Nat.not_lt_zero _)⟩
  | cons a t ih =>
    intro i v; cases i with
    | zero => refine ⟨rfl, fun j h => ?_, fun _ => ⟨rfl, ?_⟩⟩
              · cases j with
                | zero => exact absurd rfl h
                | succ j => rfl
              · show cs (v :: t) + (if a.isSome then 1 else 0) = cs (a :: t) + _
                rw [c1, c1]; omega
    | succ i =>
      obtain ⟨i1, i2, i3⟩ := ih i v; refine ⟨congrArg (· + 1) i1, fun j h => ?_, fun h => ?_⟩
      · cases j with
        | zero => rfl
        | succ j => exact i2 j (fun q => h (by rw [q]))
      · obtain ⟨j1, j2⟩ := i3 (Nat.lt_of_succ_lt_succ h); refine ⟨j1, ?_⟩
        show cs (a :: setAt t i v) + (if (getAt t i).isSome then 1 else 0) = cs (a :: t) + _
        rw [c1, c1]; omega
theorem md (k h R : Nat) (a : k < h) (b : h - k < R) : k % R ≠ h % R := fun e => by
  have := Nat.sub_mod_eq_zero_of_mod_eq e.symm; rw [Nat.mod_eq_of_lt b] at this; omega
def P (R : Nat) (l : RG) (t h : Nat) : Prop := l.length = R ∧ t ≤ h ∧ h - t ≤ R ∧ cs l = h - t ∧ ∀ i, i < R → ((getAt l i).isSome = true ↔ ∃ k, t ≤ k ∧ k < h ∧ k % R = i)
theorem pu (R : Nat) (l : RG) (t h : Nat) (p : P R l t h) (g : h - t < R) (v : WatchNotif) : P R (setAt l (h % R) (some v)) t (h + 1) ∧ getAt (setAt l (h % R) (some v)) (h % R) = some v ∧ ∀ j, j ≠ h % R → getAt (setAt l (h % R) (some v)) j = getAt l j := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := p; have m : h % R < R := Nat.mod_lt _ (by omega)
  obtain ⟨s1, s2, s3⟩ := sg l (h % R) (some v); obtain ⟨s3, s4⟩ := s3 (by omega)
  have z : (getAt l (h % R)).isSome = false := Bool.eq_false_iff.2 fun q => by obtain ⟨k, k1, k2, k3⟩ := (p5 _ m).1 q; exact md k h R k2 (by omega) k3
  rw [z] at s4; simp at s4
  refine ⟨⟨s1.trans p1, by omega, by omega, by omega, fun i hi => ?_⟩, s3, s2⟩
  by_cases c : i = h % R
  · rw [c, s3]; exact ⟨fun _ => ⟨h, p2, Nat.lt_succ_self _, rfl⟩, fun _ => rfl⟩
  · rw [s2 i c, p5 i hi]; constructor
    · intro ⟨k, k1, k2, k3⟩; exact ⟨k, k1, by omega, k3⟩
    · intro ⟨k, k1, k2, k3⟩; refine ⟨k, k1, ?_, k3⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ k2) with q | q
      · exact q
      · exact absurd (by rw [← k3, q]) c
theorem po (R : Nat) (l : RG) (t h : Nat) (p : P R l t h) (g : t < h) : (getAt l (t % R)).isSome = true ∧ P R (setAt l (t % R) none) (t + 1) h := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := p; have m : t % R < R := Nat.mod_lt _ (by omega)
  obtain ⟨s1, s2, s3⟩ := sg l (t % R) none; obtain ⟨s3, s4⟩ := s3 (by omega)
  have z := (p5 _ m).2 ⟨t, Nat.le_refl _, g, rfl⟩; rw [z] at s4; simp at s4
  refine ⟨z, s1.trans p1, g, by omega, by omega, fun i hi => ?_⟩
  by_cases c : i = t % R
  · rw [c, s3]; refine ⟨fun q => (by cases q), fun ⟨k, k1, k2, k3⟩ => ?_⟩; exact absurd k3.symm (md t k R k1 (by omega))
  · rw [s2 i c, p5 i hi]; constructor
    · intro ⟨k, k1, k2, k3⟩; refine ⟨k, ?_, k2, k3⟩
      rcases Nat.lt_or_eq_of_le k1 with q | q
      · exact q
      · exact absurd (by rw [← k3, q]) c
    · intro ⟨k, k1, k2, k3⟩; exact ⟨k, by omega, k2, k3⟩
theorem vp (s : WatchQueueState) (h : ValidWatchQueue s) : P s.ringSize s.ring s.tail s.head := by
  obtain ⟨-, h2, h3, h4, h5, -, -, -, -, h10⟩ := h; exact ⟨h2, h3, h4, h5, h10⟩
theorem fin (s : WatchQueueState) (p : P s.ringSize s.ring s.tail s.head) (a : 2 ≤ s.ringSize) (b : s.head = s.postedEvents + s.lossRecordsInserted) (c : s.tail = s.readLog.length) (d : s.postedEvents + s.droppedEvents = s.attemptedEvents) (e : s.lossRecordsInserted + (if s.loseNotification then 1 else 0) ≤ s.droppedEvents) : ValidWatchQueue s := by
  obtain ⟨h2, h3, h4, h5, h10⟩ := p; exact ⟨a, h2, h3, h4, h5, b, c, d, e, h10⟩
theorem me (n : Nat) : (mkEmptyRing n).length = n ∧ cs (mkEmptyRing n) = 0 ∧ ∀ i, getAt (mkEmptyRing n) i = none := by
  induction n with
  | zero => exact ⟨rfl, rfl, fun _ => rfl⟩
  | succ n ih => refine ⟨congrArg (· + 1) ih.1, by simp only [mkEmptyRing, c1, ih.2.1]; rfl, fun i => ?_⟩
                 cases i with
                 | zero => rfl
                 | succ i => exact ih.2.2 i
theorem ini (n : Nat) (h : 2 ≤ n) : ValidWatchQueue (initWq n) := fin _ ⟨(me n).1, Nat.le_refl _, Nat.zero_le _, (me n).2.1, fun i _ => by
  simp only [initWq]; rw [(me n).2.2 i]; exact ⟨fun q => (by cases q), fun ⟨k, _, k2, _⟩ => absurd k2 (Nat.not_lt_zero _)⟩⟩ h rfl rfl rfl (Nat.le_refl _)
theorem step_ok (s : WatchQueueState) (o : WqOp) (h : ValidWatchQueue s) : ValidWatchQueue (stepWq s o) := by
  have p := vp s h; have ⟨a, _, _, _, _, b, c, d, e, _⟩ := h
  cases o with
  | postEvent v =>
    simp only [stepWq]; split
    · exact fin _ p a b c (by (try dsimp only); omega) (by (try dsimp only); split at e <;> simp <;> omega)
    · rename_i z; have q := (pu _ _ _ _ p (by omega) .metaLoss).1; split
      · rename_i f; rw [f] at e; simp at e; split
        · exact fin _ q a (by (try dsimp only); omega) c (by (try dsimp only); omega) (by simp; omega)
        · rename_i y; exact fin _ (pu _ _ _ _ q (by omega) (.event v)).1 a (by (try dsimp only); omega) c (by (try dsimp only); omega) (by simp; omega)
      · rename_i f; exact fin _ (pu _ _ _ _ p (by omega) (.event v)).1 a (by (try dsimp only); omega) c (by (try dsimp only); omega) (by (try dsimp only); simp [f] at e ⊢; omega)
  | readNotif =>
    simp only [stepWq]; split
    · exact h
    · split
      · exact h
      · exact fin _ (po _ _ _ _ p (by omega)).2 a b (by simp; exact c) d e
theorem c6 (s : WatchQueueState) (v : Nat) (h : ValidWatchQueue s) (f : s.loseNotification = true) (g : s.head - s.tail + 1 < s.ringSize) : getAt (stepWq s (.postEvent v)).ring (s.head % s.ringSize) = some .metaLoss ∧ getAt (stepWq s (.postEvent v)).ring ((s.head + 1) % s.ringSize) = some (.event v) := by
  have p := vp s h; have t := h.2.2.1; obtain ⟨q, q1, q2⟩ := pu _ _ _ _ p (by omega) .metaLoss; obtain ⟨r, r1, r2⟩ := pu _ _ _ _ q (by omega) (.event v)
  simp only [stepWq, f]; rw [if_neg (by omega), if_pos trivial, if_neg (by omega)]
  exact ⟨(r2 _ (md _ _ _ (by omega) (by omega))).trans q1, r1⟩
theorem c12 (s : WatchQueueState) (h : ValidWatchQueue s) (g : s.tail < s.head) : (stepWq s .readNotif).tail = s.tail + 1 ∧ (stepWq s .readNotif).readLog.length = s.readLog.length + 1 ∧ (stepWq s .readNotif).rejectCount = s.rejectCount := by
  have q := (po _ _ _ _ (vp s h) g).1; simp only [stepWq]; rw [if_neg (by omega)]
  cases e : getAt s.ring (s.tail % s.ringSize) with
  | none => rw [e] at q; cases q
  | some n => exact ⟨rfl, by simp, rfl⟩
--nohint cs
--nohint c1
--nohint sg
--nohint md
--nohint P
--nohint pu
--nohint po
--nohint vp
--nohint fin
--nohint me
--nohint ini
--nohint c6
--nohint c12



theorem run_ok (ops : List WqOp) : ∀ s, ValidWatchQueue s → ValidWatchQueue (runWq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i h; exact run_ok _ _ (ini _ h)
  · (simp_all [getAt, setAt, mkEmptyRing, initWq, stepWq, runWq, ValidWatchQueue, wqWitness]; done)
  · (simp_all [getAt, setAt, mkEmptyRing, initWq, stepWq, runWq, ValidWatchQueue, wqWitness]; done)
  · (simp_all [getAt, setAt, mkEmptyRing, initWq, stepWq, runWq, ValidWatchQueue, wqWitness]; done)
  · (simp_all [getAt, setAt, mkEmptyRing, initWq, stepWq, runWq, ValidWatchQueue, wqWitness]; done)
  · (simp_all [getAt, setAt, mkEmptyRing, initWq, stepWq, runWq, ValidWatchQueue, wqWitness]; done)
  · rename_i h f g; exact (c6 _ _ h f g).1
  · rename_i h f g; exact (c6 _ _ h f g).2
  · grind [ValidWatchQueue, stepWq, getAt, setAt, mkEmptyRing]
  · grind [ValidWatchQueue, stepWq, getAt, setAt, mkEmptyRing]
  · grind [ValidWatchQueue, stepWq, getAt, setAt, mkEmptyRing]
  · grind [ValidWatchQueue, stepWq, getAt, setAt, mkEmptyRing]
  · rename_i h g; exact (c12 _ h g).1
  · rename_i h g; exact (c12 _ h g).2.1
  · rename_i h g; exact (c12 _ h g).2.2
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
