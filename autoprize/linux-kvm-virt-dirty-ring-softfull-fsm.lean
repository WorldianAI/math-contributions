/-
  AutoPrize (autoprize.org), problem linux-kvm-virt-dirty-ring-softfull-fsm
  Accepted 2026-12-31, proof id 60027, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem updateDirtyEntry_length (k : Nat) (fn : DirtyEntry → DirtyEntry) (l : List DirtyEntry) : (updateDirtyEntry k fn l).length = l.length := by
  induction l <;> first | grind [updateDirtyEntry] | grind (splits := 20) [updateDirtyEntry, Option.isSome]
theorem NoDupDirtySlot_append (l : List DirtyEntry) (a : DirtyEntry) (h : NoDupDirtySlot l) (h2 : ∀ x ∈ l, x.slotIdx ≠ a.slotIdx) : NoDupDirtySlot (l ++ [a]) := by
  induction l <;> first | grind [NoDupDirtySlot] | grind (splits := 20) [NoDupDirtySlot, Option.isSome]
theorem NoDupDirtySlot_cat_slotIdx (l m : List DirtyEntry) : NoDupDirtySlot (l ++ m) ↔ NoDupDirtySlot l ∧ NoDupDirtySlot m ∧ ∀ x ∈ l, ∀ y ∈ m, x.slotIdx ≠ y.slotIdx := by
  induction l <;> first | grind [NoDupDirtySlot] | grind (splits := 20) [NoDupDirtySlot, Option.isSome]
theorem NoDupDirtySlot_n_hh (l : List DirtyEntry) : (NoDupDirtySlot l) ↔ (l.map (·.slotIdx)).Nodup := by
  induction l with
  | nil => simp [NoDupDirtySlot]
  | cons a0 t ih => simp only [NoDupDirtySlot, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupDirtySlot_ap_id (a : DirtyEntry) (l : List DirtyEntry) (h : NoDupDirtySlot l) (h2 : ∀ x ∈ l, x.slotIdx ≠ a.slotIdx) : NoDupDirtySlot (l ++ [a]) := by
  rw [NoDupDirtySlot_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateDirtyEntry_slotIdx_s_hh (pos : Nat) (f : DirtyEntry → DirtyEntry) (l : List DirtyEntry) (hf_f : ∀ x, (f x).slotIdx = x.slotIdx) : ((updateDirtyEntry pos f l).map (·.slotIdx)).Sublist (l.map (·.slotIdx)) := by
  induction l with
  | nil => simp [updateDirtyEntry]
  | cons a0 t ih =>
    simp only [updateDirtyEntry, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupDirtySlot_updateDirtyEntry_id (pos : Nat) (f : DirtyEntry → DirtyEntry) (l : List DirtyEntry) (hf_f : ∀ x, (f x).slotIdx = x.slotIdx) (h : NoDupDirtySlot l) : NoDupDirtySlot (updateDirtyEntry pos f l) := by
  rw [NoDupDirtySlot_n_hh] at h ⊢; exact h.sublist (updateDirtyEntry_slotIdx_s_hh pos f l hf_f)
--w138
theorem md (R r k : Nat) (hR : 0 < R) (hk : k < R) : (r + k) % R = if r % R + k < R then r % R + k else r % R + k - R := by
  have := Nat.mod_lt r hR; rw [Nat.add_mod, Nat.mod_eq_of_lt hk]; split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
theorem iw (R r d i : Nat) (hR : 0 < R) (h1 : r ≤ d) (h2 : d - r ≤ R) (hi : i < R) : inActiveWindow R r d i = true ↔ ∃ k, k < d - r ∧ (r + k) % R = i := by
  have ha := Nat.mod_lt r hR
  have key : ∀ u, u ≤ R → ((∃ k, k < u ∧ (r + k) % R = i) ↔ (if r % R ≤ i then i - r % R else i + R - r % R) < u) := by
    intro u hu; constructor
    · rintro ⟨k, k1, k2⟩; rw [md R r k hR (by omega)] at k2; split at k2 <;> split <;> omega
    · intro g; refine ⟨_, g, ?_⟩; rw [md R r _ hR (by split <;> omega)]; split <;> split <;> omega
  rw [key _ h2]; unfold inActiveWindow; dsimp only; by_cases c : r = d
  · subst c; simp
  · rw [if_neg (by simpa using c)]; by_cases e : R ≤ d - r
    · rw [if_pos e]; simp; split <;> omega
    · rw [if_neg e]; have q := md R r (d - r) hR (by omega); rw [show r + (d - r) = d by omega] at q; rw [q]
      split <;> split <;> simp <;> split <;> omega
theorem ud (p : Nat) (f : DirtyEntry → DirtyEntry) (hf : ∀ x, (f x).slotIdx = x.slotIdx) (l : List DirtyEntry) (hn : NoDupDirtySlot l) : (updateDirtyEntry p f l).length = l.length ∧ NoDupDirtySlot (updateDirtyEntry p f l) ∧ ∀ x ∈ updateDirtyEntry p f l, (x ∈ l ∧ x.slotIdx ≠ p) ∨ ∃ y ∈ l, y.slotIdx = p ∧ x = f y := by
  induction l with
  | nil => simp [updateDirtyEntry, NoDupDirtySlot]
  | cons a t ih => obtain ⟨a1, a2, a3⟩ := ih hn.2; simp only [updateDirtyEntry]; split
                   · rename_i c; simp at c; refine ⟨rfl, ⟨fun x hx => by rw [hf]; exact hn.1 x hx, hn.2⟩, fun x hx => ?_⟩
                     rcases List.mem_cons.1 hx with g | g
                     · exact Or.inr ⟨a, by simp, c, g⟩
                     · exact Or.inl ⟨by simp [g], fun e => hn.1 x g (c.trans e.symm)⟩
                   · rename_i c; simp at c; refine ⟨by simp [a1], ⟨fun x hx => ?_, a2⟩, fun x hx => ?_⟩
                     · rcases a3 x hx with g | ⟨y, y1, y2, y3⟩
                       · exact hn.1 x g.1
                       · rw [y3, hf]; exact hn.1 y y1
                     · rcases List.mem_cons.1 hx with g | g
                       · rw [g]; exact Or.inl ⟨by simp, c⟩
                       · rcases a3 x g with r | ⟨y, y1, y2⟩
                         · exact Or.inl ⟨by simp [r.1], r.2⟩
                         · exact Or.inr ⟨y, by simp [y1], y2⟩
theorem cr (R b : Nat) : ∀ k l, NoDupDirtySlot l → (clearRingRange R b k l).length = l.length ∧ NoDupDirtySlot (clearRingRange R b k l) ∧ ∀ x ∈ clearRingRange R b k l, ∃ y ∈ l, x.slotIdx = y.slotIdx ∧ (((∀ j, j < k → (b + j) % R ≠ y.slotIdx) ∧ x.dirty = y.dirty) ∨ ((∃ j, j < k ∧ (b + j) % R = y.slotIdx) ∧ x.dirty = false)) := by
  intro k; induction k with
  | zero => intro l h; exact ⟨rfl, h, fun x hx => ⟨x, hx, rfl, Or.inl ⟨by simp, rfl⟩⟩⟩
  | succ k ih => intro l h; have u := ud ((b + k) % R) (fun e => { e with dirty := false, gfn := 0 }) (fun _ => rfl) l h; obtain ⟨p, q, r⟩ := ih _ u.2.1
                 refine ⟨p.trans u.1, q, fun x hx => ?_⟩; obtain ⟨y, y1, y2, y3⟩ := r x hx
                 rcases u.2.2 y y1 with g | ⟨z, z1, z2, z3⟩
                 · refine ⟨y, g.1, y2, y3.elim (fun w => Or.inl ⟨fun j hj => ?_, w.2⟩) (fun w => Or.inr ⟨?_, w.2⟩)⟩
                   · by_cases e : j = k
                     · rw [e]; exact fun v => g.2 v.symm
                     · exact w.1 j (by omega)
                   · obtain ⟨j, j1, j2⟩ := w.1; exact ⟨j, by omega, j2⟩
                 · refine ⟨z, z1, by rw [y2, z3], Or.inr ⟨⟨k, by omega, z2.symm⟩, ?_⟩⟩
                   rcases y3 with w | w
                   · rw [w.2, z3]
                   · exact w.2
theorem v1 (s : DirtyRingState) (g : Nat) (h : ValidDirtyRing s) (c : s.dirtyIndex - s.resetIndex < s.ringSize) : ValidDirtyRing { s with entries := updateDirtyEntry (s.dirtyIndex % s.ringSize) (fun e => { e with dirty := true, gfn := g }) s.entries, dirtyIndex := s.dirtyIndex + 1, softFullExit := !(s.dirtyIndex + 1 - s.resetIndex < s.softLimit), pushedTotal := s.pushedTotal + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := h; have u := ud (s.dirtyIndex % s.ringSize) (fun e => { e with dirty := true, gfn := g }) (fun _ => rfl) _ b5
  refine ⟨b1, b2, b3, u.1.trans b4, u.2.1, by dsimp only; omega, by dsimp only; omega, rfl, by dsimp only; omega, fun x hx => ?_⟩
  have W : ∀ i, i < s.ringSize → _ := fun i hi => iw s.ringSize s.resetIndex (s.dirtyIndex + 1) i (by omega) (by omega) (by omega) hi
  have last : (s.resetIndex + (s.dirtyIndex - s.resetIndex)) % s.ringSize = s.dirtyIndex % s.ringSize := by congr 1; omega
  rcases u.2.2 x hx with g | ⟨y, y1, y2, y3⟩
  · have z := b10 x g.1; refine ⟨z.1, z.2.trans ?_⟩; dsimp only; rw [Bool.eq_iff_iff, W _ z.1, iw _ _ _ _ (by omega) b6 b7 z.1]; constructor
    · rintro ⟨k, k1, k2⟩; exact ⟨k, by omega, k2⟩
    · rintro ⟨k, k1, k2⟩; by_cases e : k = s.dirtyIndex - s.resetIndex
      · rw [e, last] at k2; exact absurd k2.symm g.2
      · exact ⟨k, by omega, k2⟩
  · have z := b10 y y1; rw [y3]; refine ⟨z.1, ?_⟩; exact ((W _ z.1).2 ⟨s.dirtyIndex - s.resetIndex, by omega, by rw [last]; exact y2.symm⟩).symm
theorem v2 (s : DirtyRingState) (n : Nat) (h : ValidDirtyRing s) (c : (decide (0 < n) && decide (n ≤ s.dirtyIndex - s.resetIndex)) = true) : ValidDirtyRing { s with entries := clearRingRange s.ringSize s.resetIndex n s.entries, resetIndex := s.resetIndex + n, softFullExit := !(s.dirtyIndex - (s.resetIndex + n) < s.softLimit), harvestedTotal := s.harvestedTotal + n } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := h; simp at c; have u := cr s.ringSize s.resetIndex n _ b5
  refine ⟨b1, b2, b3, u.1.trans b4, u.2.1, by dsimp only; omega, by dsimp only; omega, rfl, by dsimp only; omega, fun x hx => ?_⟩
  obtain ⟨y, y1, y2, y3⟩ := u.2.2 x hx; have z := b10 y y1; rw [y2]; refine ⟨z.1, ?_⟩; dsimp only
  have W := iw s.ringSize (s.resetIndex + n) s.dirtyIndex y.slotIdx (by omega) (by omega) (by omega) z.1
  have V := iw s.ringSize s.resetIndex s.dirtyIndex y.slotIdx (by omega) b6 b7 z.1; rw [← z.2] at V
  rcases y3 with w | w
  · rw [w.2, Bool.eq_iff_iff, W, V]; constructor
    · rintro ⟨k, k1, k2⟩; by_cases e : k < n
      · exact absurd k2 (w.1 k e)
      · exact ⟨k - n, by clear W V; omega, by clear W V; rw [← k2]; congr 1; omega⟩
    · rintro ⟨k, k1, k2⟩; exact ⟨n + k, by clear W V; omega, by clear W V; rw [← k2]; congr 1; omega⟩
  · rw [w.2]; symm; rw [Bool.eq_false_iff]; intro g; obtain ⟨k, k1, k2⟩ := W.1 g; obtain ⟨j, j1, j2⟩ := w.1; clear W V
    rw [Nat.add_assoc, md _ _ _ (by omega) (by omega)] at k2; rw [md _ _ _ (by omega) (by omega)] at j2; split at k2 <;> split at j2 <;> omega
--stepalt have q := v1 s _ hv0 (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v2 s _ hv0 (by assumption); first | exact q.1 | exact q.2

--nohint md
--nohint iw
--nohint ud
--nohint cr
--nohint v1
--nohint v2
theorem lud (p : Nat) (f : DirtyEntry → DirtyEntry) (l : List DirtyEntry) : (updateDirtyEntry p f l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updateDirtyEntry]; split <;> simp [ih]
theorem lcr (r i : Nat) : ∀ n l, (clearRingRange r i n l).length = l.length := by
  intro n; induction n with
  | zero => intro l; rfl
  | succ n ih => intro l; simp only [clearRingRange]; rw [ih, lud]
theorem lsz (s : DirtyRingState) (op : DirtyRingOp) : (stepDirtyRing s op).entries.length = s.entries.length := by
  cases op <;> simp only [stepDirtyRing] <;> split <;> first | rfl | exact lud _ _ _ | exact lcr _ _ _ _
theorem lrz (ops : List DirtyRingOp) : ∀ s, (runDirtyRing s ops).entries.length = s.entries.length := by
  induction ops with
  | nil => intro s; rfl
  | cons o r ih => intro s; exact (ih _).trans (lsz s o)
theorem mkz : ∀ n, (∀ c ∈ mkDirtyEntries n, c.slotIdx < n ∧ c.dirty = false) ∧ NoDupDirtySlot (mkDirtyEntries n) ∧ (mkDirtyEntries n).length = n := by
  have ap : ∀ (l : List DirtyEntry) (a : DirtyEntry), (∀ x ∈ l, x.slotIdx ≠ a.slotIdx) → NoDupDirtySlot l → NoDupDirtySlot (l ++ [a]) := by
    intro l a; induction l with
    | nil => intro _ _; exact ⟨by simp, trivial⟩
    | cons b t ih => intro h1 h2; refine ⟨fun x hx => ?_, ih (fun x hx => h1 x (by simp [hx])) h2.2⟩
                     rcases List.mem_append.1 hx with g | g
                     · exact h2.1 x g
                     · simp at g; rw [g]; exact h1 b (by simp)
  intro n; induction n with
  | zero => exact ⟨by simp [mkDirtyEntries], trivial, rfl⟩
  | succ n ih => refine ⟨fun c hc => ?_, ap _ _ (fun x hx => Nat.ne_of_lt (ih.1 x hx).1) ih.2.1, by simp [mkDirtyEntries, ih.2.2]⟩
                 rcases List.mem_append.1 hc with g | g
                 · have := ih.1 c g; exact ⟨by omega, this.2⟩
                 · simp only [List.mem_singleton] at g; rw [g]; exact ⟨by simp, rfl⟩
theorem iz (a b : Nat) : ValidDirtyRing (initDirtyRing a b) := by
  have h1 : 4 ≤ (if a < 4 then 4 else a) := by split <;> omega
  obtain ⟨p, q, r⟩ := mkz (if a < 4 then 4 else a)
  have h2 : 0 < (if (b == 0) = true then 1 else if (if a < 4 then 4 else a) ≤ b then (if a < 4 then 4 else a) - 1 else b) ∧ (if (b == 0) = true then 1 else if (if a < 4 then 4 else a) ≤ b then (if a < 4 then 4 else a) - 1 else b) < (if a < 4 then 4 else a) := by
    generalize (if a < 4 then 4 else a) = c at h1 ⊢; by_cases z : b = 0
    · simp [z]; omega
    · simp only [beq_iff_eq, z, if_false]; split <;> omega
  refine ⟨h1, by simp only [initDirtyRing]; omega, by simp only [initDirtyRing]; omega, r, q, Nat.le_refl _, by simp [initDirtyRing], ?_, rfl, fun e he => ⟨(p e he).1, by rw [(p e he).2]; simp [initDirtyRing, inActiveWindow]⟩⟩
  have : 0 < (initDirtyRing a b).softLimit := by simp only [initDirtyRing]; omega
  show false = !decide (0 - 0 < (initDirtyRing a b).softLimit); simp [this]
--nohint lud
--nohint lcr
--nohint lsz
--nohint lrz
--nohint mkz
--nohint iz
--genstep
theorem step_ok (s : DirtyRingState) (op : DirtyRingOp) (h : ValidDirtyRing s) : ValidDirtyRing (stepDirtyRing s op) := by
  have hv0 := h
  cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | exact hv0 | (exact v1 s _ hv0 (by assumption)) | (exact v2 s _ hv0 (by assumption)) | (simp only [ValidDirtyRing] at h ⊢; (repeat' (with_reducible apply And.intro)) <;> first | (assumption) | omega | (simp_all; done) | (simp_all; omega) | grind [inActiveWindow, updateDirtyEntry, clearRingRange, mkDirtyEntries, NoDupDirtySlot] | simp_all [inActiveWindow, updateDirtyEntry, clearRingRange, mkDirtyEntries, NoDupDirtySlot] | skip)
--endgenstep


theorem run_ok (ops : List DirtyRingOp) : ∀ s, ValidDirtyRing s → ValidDirtyRing (runDirtyRing s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

theorem rzz (ops : List DirtyRingOp) : ∀ s : DirtyRingState, ValidDirtyRing s → ValidDirtyRing (runDirtyRing s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons o r ih => intro s h; exact ih _ (step_ok s o h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i a b ops
    exact rzz ops _ (iz a b)
  · rename_i s ops
    exact lrz ops s
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [inActiveWindow, updateDirtyEntry, clearRingRange, mkDirtyEntries, NoDupDirtySlot, updateDirtyEntry_length, NoDupDirtySlot_append, NoDupDirtySlot_cat_slotIdx, NoDupDirtySlot_ap_id, NoDupDirtySlot_updateDirtyEntry_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | rfl | grind [inActiveWindow, updateDirtyEntry, clearRingRange, mkDirtyEntries, NoDupDirtySlot, updateDirtyEntry_length, NoDupDirtySlot_append, NoDupDirtySlot_cat_slotIdx, NoDupDirtySlot_ap_id, NoDupDirtySlot_updateDirtyEntry_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [inActiveWindow, updateDirtyEntry, clearRingRange, mkDirtyEntries, NoDupDirtySlot, updateDirtyEntry_length, NoDupDirtySlot_append, NoDupDirtySlot_cat_slotIdx, NoDupDirtySlot_ap_id, NoDupDirtySlot_updateDirtyEntry_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | rfl | grind [inActiveWindow, updateDirtyEntry, clearRingRange, mkDirtyEntries, NoDupDirtySlot, updateDirtyEntry_length, NoDupDirtySlot_append, NoDupDirtySlot_cat_slotIdx, NoDupDirtySlot_ap_id, NoDupDirtySlot_updateDirtyEntry_id]))
  · (simp_all [inActiveWindow, updateDirtyEntry, clearRingRange, mkDirtyEntries, initDirtyRing, stepDirtyRing, runDirtyRing, NoDupDirtySlot, ValidDirtyRing, dirtyRingWitnessTrace, updateDirtyEntry_length, NoDupDirtySlot_append, NoDupDirtySlot_cat_slotIdx, NoDupDirtySlot_ap_id, NoDupDirtySlot_updateDirtyEntry_id]; done)
  · (simp_all [inActiveWindow, updateDirtyEntry, clearRingRange, mkDirtyEntries, initDirtyRing, stepDirtyRing, runDirtyRing, NoDupDirtySlot, ValidDirtyRing, dirtyRingWitnessTrace, updateDirtyEntry_length, NoDupDirtySlot_append, NoDupDirtySlot_cat_slotIdx, NoDupDirtySlot_ap_id, NoDupDirtySlot_updateDirtyEntry_id]; done)
  · (simp_all [inActiveWindow, updateDirtyEntry, clearRingRange, mkDirtyEntries, initDirtyRing, stepDirtyRing, runDirtyRing, NoDupDirtySlot, ValidDirtyRing, dirtyRingWitnessTrace, updateDirtyEntry_length, NoDupDirtySlot_append, NoDupDirtySlot_cat_slotIdx, NoDupDirtySlot_ap_id, NoDupDirtySlot_updateDirtyEntry_id]; done)
  · grind [ValidDirtyRing, stepDirtyRing, inActiveWindow, updateDirtyEntry, clearRingRange, mkDirtyEntries, NoDupDirtySlot, updateDirtyEntry_length, NoDupDirtySlot_append, NoDupDirtySlot_cat_slotIdx, NoDupDirtySlot_ap_id, NoDupDirtySlot_updateDirtyEntry_id]
  · grind [ValidDirtyRing, stepDirtyRing, inActiveWindow, updateDirtyEntry, clearRingRange, mkDirtyEntries, NoDupDirtySlot, updateDirtyEntry_length, NoDupDirtySlot_append, NoDupDirtySlot_cat_slotIdx, NoDupDirtySlot_ap_id, NoDupDirtySlot_updateDirtyEntry_id]
  · (simp_all [inActiveWindow, updateDirtyEntry, clearRingRange, mkDirtyEntries, initDirtyRing, stepDirtyRing, runDirtyRing, NoDupDirtySlot, ValidDirtyRing, dirtyRingWitnessTrace, updateDirtyEntry_length, NoDupDirtySlot_append, NoDupDirtySlot_cat_slotIdx, NoDupDirtySlot_ap_id, NoDupDirtySlot_updateDirtyEntry_id]; done)
  · (simp_all [inActiveWindow, updateDirtyEntry, clearRingRange, mkDirtyEntries, initDirtyRing, stepDirtyRing, runDirtyRing, NoDupDirtySlot, ValidDirtyRing, dirtyRingWitnessTrace, updateDirtyEntry_length, NoDupDirtySlot_append, NoDupDirtySlot_cat_slotIdx, NoDupDirtySlot_ap_id, NoDupDirtySlot_updateDirtyEntry_id]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
