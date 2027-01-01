/-
  AutoPrize (autoprize.org), problem linux-trace-ringbuf-subbuf-swap-exclusivity
  Accepted 2026-12-31, proof id 61112, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumRingEvents_append (l m : List SubBuf) : sumRingEvents (l ++ m) = sumRingEvents l + sumRingEvents m := by
  induction l <;> first | grind [sumRingEvents] | grind (splits := 20) [sumRingEvents, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem sumRingEvents_app_add  (l m : List SubBuf) : sumRingEvents  (l ++ m) = sumRingEvents  l + sumRingEvents  m := by
  induction l <;> first | grind [sumRingEvents] | grind (splits := 20) [sumRingEvents, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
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
theorem NoDupNat_SubBuf_pageId_uq_hh (l : List SubBuf) (hn : NoDupNat (l.map (·.pageId))) (x y : SubBuf) (hx : x ∈ l) (hy : y ∈ l) (e : x.pageId = y.pageId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_SubBuf_pageId_ax_hh (l : List SubBuf) (a : SubBuf) (hn : NoDupNat (l.map (·.pageId))) (h : ∀ y ∈ l, y.pageId ≠ a.pageId) : NoDupNat ((l ++ [a]).map (·.pageId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem sumRingEvents_ml_hh  (l : List SubBuf) (e : SubBuf) (h : e ∈ l) : sumRingEvents  [e] ≤ sumRingEvents  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumRingEvents]; omega
                    · have := ih g; simp only [sumRingEvents] at *; omega
grind_pattern sumRingEvents_ml_hh => sumRingEvents  l, e ∈ l
--auto
theorem rf (h t i : Nat) : inCyclicRange h t i = false ↔ (h ≤ t ∧ (i < h ∨ t < i)) ∨ (t < h ∧ i < h ∧ t < i) := by
  simp only [inCyclicRange]; split
  · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  · simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
theorem md (t n : Nat) (h : t < n) : ((t + 1) % n = 0 ∧ t + 1 = n) ∨ ((t + 1) % n = t + 1 ∧ t + 1 < n) := by
  by_cases z : t + 1 = n
  · exact Or.inl ⟨by rw [z]; exact Nat.mod_self n, z⟩
  · exact Or.inr ⟨Nat.mod_eq_of_lt (by omega), by omega⟩
theorem gl (i : Nat) (l : List SubBuf) (p : SubBuf) (e : getAt i l = some p) : p ∈ l ∧ i < l.length := by
  induction l generalizing i with
  | nil => cases i <;> cases e
  | cons a r ih => cases i with
    | zero => cases e; exact ⟨by simp, Nat.succ_pos _⟩
    | succ k => have := ih k e; exact ⟨List.mem_cons_of_mem _ this.1, Nat.succ_lt_succ this.2⟩
theorem gs (i j : Nat) (v : SubBuf) (l : List SubBuf) (h : i < l.length) : getAt j (setAt i v l) = if j = i then some v else getAt j l := by
  induction l generalizing i j with
  | nil => cases h
  | cons a r ih => cases i with
    | zero => cases j with
      | zero => rfl
      | succ m => rw [if_neg (by omega)]; rfl
    | succ k => cases j with
      | zero => rw [if_neg (by omega)]; rfl
      | succ m => show getAt m (setAt k v r) = _; rw [ih k m (Nat.lt_of_succ_lt_succ h)]; by_cases z : m = k
                  · rw [if_pos z, if_pos (by omega)]
                  · rw [if_neg z, if_neg (by omega)]; rfl
theorem sl (i : Nat) (v : SubBuf) (l : List SubBuf) : (setAt i v l).length = l.length := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons a r ih => cases i with
    | zero => rfl
    | succ k => exact congrArg (· + 1) (ih k)
theorem ss (i : Nat) (v p : SubBuf) (l : List SubBuf) (e : getAt i l = some p) : sumRingEvents (setAt i v l) + p.committedEvents = sumRingEvents l + v.committedEvents := by
  induction l generalizing i with
  | nil => cases i <;> cases e
  | cons a r ih => cases i with
    | zero => cases e; simp only [setAt, sumRingEvents]; omega
    | succ k => have := ih k e; simp only [setAt, sumRingEvents]; omega
theorem sm (i : Nat) (v : SubBuf) (l : List SubBuf) (x : SubBuf) (m : x ∈ setAt i v l) : x = v ∨ x ∈ l := by
  induction l generalizing i with
  | nil => cases i <;> cases m
  | cons a r ih => cases i with
    | zero => rcases List.mem_cons.1 m with m | m
              · exact Or.inl m
              · exact Or.inr (List.mem_cons_of_mem _ m)
    | succ k => rcases List.mem_cons.1 m with m | m
                · rw [m]; exact Or.inr (by simp)
                · exact (ih k m).imp id (List.mem_cons_of_mem _)
theorem im (i : Nat) (v p : SubBuf) (l : List SubBuf) (e : getAt i l = some p) (q : v.pageId = p.pageId) : (setAt i v l).map (·.pageId) = l.map (·.pageId) := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons a r ih => cases i with
    | zero => cases e; simp only [setAt, List.map_cons, q]
    | succ k => simp only [setAt, List.map_cons, ih k e]
theorem mp (l : List SubBuf) (x : SubBuf) (m : x ∈ l) : x.pageId ∈ l.map (·.pageId) := List.mem_map.2 ⟨x, m, rfl⟩
theorem sw (i : Nat) (v p : SubBuf) (l : List SubBuf) (e : getAt i l = some p) (h : NoDupNat (v.pageId :: l.map (·.pageId))) : NoDupNat (p.pageId :: (setAt i v l).map (·.pageId)) := by
  induction l generalizing i with
  | nil => cases i <;> cases e
  | cons a r ih =>
    obtain ⟨h1, h2, h3⟩ := h; simp only [List.map_cons, List.mem_cons, not_or] at h1
    cases i with
    | zero => cases e; exact ⟨fun m => (List.mem_cons.1 m).elim (fun k => h1.1 k.symm) h2, h1.2, h3⟩
    | succ k =>
      obtain ⟨i1, i2⟩ := ih k e ⟨h1.2, h3⟩; have g := gl k r p e
      refine ⟨?_, fun m => ?_, i2⟩
      · exact fun m => (List.mem_cons.1 m).elim (fun q => h2 (by show a.pageId ∈ _; rw [← show p.pageId = a.pageId from q]; exact mp r p g.1)) i1
      · obtain ⟨x, m, q⟩ := List.mem_map.1 m; rcases sm _ _ _ _ m with m | m
        · rw [m] at q; exact h1.1 q
        · exact h2 (by rw [← q]; exact mp r x m)
theorem step_ok (s : RbState) (o : RbOp) (h : ValidRb s) : ValidRb (stepRb s o) := by
  have ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b⟩ := h
  cases o with
  | setOverwrite v => exact h
  | readEvent =>
    simp only [stepRb]; split
    · exact h
    · rename_i z; simp only [beq_iff_eq] at z; exact ⟨a1, a2, a3, a4, a5, a6, by dsimp only; omega, a8, a9, by dsimp only; omega⟩
  | reserveAndCommit =>
    have M := md s.tailIdx s.numRingPages a5
    simp only [stepRb]; rcases e : getAt s.tailIdx s.ringPages with _ | p
    · exact h
    · have g := gl _ _ _ e; dsimp only; split
      · rename_i z
        refine ⟨a1, a2, by rw [sl]; exact a3, a4, a5, by dsimp only; rw [im _ { p with committedEvents := p.committedEvents + 1 } _ _ e rfl]; exact a6, a7, fun x m => ?_, fun i q c d f => ?_, ?_⟩
        · rcases sm _ _ _ x m with m | m
          · rw [m]; exact z
          · exact a8 x m
        · rw [gs _ _ _ _ g.2] at d; split at d
          · rename_i y; subst y; rw [rf] at f; dsimp only at f; omega
          · exact a9 i q c d f
        · have := ss _ { p with committedEvents := p.committedEvents + 1 } _ _ e; dsimp only at this ⊢; omega
      · split
        · rename_i y; have y : (s.tailIdx + 1) % s.numRingPages = s.headIdx := by simpa using y
          split
          · rcases e' : getAt s.headIdx s.ringPages with _ | r
            · exact h
            · have g' := gl _ _ _ e'; have N := md s.headIdx s.numRingPages a4; dsimp only; rw [y]
              refine ⟨a1, a2, by rw [sl]; exact a3, Nat.mod_lt _ (by omega), a4, by dsimp only; rw [im _ { r with committedEvents := 1 } _ _ e' rfl]; exact a6, a7, fun x m => ?_, fun i q c d f => ?_, ?_⟩
              · rcases sm _ _ _ x m with m | m
                · rw [m]; exact a2
                · exact a8 x m
              · rw [rf] at f; dsimp only at f c; omega
              · have := ss _ { r with committedEvents := 1 } _ _ e'; dsimp only at this ⊢; omega
          · exact h
        · rename_i y; have y : (s.tailIdx + 1) % s.numRingPages ≠ s.headIdx := by simpa using y
          rcases e' : getAt ((s.tailIdx + 1) % s.numRingPages) s.ringPages with _ | r
          · exact h
          · have g' := gl _ _ _ e'; have r0 := a9 _ r (by omega) e' ((rf _ _ _).2 (by omega)); dsimp only
            refine ⟨a1, a2, by rw [sl]; exact a3, a4, by dsimp only; omega, by dsimp only; rw [im _ { r with committedEvents := 1 } _ _ e' rfl]; exact a6, a7, fun x m => ?_, fun i q c d f => ?_, ?_⟩
            · rcases sm _ _ _ x m with m | m
              · rw [m]; exact a2
              · exact a8 x m
            · rw [gs _ _ _ _ g'.2] at d; rw [rf] at f; dsimp only at f c; split at d
              · omega
              · exact a9 i q c d ((rf _ _ _).2 (by omega))
            · have := ss _ { r with committedEvents := 1 } _ _ e'; dsimp only at this ⊢; omega
  | swapReaderPage =>
    simp only [stepRb]; split
    · exact h
    · rename_i z; have z : s.readerPage.committedEvents = 0 := by simpa using z
      rcases e : getAt s.headIdx s.ringPages with _ | p
      · exact h
      · have g := gl _ _ _ e; have N := md s.headIdx s.numRingPages a4; dsimp only; split
        · exact h
        · refine ⟨a1, a2, by rw [sl]; exact a3, ?_, a5, sw _ _ _ _ e a6, a8 _ g.1, fun x m => ?_, fun i q c d f => ?_, ?_⟩
          · dsimp only; split <;> omega
          · rcases sm _ _ _ x m with m | m
            · rw [m]; exact a7
            · exact a8 x m
          · rw [gs _ _ _ _ g.2] at d; rw [rf] at f; dsimp only at f c; split at d
            · cases d; exact z
            · refine a9 i q c d ((rf _ _ _).2 ?_); simp only [beq_iff_eq] at f; split at f <;> omega
          · have := ss _ s.readerPage _ _ e; dsimp only at this ⊢; omega
theorem mk (n : Nat) : (mkRingPages n).length = n ∧ sumRingEvents (mkRingPages n) = 0 ∧ (∀ x ∈ mkRingPages n, x.pageId < n ∧ x.committedEvents = 0) ∧ NoDupNat ((mkRingPages n).map (·.pageId)) := by
  have su : ∀ (l : List SubBuf) (k : Nat), sumRingEvents (l ++ [{ pageId := k, committedEvents := 0 }]) = sumRingEvents l := by
    intro l k; induction l with
    | nil => rfl
    | cons a r ih => show a.committedEvents + sumRingEvents (r ++ [{ pageId := k, committedEvents := 0 }]) = _ + _; rw [ih]
  have nd : ∀ (l : List Nat) (k : Nat), NoDupNat l → (∀ x ∈ l, x < k) → NoDupNat (l ++ [k]) := by
    intro l k; induction l with
    | nil => intro _ _; exact ⟨by simp, trivial⟩
    | cons a r ih => intro h q; refine ⟨?_, ih h.2 fun x m => q x (List.mem_cons_of_mem _ m)⟩
                     intro m; rcases List.mem_append.1 m with m | m
                     · exact h.1 m
                     · have := q a (by simp); have := List.mem_singleton.1 m; omega
  induction n with
  | zero => exact ⟨rfl, rfl, fun x m => (by cases m), trivial⟩
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih; simp only [mkRingPages]
    refine ⟨by simp [i1], by rw [su]; exact i2, fun x m => ?_, ?_⟩
    · rcases List.mem_append.1 m with m | m
      · exact ⟨Nat.lt_succ_of_lt (i3 x m).1, (i3 x m).2⟩
      · rw [List.mem_singleton.1 m]; exact ⟨Nat.lt_succ_self _, rfl⟩
    · rw [List.map_append]; refine nd _ _ i4 fun x m => ?_
      obtain ⟨y, m, q⟩ := List.mem_map.1 m; rw [← q]; exact (i3 y m).1
theorem ini (n c : Nat) (o : Bool) : ValidRb (initRb n c o) := by
  have H : ∀ n c, 2 ≤ n → 0 < c → ValidRb { numRingPages := n, pageCap := c, overwrite := o, ringPages := mkRingPages n, readerPage := { pageId := n, committedEvents := 0 }, headIdx := 0, tailIdx := 0, committedTotal := 0, consumedTotal := 0, overrunTotal := 0, droppedTotal := 0, swapTotal := 0, rejectTotal := 0 } := by
    intro n c h1 h2; obtain ⟨i1, i2, i3, i4⟩ := mk n
    refine ⟨h1, h2, i1, by dsimp only; omega, by dsimp only; omega, ⟨fun m => ?_, i4⟩, Nat.zero_le _, fun x m => by rw [(i3 x m).2]; exact Nat.zero_le _, fun i q _ d _ => (i3 q (gl _ _ _ d).1).2, by dsimp only; rw [i2]⟩
    obtain ⟨y, m, q⟩ := List.mem_map.1 m; have := (i3 y m).1; dsimp only at q; omega
  refine H _ _ ?_ ?_
  · split <;> omega
  · split
    · exact Nat.one_pos
    · rename_i z; simp only [beq_iff_eq] at z; omega
--nohint rf
--nohint md
--nohint gl
--nohint gs
--nohint sl
--nohint ss
--nohint sm
--nohint im
--nohint mp
--nohint sw
--nohint mk
--nohint ini



theorem run_ok (ops : List RbOp) : ∀ s, ValidRb s → ValidRb (runRb s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ (ini _ _ _)
  · rename_i a; exact (run_ok _ _ (ini _ _ _)).2.2.2.2.2.1.1 a
  · (simp_all [NoDupNat, mkRingPages, getAt, setAt, sumRingEvents, inCyclicRange, initRb, stepRb, runRb, ValidRb, rbWitnessTrace, sumRingEvents_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRingEvents_app_add]; done)
  · (simp_all [NoDupNat, mkRingPages, getAt, setAt, sumRingEvents, inCyclicRange, initRb, stepRb, runRb, ValidRb, rbWitnessTrace, sumRingEvents_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRingEvents_app_add]; done)
  · (simp_all [NoDupNat, mkRingPages, getAt, setAt, sumRingEvents, inCyclicRange, initRb, stepRb, runRb, ValidRb, rbWitnessTrace, sumRingEvents_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRingEvents_app_add]; done)
  · (simp_all [NoDupNat, mkRingPages, getAt, setAt, sumRingEvents, inCyclicRange, initRb, stepRb, runRb, ValidRb, rbWitnessTrace, sumRingEvents_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRingEvents_app_add]; done)
  · (simp_all [NoDupNat, mkRingPages, getAt, setAt, sumRingEvents, inCyclicRange, initRb, stepRb, runRb, ValidRb, rbWitnessTrace, sumRingEvents_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRingEvents_app_add]; done)
  · grind [ValidRb, stepRb, NoDupNat, mkRingPages, getAt, setAt, sumRingEvents, inCyclicRange, sumRingEvents_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRingEvents_app_add]
  · rename_i s hp h z e p; simp [stepRb, z, e, Nat.ne_of_gt p, gs _ _ _ _ (gl _ _ _ e).2]
  · rename_i s hp h z e p; have := ss _ s.readerPage _ _ e; simp [stepRb, z, e, Nat.ne_of_gt p]; omega
  · grind [ValidRb, stepRb, NoDupNat, mkRingPages, getAt, setAt, sumRingEvents, inCyclicRange, sumRingEvents_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRingEvents_app_add]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, mkRingPages, getAt, setAt, sumRingEvents, inCyclicRange, sumRingEvents_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRingEvents_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, mkRingPages, getAt, setAt, sumRingEvents, inCyclicRange, sumRingEvents_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRingEvents_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, mkRingPages, getAt, setAt, sumRingEvents, inCyclicRange, sumRingEvents_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRingEvents_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, mkRingPages, getAt, setAt, sumRingEvents, inCyclicRange, sumRingEvents_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRingEvents_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, mkRingPages, getAt, setAt, sumRingEvents, inCyclicRange, sumRingEvents_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRingEvents_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, mkRingPages, getAt, setAt, sumRingEvents, inCyclicRange, sumRingEvents_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRingEvents_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, mkRingPages, getAt, setAt, sumRingEvents, inCyclicRange, sumRingEvents_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRingEvents_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, mkRingPages, getAt, setAt, sumRingEvents, inCyclicRange, sumRingEvents_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRingEvents_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, mkRingPages, getAt, setAt, sumRingEvents, inCyclicRange, sumRingEvents_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRingEvents_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, mkRingPages, getAt, setAt, sumRingEvents, inCyclicRange, sumRingEvents_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRingEvents_app_add]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
