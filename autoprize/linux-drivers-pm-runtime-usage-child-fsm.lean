/-
  AutoPrize (autoprize.org), problem linux-drivers-pm-runtime-usage-child-fsm
  Accepted 2026-12-31, proof id 59943, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findDev_mem (k : Nat) (l : List PmDev) (e : PmDev) (h : findDev k l = some e) : e ∈ l ∧ e.devId = k := by
  induction l <;> first | grind [findDev] | grind (splits := 20) [findDev, Option.isSome]
theorem findDev_none (k : Nat) (l : List PmDev) (h : findDev k l = none) : ∀ e ∈ l, e.devId ≠ k := by
  induction l <;> first | grind [findDev] | grind (splits := 20) [findDev, Option.isSome]
theorem findDev_isNone (k : Nat) (l : List PmDev) (h : (findDev k l).isSome = false) : findDev k l = none := by
  induction l <;> first | grind [findDev, Option.isSome] | grind (splits := 20) [findDev, Option.isSome, Option.isSome]
theorem updateDev_mem (k : Nat) (fn : PmDev → PmDev) (l : List PmDev) (x : PmDev) (h : x ∈ updateDev k fn l) : x ∈ l ∨ ∃ e, findDev k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findDev, updateDev] | grind (splits := 20) [findDev, updateDev, Option.isSome]
theorem updateDev_same (k : Nat) (fn : PmDev → PmDev) (l : List PmDev) (hf : ∀ e, (fn e).devId = e.devId) : findDev k (updateDev k fn l) = (findDev k l).map fn := by
  induction l <;> first | grind [findDev, updateDev] | grind (splits := 20) [findDev, updateDev, Option.isSome]
theorem updateDev_other (k j : Nat) (fn : PmDev → PmDev) (l : List PmDev) (hf : ∀ e, (fn e).devId = e.devId) (h : j ≠ k) : findDev j (updateDev k fn l) = findDev j l := by
  induction l <;> first | grind [findDev, updateDev] | grind (splits := 20) [findDev, updateDev, Option.isSome]
theorem updateDev_length (k : Nat) (fn : PmDev → PmDev) (l : List PmDev) : (updateDev k fn l).length = l.length := by
  induction l <;> first | grind [updateDev] | grind (splits := 20) [updateDev, Option.isSome]
theorem findDev_gs (did : Nat) (l : List PmDev) (x : PmDev) (h : findDev did l = some x) : x ∈ l ∧ (x.devId == did) := by
  induction l <;> first | grind [findDev] | grind (splits := 20) [findDev, Option.isSome]
theorem findDev_gn (did : Nat) (l : List PmDev) (h : findDev did l = none) : ∀ x ∈ l, ¬(x.devId == did) := by
  induction l <;> first | grind [findDev] | grind (splits := 20) [findDev, Option.isSome]
theorem countNonSuspendedChildren_app_add (pid : Nat) (l m : List PmDev) : countNonSuspendedChildren pid (l ++ m) = countNonSuspendedChildren pid l + countNonSuspendedChildren pid m := by
  induction l <;> first | grind [countNonSuspendedChildren] | grind (splits := 20) [countNonSuspendedChildren, Option.isSome]
theorem countNonSuspendedChildren_updateDev (pid : Nat) (k : Nat) (fn : PmDev → PmDev) (l : List PmDev) (e : PmDev) (h : findDev k l = some e) : countNonSuspendedChildren pid (updateDev k fn l) + ((if e.parentId == some pid && e.status != .suspended then 1 else 0)) = countNonSuspendedChildren pid l + ((if (fn e).parentId == some pid && (fn e).status != .suspended then 1 else 0)) := by
  induction l <;> first | grind [findDev, updateDev, countNonSuspendedChildren] | grind (splits := 20) [findDev, updateDev, countNonSuspendedChildren, Option.isSome]
theorem countNonSuspendedChildren_findDev_ge (pid : Nat) (k : Nat) (l : List PmDev) (e : PmDev) (h : findDev k l = some e) : ((if e.parentId == some pid && e.status != .suspended then 1 else 0)) ≤ countNonSuspendedChildren pid l := by
  induction l <;> first | grind [findDev, countNonSuspendedChildren] | grind (splits := 20) [findDev, countNonSuspendedChildren, Option.isSome]
theorem noDupDevs_n_hh (l : List PmDev) : (noDupDevs l) ↔ (l.map (·.devId)).Nodup := by
  induction l with
  | nil => simp [noDupDevs]
  | cons a0 t ih => simp only [noDupDevs, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupDevs_ap_id (a : PmDev) (l : List PmDev) (h : noDupDevs l) (h2 : ∀ x ∈ l, x.devId ≠ a.devId) : noDupDevs (l ++ [a]) := by
  rw [noDupDevs_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateDev_devId_s_hh (did : Nat) (f : PmDev → PmDev) (l : List PmDev) (hf_f : ∀ x, (f x).devId = x.devId) : ((updateDev did f l).map (·.devId)).Sublist (l.map (·.devId)) := by
  induction l with
  | nil => simp [updateDev]
  | cons a0 t ih =>
    simp only [updateDev, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupDevs_updateDev_id (did : Nat) (f : PmDev → PmDev) (l : List PmDev) (hf_f : ∀ x, (f x).devId = x.devId) (h : noDupDevs l) : noDupDevs (updateDev did f l) := by
  rw [noDupDevs_n_hh] at h ⊢; exact h.sublist (updateDev_devId_s_hh did f l hf_f)
theorem countNonSuspendedChildren_findDev_fle (pid : Nat) (k0 : Nat) (l0 : List PmDev) (e0 : PmDev) (h : findDev k0 l0 = some e0) : (if e0.parentId == some pid && e0.status != .suspended then 1 else 0) ≤ countNonSuspendedChildren pid l0 := by
  induction l0 with
  | nil => simp [findDev] at h
  | cons a0 t0 ih =>
    simp only [findDev] at h; split at h
    · cases h; simp only [countNonSuspendedChildren]; omega
    · have := ih h; simp only [countNonSuspendedChildren]; omega
--w146
theorem fdv (k : Nat) (l : List PmDev) : (findDev k l = none → ∀ x ∈ l, x.devId ≠ k) ∧ ∀ t, findDev k l = some t → t ∈ l ∧ t.devId = k := by
  induction l with
  | nil => simp [findDev]
  | cons a t ih => simp only [findDev]; split
                   · rename_i c; simp at c; exact ⟨by simp, fun t e => by cases e; exact ⟨by simp, c⟩⟩
                   · rename_i c; simp at c; exact ⟨fun h x hx => (List.mem_cons.1 hx).elim (fun g => by rw [g]; exact c) (ih.1 h x), fun t e => ⟨by simp [(ih.2 t e).1], (ih.2 t e).2⟩⟩
theorem um (k : Nat) (f : PmDev → PmDev) (l : List PmDev) (hn : noDupDevs l) : updateDev k f l = l.map (fun x => if x.devId = k then f x else x) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updateDev, List.map_cons]; split
                   · rename_i c; simp at c; rw [if_pos c]; congr 1; symm; rw [List.map_congr_left (g := id)]
                     · simp
                     · intro x hx; exact if_neg (fun e => hn.1 x hx (e.trans c.symm))
                   · rename_i c; simp at c; rw [if_neg c, ih hn.2]
theorem nm (F : PmDev → PmDev) (hF : ∀ x, (F x).devId = x.devId) (l : List PmDev) (hn : noDupDevs l) : noDupDevs (l.map F) := by
  induction l with
  | nil => trivial
  | cons a t ih => refine ⟨fun x hx => ?_, ih hn.2⟩; obtain ⟨y, y1, y2⟩ := List.mem_map.1 hx; rw [← y2, hF, hF]; exact hn.1 y y1
theorem uq (l : List PmDev) (h : noDupDevs l) (x y : PmDev) (hx : x ∈ l) (hy : y ∈ l) (e : x.devId = y.devId) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih => rcases List.mem_cons.1 hx with g | g <;> rcases List.mem_cons.1 hy with r | r
                   · rw [g, r]
                   · rw [g] at e; exact absurd e.symm (h.1 y r)
                   · rw [r] at e; exact absurd e (h.1 x g)
                   · exact ih h.2 g r
def ct (p : Nat) (d : PmDev) : Nat := if d.parentId == some p && d.status != .suspended then 1 else 0
theorem c0 (F : PmDev → PmDev) (p : Nat) (l : List PmDev) (h : ∀ x ∈ l, ct p (F x) = ct p x) : countNonSuspendedChildren p (l.map F) = countNonSuspendedChildren p l := by
  induction l with
  | nil => rfl
  | cons a t ih => have := h a (by simp); simp only [ct] at this; simp only [List.map_cons, countNonSuspendedChildren, this, ih (fun x hx => h x (by simp [hx]))]
theorem c1 (p : Nat) (l : List PmDev) (d : PmDev) (h : d ∈ l) (h1 : d.parentId = some p) (h2 : d.status ≠ .suspended) : 0 < countNonSuspendedChildren p l := by
  induction l with
  | nil => simp at h
  | cons a t ih => simp only [countNonSuspendedChildren]; rcases List.mem_cons.1 h with g | g
                   · rw [← g]; simp [h1, h2]; omega
                   · have := ih g; omega
theorem cz (p : Nat) (l : List PmDev) (h : ∀ d ∈ l, d.parentId ≠ some p) : countNonSuspendedChildren p l = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [countNonSuspendedChildren, ih (fun d hd => h d (by simp [hd]))]; simp [h a (by simp)]
theorem cm (F : PmDev → PmDev) (p : Nat) (l : List PmDev) (hn : noDupDevs l) (d : PmDev) (hd : d ∈ l) (h : ∀ x ∈ l, x.devId ≠ d.devId → ct p (F x) = ct p x) : countNonSuspendedChildren p (l.map F) + ct p d = countNonSuspendedChildren p l + ct p (F d) := by
  induction l with
  | nil => simp at hd
  | cons a t ih => simp only [List.map_cons]; by_cases e : a.devId = d.devId
                   · have : d = a := uq _ hn _ _ hd (by simp) e.symm; subst this; simp only [countNonSuspendedChildren]
                     rw [c0 F p t (fun x hx => h x (by simp [hx]) (hn.1 x hx))]; simp only [ct]; omega
                   · have := h a (by simp) e; simp only [ct] at this; have q := ih hn.2 ((List.mem_cons.1 hd).resolve_left (fun z => e (by rw [z]))) (fun x hx => h x (by simp [hx])); simp only [countNonSuspendedChildren, this]; omega
theorem mk (s t : RpmState) (h : ValidRpm s) (F : PmDev → PmDev) (ht : t.devs = s.devs.map F) (hF : ∀ x, (F x).devId = x.devId ∧ (F x).parentId = x.parentId ∧ (F x).depth = x.depth) (h3 : ∀ x ∈ s.devs, (F x).childCount = countNonSuspendedChildren x.devId (s.devs.map F)) (h4 : ∀ c p, c ∈ s.devs → p ∈ s.devs → c.parentId = some p.devId → (F c).status ≠ .suspended → (F p).status = .active) : ValidRpm t := by
  obtain ⟨b1, ⟨r, r1, r2, r3, r4⟩, b3, b4⟩ := h; unfold ValidRpm; rw [ht]
  refine ⟨nm F (fun x => (hF x).1) _ b1, ⟨F r, List.mem_map.2 ⟨r, r1, rfl⟩, (hF r).1.trans r2, (hF r).2.1.trans r3, (hF r).2.2.trans r4⟩, fun d hd => ?_, fun c pid p hc e hp e2 e3 => ?_⟩
  · obtain ⟨y, y1, y2⟩ := List.mem_map.1 hd; subst y2; obtain ⟨c1, c2, c3⟩ := b3 y y1; rw [(hF y).1, (hF y).2.1, (hF y).2.2]; refine ⟨c1, fun g => ?_, h3 y y1⟩
    obtain ⟨pid, p, p1, p2, p3, p4⟩ := c2 g; exact ⟨pid, F p, p1, List.mem_map.2 ⟨p, p2, rfl⟩, (hF p).1.trans p3, by rw [(hF p).2.2]; exact p4⟩
  · have hc' := hc; obtain ⟨y, y1, y2⟩ := List.mem_map.1 hc; obtain ⟨z, z1, z2⟩ := List.mem_map.1 hp; subst y2; subst z2; rw [(hF z).1] at e2; have e' := e; rw [(hF y).2.1] at e
    exact ⟨h4 y z y1 z1 (by rw [e, e2]) e3, by rw [h3 z z1, e2]; exact c1 _ _ _ hc' e' e3⟩
theorem u1 (s t : RpmState) (h : ValidRpm s) (d : PmDev) (hd : d ∈ s.devs) (f : PmDev → PmDev) (ht : t.devs = updateDev d.devId f s.devs) (hf : ∀ x, (f x).devId = x.devId ∧ (f x).parentId = x.parentId ∧ (f x).depth = x.depth ∧ (f x).childCount = x.childCount) (hs : d.parentId = none ∨ ((f d).status = .suspended ↔ d.status = .suspended)) (h4 : (f d).status = .active ∨ d.childCount = 0 ∨ d.status ≠ .active) : ValidRpm t := by
  have hh := h; obtain ⟨b1, _, b3, b4⟩ := h; have U := uq _ b1; rw [um _ _ _ b1] at ht
  have g1 : ∀ x ∈ s.devs, ∀ p, ct p (if x.devId = d.devId then f x else x) = ct p x := by
    intro x hx p; split
    · rename_i z; rw [U x d hx hd z]; rcases hs with e | e
      · simp [ct, (hf d).2.1, e]
      · unfold ct; rw [(hf d).2.1]; by_cases w : d.status = .suspended
        · have := e.2 w; simp [w, this]
        · have this : ¬ (f d).status = .suspended := fun q => w (e.1 q); simp [w, this]
    · rfl
  refine mk s t hh _ ht (fun x => by (try dsimp only); split <;> simp [hf]) (fun x hx => ?_) (fun c p hc hp e hc2 => ?_)
  · rw [c0 _ _ _ (fun y hy => g1 y hy _)]; (try dsimp only); split
    · rw [(hf x).2.2.2]; exact (b3 x hx).2.2
    · exact (b3 x hx).2.2
  · have k := g1 c hc p.devId
    have cs : c.status ≠ .suspended := by
      try dsimp only at hc2
      split at hc2
      · rename_i z; rw [U c d hc hd z] at hc2 e ⊢; rcases hs with q | q
        · rw [q] at e; cases e
        · exact fun w => hc2 (q.2 w)
      · exact hc2
    have q := b4 c _ p hc e hp rfl cs; (try dsimp only); split
    · rename_i z; rw [U p d hp hd z] at q ⊢; rcases h4 with w | w | w
      · exact w
      · omega
      · exact absurd q.1 w
    · exact q.1
theorem u2 (s t : RpmState) (h : ValidRpm s) (d p : PmDev) (hd : d ∈ s.devs) (hp : p ∈ s.devs) (hpa : d.parentId = some p.devId) (hne : d.devId ≠ p.devId) (f g : PmDev → PmDev) (ht : t.devs = updateDev p.devId g (updateDev d.devId f s.devs)) (hf : ∀ x, (f x).devId = x.devId ∧ (f x).parentId = x.parentId ∧ (f x).depth = x.depth ∧ (f x).childCount = x.childCount) (hg : ∀ x, (g x).devId = x.devId ∧ (g x).parentId = x.parentId ∧ (g x).depth = x.depth ∧ (g x).status = x.status) (hc : (g p).childCount + ct p.devId d = p.childCount + ct p.devId (f d)) (ha : p.status = .active) (hda : d.status ≠ .active) : ValidRpm t := by
  have hh := h; obtain ⟨b1, _, b3, b4⟩ := h; have U := uq _ b1
  have E : t.devs = s.devs.map (fun x => if x.devId = d.devId then f x else if x.devId = p.devId then g x else x) := by
    rw [ht, um d.devId f _ b1, um _ _ _ (nm _ (fun x => by split <;> simp [hf]) _ b1), List.map_map]; refine List.map_congr_left fun x hx => ?_; simp only [Function.comp]
    by_cases z : x.devId = d.devId
    · simp only [if_pos z]; rw [if_neg (by rw [(hf x).1, z]; exact hne)]
    · simp only [if_neg z]
  have g1 : ∀ q, ∀ x ∈ s.devs, x.devId ≠ d.devId → ct q (if x.devId = d.devId then f x else if x.devId = p.devId then g x else x) = ct q x := by
    intro q x hx z; rw [if_neg z]; split
    · simp only [ct, (hg x).2.1, (hg x).2.2.2]
    · rfl
  refine mk s t hh _ E (fun x => by (try dsimp only); (repeat' split) <;> simp [hf, hg]) (fun x hx => ?_) (fun c q hc1 hq e hc2 => ?_)
  · have k := cm _ x.devId _ b1 d hd (g1 x.devId); (try dsimp only at k ⊢); rw [if_pos rfl] at k; have w := (b3 x hx).2.2
    by_cases z : x.devId = d.devId
    · rw [if_pos z, (hf x).2.2.2]; have : ct x.devId d = 0 ∧ ct x.devId (f d) = 0 := by
        simp only [ct, (hf d).2.1, hpa, z]; simp [Ne.symm hne]
      omega
    · rw [if_neg z]; by_cases y : x.devId = p.devId
      · rw [if_pos y, U x p hx hp y]; rw [U x p hx hp y] at k w; omega
      · rw [if_neg y]; have : ct x.devId d = 0 ∧ ct x.devId (f d) = 0 := by
          simp only [ct, (hf d).2.1, hpa]; simp [Ne.symm y]
        omega
  · (try dsimp only at hc2 ⊢); by_cases z : c.devId = d.devId
    · have : c = d := U _ _ hc1 hd z; subst this; have w : q = p := U _ _ hq hp (by rw [hpa] at e; exact (Option.some.inj e).symm); subst w
      rw [if_neg (Ne.symm hne), if_pos rfl, (hg _).2.2.2]; exact ha
    · have cs : c.status ≠ .suspended := by
        rw [if_neg z] at hc2; split at hc2
        · rw [(hg c).2.2.2] at hc2; exact hc2
        · exact hc2
      have k := (b4 c _ q hc1 e hq rfl cs).1; by_cases y : q.devId = d.devId
      · rw [U _ _ hq hd y] at k; exact absurd k hda
      · rw [if_neg y]; split
        · rw [(hg q).2.2.2]; exact k
        · exact k
theorem step_ok (s : RpmState) (op : RpmOp) (h : ValidRpm s) : ValidRpm (stepRpm s op) := by
  have hh := h; obtain ⟨b1, ⟨r, r1, r2, r3, r4⟩, b3, b4⟩ := h
  have pr : ∀ d ∈ s.devs, ∀ q, d.parentId = some q → ∃ p ∈ s.devs, p.devId = q ∧ findDev q s.devs ≠ none := fun d hd q e => by
    by_cases z : d.devId = 0
    · rw [((b3 d hd).1 z).1] at e; cases e
    · obtain ⟨x, p, p1, p2, p3, _⟩ := (b3 d hd).2.1 z; rw [e] at p1; cases p1; exact ⟨p, p2, p3, fun g => (fdv _ _).1 g p p2 p3⟩
  cases op with
  | addDev k q => simp only [stepRpm]; split
                  · rename_i p e1 e2; have n1 := (fdv _ _).1 e1; have w := (fdv _ _).2 _ e2; have k0 : k ≠ 0 := fun z => n1 r r1 (r2.trans z.symm)
                    have np : ∀ d ∈ s.devs, d.parentId ≠ some k := fun d hd g => by obtain ⟨p, p1, p2, _⟩ := pr d hd k g; exact n1 p p1 p2
                    refine ⟨⟨n1, b1⟩, ⟨r, by simp [r1], r2, r3, r4⟩, fun d hd => ?_, fun c x y hc g1 hy g2 g3 => ?_⟩
                    · rcases List.mem_cons.1 hd with g | g
                      · subst g; exact ⟨fun z => absurd z k0, fun _ => ⟨q, p, rfl, by simp [w.1], w.2, rfl⟩, by simp only [countNonSuspendedChildren]; rw [cz _ _ np]; simp⟩
                      · obtain ⟨c1, c2, c3⟩ := b3 d g; refine ⟨c1, fun z => ?_, by simp only [countNonSuspendedChildren]; simp [c3]⟩
                        obtain ⟨x, y, y1, y2, y3⟩ := c2 z; exact ⟨x, y, y1, by simp [y2], y3⟩
                    · rcases List.mem_cons.1 hc with g | g
                      · subst g; exact absurd rfl g3
                      · rcases List.mem_cons.1 hy with u | u
                        · subst u; dsimp only at g2; subst g2; exact absurd g1 (np c g)
                        · exact b4 c x y g g1 u g2 g3
                  · exact hh
  | pmRuntimeGet k => simp only [stepRpm]; split
                      · rename_i c; simp at c; cases e : findDev k s.devs with
                        | none => exact absurd e c
                        | some d => obtain ⟨w1, w2⟩ := (fdv _ _).2 _ e; subst w2; exact u1 s _ hh d w1 _ rfl (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (Or.inr Iff.rfl) (by dsimp only; by_cases z : d.status = .active <;> simp [z])
                      · exact hh
  | pmRuntimePut k => simp only [stepRpm]; split
                      · rename_i d e; obtain ⟨w1, w2⟩ := (fdv _ _).2 _ e; subst w2; split
                        · exact u1 s _ hh d w1 _ rfl (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (Or.inr Iff.rfl) (by dsimp only; by_cases z : d.status = .active <;> simp [z])
                        · exact hh
                      · exact hh
  | rpmResumeStart k => simp only [stepRpm]; split
                        · rename_i d e; obtain ⟨w1, w2⟩ := (fdv _ _).2 _ e; subst w2; split
                          · rename_i c; simp at c; split
                            · rename_i g; exact u1 s _ hh d w1 _ rfl (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (Or.inl g) (Or.inr (Or.inr (by rw [c]; simp)))
                            · rename_i q g; split
                              · rename_i p e2; obtain ⟨v1, v2⟩ := (fdv _ _).2 _ e2; subst v2; split
                                · rename_i a; simp at a; exact u2 s _ hh d p w1 v1 g (fun z => by rw [uq _ b1 _ _ w1 v1 z, a] at c; cases c) _ _ rfl (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (by simp [ct, g, c]) a (by rw [c]; simp)
                                · exact hh
                              · exact hh
                          · exact hh
                        · exact hh
  | rpmResumeComplete k => simp only [stepRpm]; split
                           · rename_i d e; obtain ⟨w1, w2⟩ := (fdv _ _).2 _ e; subst w2; split
                             · rename_i c; simp at c; exact u1 s _ hh d w1 _ rfl (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (Or.inr (by simp [c])) (Or.inl rfl)
                             · exact hh
                           · exact hh
  | rpmSuspendStart k => simp only [stepRpm]; split
                         · rename_i d e; obtain ⟨w1, w2⟩ := (fdv _ _).2 _ e; subst w2; split
                           · rename_i c; simp at c; exact u1 s _ hh d w1 _ rfl (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (Or.inr (by simp [c])) (Or.inr (Or.inl c.2))
                           · exact hh
                         · exact hh
  | rpmSuspendComplete k ok => simp only [stepRpm]; split
                               · rename_i d e; obtain ⟨w1, w2⟩ := (fdv _ _).2 _ e; subst w2; split
                                 · rename_i c; simp at c; split
                                   · cases g : d.parentId with
                                     | none => exact u1 s _ hh d w1 _ rfl (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (Or.inl g) (Or.inr (Or.inr (by rw [c]; simp)))
                                     | some q => obtain ⟨p, p1, p2, _⟩ := pr d w1 q g; subst p2; have a := b4 d _ p w1 g p1 rfl (by rw [c]; simp)
                                                 exact u2 s _ hh d p w1 p1 g (fun z => by rw [uq _ b1 _ _ w1 p1 z, a.1] at c; cases c) _ _ rfl (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (by simp [ct, g, c]; omega) a.1 (by rw [c]; simp)
                                   · exact u1 s _ hh d w1 _ rfl (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (Or.inr (by simp [c])) (Or.inl rfl)
                                 · exact hh
                               · exact hh

--nohint fdv
--nohint um
--nohint nm
--nohint uq
--nohint c0
--nohint c1
--nohint cz
--nohint cm
--nohint mk
--nohint u1
--nohint u2
--nohint step_ok
theorem iz : ValidRpm initRpm := by
  refine ⟨⟨by simp, trivial⟩, ⟨_, List.mem_singleton.2 rfl, rfl, rfl, rfl⟩, fun d hd => ?_, fun c pid p hc h => ?_⟩
  · have := List.mem_singleton.1 hd; subst this; exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h, rfl⟩
  · have := List.mem_singleton.1 hc; subst this; cases h
--nohint iz


theorem run_ok (ops : List RpmOp) : ∀ s, ValidRpm s → ValidRpm (runRpm s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

theorem rz (ops : List RpmOp) : ∀ s : RpmState, ValidRpm s → ValidRpm (runRpm s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons o r ih => intro s h; exact ih _ (step_ok s o h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i ops
    exact rz ops _ iz
  · grind [ValidRpm, stepRpm, findDev, updateDev, noDupDevs, countNonSuspendedChildren, findDev_mem, findDev_none, findDev_isNone, updateDev_mem, updateDev_same, updateDev_other, updateDev_length, findDev_gs, findDev_gn, countNonSuspendedChildren_app_add, countNonSuspendedChildren_updateDev, countNonSuspendedChildren_findDev_ge, noDupDevs_ap_id, noDupDevs_updateDev_id, countNonSuspendedChildren_findDev_fle]
  · grind [ValidRpm, stepRpm, findDev, updateDev, noDupDevs, countNonSuspendedChildren, findDev_mem, findDev_none, findDev_isNone, updateDev_mem, updateDev_same, updateDev_other, updateDev_length, findDev_gs, findDev_gn, countNonSuspendedChildren_app_add, countNonSuspendedChildren_updateDev, countNonSuspendedChildren_findDev_ge, noDupDevs_ap_id, noDupDevs_updateDev_id, countNonSuspendedChildren_findDev_fle]
  · (simp_all [findDev, updateDev, noDupDevs, countNonSuspendedChildren, initRpm, stepRpm, runRpm, ValidRpm, rpmWitnessTrace, findDev_mem, findDev_none, findDev_isNone, updateDev_mem, updateDev_same, updateDev_other, updateDev_length, findDev_gs, findDev_gn, countNonSuspendedChildren_app_add, countNonSuspendedChildren_updateDev, countNonSuspendedChildren_findDev_ge, noDupDevs_ap_id, noDupDevs_updateDev_id, countNonSuspendedChildren_findDev_fle]; done)
  · (simp_all [findDev, updateDev, noDupDevs, countNonSuspendedChildren, initRpm, stepRpm, runRpm, ValidRpm, rpmWitnessTrace, findDev_mem, findDev_none, findDev_isNone, updateDev_mem, updateDev_same, updateDev_other, updateDev_length, findDev_gs, findDev_gn, countNonSuspendedChildren_app_add, countNonSuspendedChildren_updateDev, countNonSuspendedChildren_findDev_ge, noDupDevs_ap_id, noDupDevs_updateDev_id, countNonSuspendedChildren_findDev_fle]; done)
  · (simp_all [findDev, updateDev, noDupDevs, countNonSuspendedChildren, initRpm, stepRpm, runRpm, ValidRpm, rpmWitnessTrace, findDev_mem, findDev_none, findDev_isNone, updateDev_mem, updateDev_same, updateDev_other, updateDev_length, findDev_gs, findDev_gn, countNonSuspendedChildren_app_add, countNonSuspendedChildren_updateDev, countNonSuspendedChildren_findDev_ge, noDupDevs_ap_id, noDupDevs_updateDev_id, countNonSuspendedChildren_findDev_fle]; done)
  · (simp_all [findDev, updateDev, noDupDevs, countNonSuspendedChildren, initRpm, stepRpm, runRpm, ValidRpm, rpmWitnessTrace, findDev_mem, findDev_none, findDev_isNone, updateDev_mem, updateDev_same, updateDev_other, updateDev_length, findDev_gs, findDev_gn, countNonSuspendedChildren_app_add, countNonSuspendedChildren_updateDev, countNonSuspendedChildren_findDev_ge, noDupDevs_ap_id, noDupDevs_updateDev_id, countNonSuspendedChildren_findDev_fle]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
