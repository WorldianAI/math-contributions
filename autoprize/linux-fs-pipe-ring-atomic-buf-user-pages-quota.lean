/-
  AutoPrize (autoprize.org), problem linux-fs-pipe-ring-atomic-buf-user-pages-quota
  Accepted 2026-12-31, proof id 61261, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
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
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_pipeId_ap_id (a : PipeNode) (l : List PipeNode) (h : NoDupNat (l.map (·.pipeId))) (h2 : ∀ x ∈ l, x.pipeId ≠ a.pipeId) : NoDupNat ((l ++ [a]).map (·.pipeId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem NoDupNat_uid_ap_id (a : PipeNode) (l : List PipeNode) (h : NoDupNat (l.map (·.uid))) (h2 : ∀ x ∈ l, x.uid ≠ a.uid) : NoDupNat ((l ++ [a]).map (·.uid)) := by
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
theorem NoDupNat_PipeNode_pipeId_uq_hh (l : List PipeNode) (hn : NoDupNat (l.map (·.pipeId))) (x y : PipeNode) (hx : x ∈ l) (hy : y ∈ l) (e : x.pipeId = y.pipeId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_PipeNode_pipeId_ax_hh (l : List PipeNode) (a : PipeNode) (hn : NoDupNat (l.map (·.pipeId))) (h : ∀ y ∈ l, y.pipeId ≠ a.pipeId) : NoDupNat ((l ++ [a]).map (·.pipeId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_PipeNode_uid_uq_hh (l : List PipeNode) (hn : NoDupNat (l.map (·.uid))) (x y : PipeNode) (hx : x ∈ l) (hy : y ∈ l) (e : x.uid = y.uid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_PipeNode_uid_ax_hh (l : List PipeNode) (a : PipeNode) (hn : NoDupNat (l.map (·.uid))) (h : ∀ y ∈ l, y.uid ≠ a.uid) : NoDupNat ((l ++ [a]).map (·.uid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_UserQuota_uid_uq_hh (l : List UserQuota) (hn : NoDupNat (l.map (·.uid))) (x y : UserQuota) (hx : x ∈ l) (hy : y ∈ l) (e : x.uid = y.uid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_UserQuota_uid_ax_hh (l : List UserQuota) (a : UserQuota) (hn : NoDupNat (l.map (·.uid))) (h : ∀ y ∈ l, y.uid ≠ a.uid) : NoDupNat ((l ++ [a]).map (·.uid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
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
def gU (i : Nat) : List UserQuota → Option UserQuota | [] => none | a :: t => if a.uid == i then some a else gU i t
def uU (i : Nat) (f : UserQuota → UserQuota) : List UserQuota → List UserQuota | [] => [] | a :: t => (if a.uid == i then f a else a) :: uU i f t
def gP (i : Nat) : List PipeNode → Option PipeNode | [] => none | a :: t => if a.pipeId == i then some a else gP i t
def uP (i : Nat) (f : PipeNode → PipeNode) : List PipeNode → List PipeNode | [] => [] | a :: t => (if a.pipeId == i then f a else a) :: uP i f t
theorem e1 (i : Nat) (l : List UserQuota) : findUser i l = gU i l := by
  unfold findUser; induction l with
  | nil => rfl
  | cons a t ih => simp only [List.find?_cons, gU, ih]; cases a.uid == i <;> rfl
theorem e2 (i : Nat) (l : List PipeNode) : findPipe i l = gP i l := by
  unfold findPipe; induction l with
  | nil => rfl
  | cons a t ih => simp only [List.find?_cons, gP, ih]; cases a.pipeId == i <;> rfl
theorem e3 (i : Nat) (f : UserQuota → UserQuota) (l : List UserQuota) : updateUser i f l = uU i f l := by
  unfold updateUser; induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, uU, ih]
theorem e4 (i : Nat) (f : PipeNode → PipeNode) (l : List PipeNode) : updatePipe i f l = uP i f l := by
  unfold updatePipe; induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, uP, ih]
def cn (g : PipeNode → Nat) : List PipeNode → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : PipeNode → Nat) (l : List PipeNode) (x : PipeNode) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem uo (i : Nat) (f : PipeNode → PipeNode) (l : List PipeNode) (h : i ∉ l.map (·.pipeId)) : uP i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [uP]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem ku (i : Nat) (f : PipeNode → PipeNode) (l : List PipeNode) (p : PipeNode) (h : gP i l = some p) (n : NoDupNat (l.map (·.pipeId))) (hk : (f p).pipeId = p.pipeId) : (p ∈ l ∧ p.pipeId = i) ∧ (uP i f l).map (·.pipeId) = l.map (·.pipeId) ∧ (∀ x ∈ uP i f l, x = f p ∨ (x ∈ l ∧ x.pipeId ≠ i)) ∧ (∀ g : PipeNode → Nat, cn g (uP i f l) + g p = cn g l + g (f p)) ∧ gP i (uP i f l) = some (f p) ∧ f p ∈ uP i f l ∧ ∀ y ∈ l, y.pipeId ≠ i → y ∈ uP i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [gP] at h; simp only [uP]; split at h
    · rename_i z; cases h; have z' : p.pipeId = i := by simpa using z
      rw [if_pos z, uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [gP]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.pipeId ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [gP]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem gn (i : Nat) (l : List PipeNode) (h : gP i l = none) : ∀ r ∈ l, r.pipeId ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [gP] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List PipeNode) (h : gP i l = none) : i ∉ l.map (·.pipeId) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem mf (l : List PipeNode) (h : NoDupNat (l.map (·.pipeId))) (d : PipeNode) (m : d ∈ l) : gP d.pipeId l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [gP]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
def v_cn (g : UserQuota → Nat) : List UserQuota → Nat | [] => 0 | b :: r => g b + v_cn g r
theorem v_ca (g : UserQuota → Nat) (l : List UserQuota) (x : UserQuota) : v_cn g (l ++ [x]) = v_cn g l + g x := by
  induction l with
  | nil => simp [v_cn]
  | cons a t ih => simp only [List.cons_append, v_cn, ih]; omega
theorem v_uo (i : Nat) (f : UserQuota → UserQuota) (l : List UserQuota) (h : i ∉ l.map (·.uid)) : uU i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [uU]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem v_ku (i : Nat) (f : UserQuota → UserQuota) (l : List UserQuota) (p : UserQuota) (h : gU i l = some p) (n : NoDupNat (l.map (·.uid))) (hk : (f p).uid = p.uid) : (p ∈ l ∧ p.uid = i) ∧ (uU i f l).map (·.uid) = l.map (·.uid) ∧ (∀ x ∈ uU i f l, x = f p ∨ (x ∈ l ∧ x.uid ≠ i)) ∧ (∀ g : UserQuota → Nat, v_cn g (uU i f l) + g p = v_cn g l + g (f p)) ∧ gU i (uU i f l) = some (f p) ∧ f p ∈ uU i f l ∧ ∀ y ∈ l, y.uid ≠ i → y ∈ uU i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [gU] at h; simp only [uU]; split at h
    · rename_i z; cases h; have z' : p.uid = i := by simpa using z
      rw [if_pos z, v_uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [v_cn]; omega, by simp only [gU]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.uid ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [v_cn]; omega, by simp only [gU]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem v_mf (l : List UserQuota) (h : NoDupNat (l.map (·.uid))) (d : UserQuota) (m : d ∈ l) : gU d.uid l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [gU]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
def A (w : Nat) (p : PipeNode) : Nat := if p.uid == w then p.ringSize else 0
def RZ (p : PipeNode) : Nat := p.ringSize
def PG (u : UserQuota) : Nat := u.pipeUserPages
theorem s1 (w : Nat) (l : List PipeNode) : sumUserRingSizes w l = cn (A w) l := by
  unfold sumUserRingSizes; induction l with
  | nil => rfl
  | cons a t ih => simp only [List.foldr_cons, cn, ih, A]
theorem s2 (l : List PipeNode) : sumAllRingSizes l = cn RZ l := by
  unfold sumAllRingSizes; induction l with
  | nil => rfl
  | cons a t ih => simp only [List.foldr_cons, cn, ih, RZ]
theorem s3 (l : List UserQuota) : sumAllUserPages l = v_cn PG l := by
  unfold sumAllUserPages; induction l with
  | nil => rfl
  | cons a t ih => simp only [List.foldr_cons, v_cn, ih, PG]
theorem cl (g : PipeNode → Nat) (l : List PipeNode) (p : PipeNode) (m : p ∈ l) : g p ≤ cn g l := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [cn]; rcases List.mem_cons.1 m with m | m
                   · rw [m]; omega
                   · have := ih m; omega
theorem rf (g : PipeNode → Nat) (i : Nat) (l : List PipeNode) (n : NoDupNat (l.map (·.pipeId))) (p : PipeNode) (h : gP i l = some p) : cn g (l.filter (·.pipeId != i)) + g p = cn g l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [gP] at h; split at h
    · rename_i z; cases h; have z : p.pipeId = i := by simpa using z
      rw [List.filter_cons, if_neg (by simp [z]), List.filter_eq_self.2 fun q m => ?_]
      · simp only [cn]; omega
      · have : q.pipeId ≠ i := fun e => n.1 (List.mem_map.2 ⟨q, m, e.trans z.symm⟩)
        simpa using this
    · rename_i z; have := ih n.2 h; rw [List.filter_cons, if_pos (by simpa using z)]; simp only [cn]; omega
def LV (p : PipeNode) : Prop := p.ringSize > 0 ∧ p.tail ≤ p.head ∧ p.head - p.tail ≤ p.ringSize ∧ p.bufs.length = p.head - p.tail ∧ ∀ b ∈ p.bufs, 0 < b ∧ b ≤ PIPE_BUF
def UV (P : List PipeNode) (u : UserQuota) : Prop := u.softLimit ≤ u.hardLimit ∧ u.pipeUserPages ≤ u.hardLimit ∧ u.pipeUserPages = cn (A u.uid) P
def K (U : List UserQuota) (P : List PipeNode) : Prop := NoDupNat (U.map (·.uid)) ∧ NoDupNat (P.map (·.pipeId)) ∧ (∀ u ∈ U, UV P u) ∧ (∀ p ∈ P, LV p ∧ p.uid ∈ U.map (·.uid)) ∧ v_cn PG U = cn RZ P
theorem kv (s : PipeSysState) : ValidPipeSys s ↔ K s.users s.pipes := by
  constructor
  · intro ⟨h1, h2, h3, h4, h5⟩; rw [s2, s3] at h5
    exact ⟨h1, h2, fun u m => (by have := h3 u m; rw [s1] at this; exact this), fun p m => (by obtain ⟨a, b, c, d, ⟨u, m, q⟩, f⟩ := h4 p m; exact ⟨⟨a, b, c, d, f⟩, List.mem_map.2 ⟨u, m, q⟩⟩), h5⟩
  · intro ⟨h1, h2, h3, h4, h5⟩; rw [← s2, ← s3] at h5
    exact ⟨h1, h2, fun u m => (by have := h3 u m; unfold UV at this; rw [← s1] at this; exact this), fun p m => (by obtain ⟨⟨a, b, c, d, f⟩, q⟩ := h4 p m; obtain ⟨u, m, q⟩ := List.mem_map.1 q; exact ⟨a, b, c, d, ⟨u, m, q⟩, f⟩), h5⟩
theorem pu (U : List UserQuota) (P : List PipeNode) (h : K U P) (i : Nat) (p : PipeNode) (e : gP i P = some p) (f : PipeNode → PipeNode) (k1 : (f p).pipeId = p.pipeId) (k2 : (f p).uid = p.uid) (k3 : (f p).ringSize = p.ringSize) (v : LV p → LV (f p)) : K U (uP i f P) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h; obtain ⟨⟨a1, -⟩, a2, a3, a4, -⟩ := ku i f _ p e h2 k1
  have S : ∀ w, cn (A w) (uP i f P) = cn (A w) P := fun w => by have := a4 (A w); simp only [A, k2, k3] at this; exact Nat.add_right_cancel this
  have T : cn RZ (uP i f P) = cn RZ P := by have := a4 RZ; simp only [RZ, k3] at this; exact Nat.add_right_cancel this
  refine ⟨h1, by rw [a2]; exact h2, fun u m => (by unfold UV; rw [S]; exact h3 u m), fun x m => ?_, by rw [T]; exact h5⟩
  rcases a3 x m with q | q
  · rw [q, k2]; exact ⟨v (h4 p a1).1, (h4 p a1).2⟩
  · exact h4 x q.1
theorem uu (U : List UserQuota) (P Q : List PipeNode) (h : K U P) (i : Nat) (u : UserQuota) (e : gU i U = some u) (n : Nat) (f : UserQuota → UserQuota) (hf : f u = { u with pipeUserPages := n }) (hn : n ≤ u.hardLimit) (z1 : n = cn (A i) Q) (z2 : ∀ w, w ≠ i → cn (A w) Q = cn (A w) P) (z3 : cn RZ Q + u.pipeUserPages = cn RZ P + n) (q1 : NoDupNat (Q.map (·.pipeId))) (q2 : ∀ p ∈ Q, LV p ∧ p.uid ∈ U.map (·.uid)) : K (uU i f U) Q := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h; obtain ⟨⟨a1, a0⟩, a2, a3, a4, -⟩ := v_ku i f _ u e h1 (by rw [hf])
  refine ⟨by rw [a2]; exact h1, q1, fun x m => ?_, by rw [a2]; exact q2, ?_⟩
  · rcases a3 x m with q | q
    · rw [q, hf]; refine ⟨(h3 u a1).1, hn, ?_⟩; (try dsimp only); rw [a0]; exact z1
    · have := h3 x q.1; unfold UV at this ⊢; rw [z2 _ q.2]; exact this
  · have := a4 PG; rw [hf] at this; simp only [PG] at this h5 ⊢; omega
theorem ini (l : List (Nat × Nat × Nat)) (h : NoDupNat (l.map (·.1))) (g : ∀ u ∈ l, u.2.1 ≤ u.2.2) : ValidPipeSys (initPipeSys l) := by
  refine (kv _).2 ⟨?_, trivial, fun u m => ?_, fun p m => (by cases m), ?_⟩
  · simp only [initPipeSys, List.map_map]; exact h
  · obtain ⟨x, m, q⟩ := List.mem_map.1 m; rw [← q]; exact ⟨g x m, Nat.zero_le _, rfl⟩
  · simp only [initPipeSys]; clear h g; induction l with
    | nil => rfl
    | cons a t ih => simp only [List.map_cons, v_cn, ih, PG]; rfl
theorem c4 (s : PipeSysState) (i n : Nat) (p : PipeNode) (h : ValidPipeSys s) (e : findPipe i s.pipes = some p) (a : p.writers > 0) (b : p.readers > 0) (c : 0 < n) (z : p.head - p.tail < p.ringSize) : ∃ q, findPipe i (stepPipeSys s (.pipeWrite i n)).pipes = some q ∧ q.head = p.head + 1 ∧ q.tail = p.tail := by
  simp only [stepPipeSys, e]; rw [if_neg (by simp; omega), if_neg (by simp; omega), if_neg (by simp; omega), if_neg (by omega)]
  (try dsimp only); rw [e4, e2]; rw [e2] at e
  exact ⟨_, (ku i (fun x => { x with head := x.head + 1, bufs := x.bufs ++ [min n PIPE_BUF] }) _ p e h.2.1 rfl).2.2.2.2.1, rfl, rfl⟩
theorem ga (i : Nat) (l : List PipeNode) (x : PipeNode) (h : gP i l = none) (k : x.pipeId = i) : gP i (l ++ [x]) = some x := by
  induction l with
  | nil => simp [gP, k]
  | cons a t ih => simp only [gP] at h; split at h
                   · cases h
                   · rename_i z; simp only [List.cons_append, gP]; rw [if_neg z]; exact ih h
theorem c11 (s : PipeSysState) (i w r : Nat) (u : UserQuota) (e : findPipe i s.pipes = none) (g : findUser w s.users = some u) (hr : r > 0) (a : u.softLimit ≤ u.pipeUserPages) (b : u.pipeUserPages < u.hardLimit) : ∃ q, findPipe i (stepPipeSys s (.createPipe i w r)).pipes = some q ∧ q.ringSize = 1 := by
  simp only [stepPipeSys, g]; rw [if_neg (by rw [e]; simp; omega), if_neg (by omega)]
  (try dsimp only); rw [e2] at e ⊢; exact ⟨_, ga _ _ _ e rfl, by simp [a]⟩
theorem step_ok (s : PipeSysState) (o : PipeOp) (hv : ValidPipeSys s) : ValidPipeSys (stepPipeSys s o) := by
  have h := (kv s).1 hv; have ⟨h1, h2, h3, h4, h5⟩ := h
  cases o with
  | createPipe i w r =>
    simp only [stepPipeSys]; split
    · exact hv
    · rename_i z; simp only [Bool.or_eq_true, not_or, beq_iff_eq] at z; split
      · exact hv
      · rename_i u e; split
        · exact hv
        · rename_i y; rw [e1] at e; obtain ⟨u1, u0⟩ := (v_ku w id _ u e h1 rfl).1; have uv := h3 u u1; unfold UV at uv; rw [u0] at uv
          have ng := z.2; rw [e2] at ng; have ng := gk _ _ (oi _ (Bool.eq_false_iff.2 ng))
          have Z : ∀ n, 0 < n → n ≤ u.hardLimit - u.pipeUserPages → K (uU w (fun x => { x with pipeUserPages := x.pipeUserPages + n }) s.users) (s.pipes ++ [⟨i, w, 0, 0, n, [], 1, 1⟩]) := fun n n0 n1 => by
            refine uu _ _ _ h w u e (u.pipeUserPages + n) _ rfl (by omega) ?_ (fun x k => ?_) ?_ (by rw [List.map_append]; exact na _ _ h2 ng) fun p m => ?_
            · rw [ca]; simp only [A]; simp; exact uv.2.2
            · rw [ca]; simp [A, Ne.symm k]
            · rw [ca]; simp only [RZ]; omega
            · rcases List.mem_append.1 m with m | m
              · exact h4 p m
              · rw [List.mem_singleton.1 m]; exact ⟨⟨n0, Nat.le_refl _, Nat.zero_le _, rfl, fun b m => (by cases m)⟩, List.mem_map.2 ⟨u, u1, u0⟩⟩
          refine (kv _).2 ?_; (try dsimp only); rw [e3]; split
          · exact Z 1 (by omega) (by omega)
          · exact Z _ (Nat.lt_min.2 ⟨Nat.pos_of_ne_zero z.1, by omega⟩) (Nat.min_le_right _ _)
  | pipeWrite i n =>
    simp only [stepPipeSys]; split
    · exact hv
    · rename_i z; have z : n ≠ 0 := by simpa using z
      split
      · exact hv
      · rename_i p e; split
        · exact hv
        · split
          · exact hv
          · split
            · split <;> exact hv
            · rename_i y; rw [e2] at e; refine (kv _).2 ?_; (try dsimp only); rw [e4]
              refine pu _ _ h i p e _ (by rfl) (by rfl) (by rfl) fun ⟨v1, v2, v3, v4, v5⟩ => ⟨v1, by (try dsimp only); omega, by (try dsimp only); omega, by simp only [List.length_append, List.length_singleton]; omega, fun b m => ?_⟩
              rcases List.mem_append.1 m with m | m
              · exact v5 b m
              · rw [List.mem_singleton.1 m]; exact ⟨Nat.lt_min.2 ⟨Nat.pos_of_ne_zero z, by decide⟩, Nat.min_le_right _ _⟩
  | pipeRead i =>
    simp only [stepPipeSys]; split
    · rename_i p e; split
      · rename_i b r q; rw [e2] at e; refine (kv _).2 ?_; (try dsimp only); rw [e4]
        refine pu _ _ h i p e _ (by rfl) (by rfl) (by rfl) fun ⟨v1, v2, v3, v4, v5⟩ => ?_
        rw [q] at v4 v5; rw [List.length_cons] at v4
        exact ⟨v1, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, fun x m => v5 x (List.mem_cons_of_mem _ m)⟩
      · exact hv
    · exact hv
  | resizePipe i n =>
    simp only [stepPipeSys]; split
    · exact hv
    · rename_i z; have z : n ≠ 0 := by simpa using z
      split
      · exact hv
      · rename_i p e; split
        · exact hv
        · rename_i u eu; split
          · exact hv
          · rename_i y1; split
            · exact hv
            · rename_i y2; simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at y2
              rw [e2] at e; rw [e1] at eu; obtain ⟨u1, u0⟩ := (v_ku p.uid id _ u eu h1 rfl).1; have uv := h3 u u1; unfold UV at uv; rw [u0] at uv
              obtain ⟨⟨a1, a0⟩, a2, a3, a4, -⟩ := ku i (fun x => { x with ringSize := n }) _ p e h2 rfl
              have L := cl (A p.uid) _ p a1; have w1 := a4 (A p.uid); have w2 := a4 RZ; simp [A] at L w1; simp only [RZ] at w2
              refine (kv _).2 ?_; (try dsimp only); rw [e3, e4]
              refine uu _ _ _ h p.uid u eu (u.pipeUserPages + n - p.ringSize) _ rfl ?_ ?_ (fun x k => ?_) ?_ (by rw [a2]; exact h2) fun x m => ?_
              · by_cases c : n > p.ringSize
                · have := y2 c; omega
                · omega
              · first | omega | ((try simp only [A] at *); (try simp at *); omega)
              · have := a4 (A x); simp [A, Ne.symm k] at this; exact this
              · first | omega | ((try simp only [RZ] at *); (try simp at *); omega)
              · rcases a3 x m with q | q
                · rw [q]; obtain ⟨⟨v1, v2, v3, v4, v5⟩, v6⟩ := h4 p a1; exact ⟨⟨Nat.pos_of_ne_zero z, v2, Nat.le_of_not_lt y1, v4, v5⟩, v6⟩
                · exact h4 x q.1
  | closeReader i =>
    simp only [stepPipeSys]; split
    · rename_i p e; split
      · exact hv
      · rw [e2] at e; refine (kv _).2 ?_; (try dsimp only); rw [e4]; exact pu _ _ h i p e _ (by rfl) (by rfl) (by rfl) (fun v => v)
    · exact hv
  | destroyPipe i =>
    simp only [stepPipeSys]; split
    · rename_i p e; rw [e2] at e; have a1 := (ku i id _ p e h2 rfl).1.1; obtain ⟨u, mu, u0⟩ := List.mem_map.1 (h4 p a1).2; have u0 : u.uid = p.uid := u0
      have eu := v_mf _ h1 u mu; rw [u0] at eu; have uv := h3 u mu; unfold UV at uv; rw [u0] at uv
      have L := cl (A p.uid) _ p a1; have w1 := rf (A p.uid) i _ h2 p e; have w2 := rf RZ i _ h2 p e
      rw [show A p.uid p = p.ringSize from by simp [A]] at L w1; rw [show RZ p = p.ringSize from rfl] at w2
      refine (kv _).2 ?_; (try dsimp only); rw [e3]
      refine uu _ _ _ h p.uid u eu (u.pipeUserPages - p.ringSize) _ rfl (by omega) (by omega) (fun x k => ?_) (by omega) (ns _ _ h2 (List.filter_sublist.map _)) fun x m => h4 x (List.mem_filter.1 m |>.1)
      have := rf (A x) i _ h2 p e; rw [show A x p = 0 from by simp [A, Ne.symm k]] at this; exact this
    · exact hv
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint gU
--nohint uU
--nohint gP
--nohint uP
--nohint e1
--nohint e2
--nohint e3
--nohint e4
--nohint cn
--nohint ca
--nohint uo
--nohint ku
--nohint gn
--nohint gk
--nohint mf
--nohint v_cn
--nohint v_ca
--nohint v_uo
--nohint v_ku
--nohint v_mf
--nohint A
--nohint RZ
--nohint PG
--nohint s1
--nohint s2
--nohint s3
--nohint cl
--nohint rf
--nohint LV
--nohint UV
--nohint K
--nohint kv
--nohint pu
--nohint uu
--nohint ini



theorem run_ok (ops : List PipeOp) : ∀ s, ValidPipeSys s → ValidPipeSys (runPipeSys s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i a b; exact run_ok _ _ (ini _ a b)
  · grind [ValidPipeSys, stepPipeSys, NoDupNat, PIPE_BUF, findUser, updateUser, findPipe, updatePipe, sumUserRingSizes, sumAllUserPages, sumAllRingSizes, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pipeId_ap_id, NoDupNat_uid_ap_id, c4, ga, c11]
  · grind [ValidPipeSys, stepPipeSys, NoDupNat, PIPE_BUF, findUser, updateUser, findPipe, updatePipe, sumUserRingSizes, sumAllUserPages, sumAllRingSizes, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pipeId_ap_id, NoDupNat_uid_ap_id, c4, ga, c11]
  · grind [ValidPipeSys, stepPipeSys, NoDupNat, PIPE_BUF, findUser, updateUser, findPipe, updatePipe, sumUserRingSizes, sumAllUserPages, sumAllRingSizes, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pipeId_ap_id, NoDupNat_uid_ap_id, c4, ga, c11]
  · first | (rename_i h e a b c d z; exact c4 _ _ _ _ h e a b c z) | (rename_i h e a b c d q z; exact c4 _ _ _ _ h e a b c z)
  · grind [ValidPipeSys, stepPipeSys, NoDupNat, PIPE_BUF, findUser, updateUser, findPipe, updatePipe, sumUserRingSizes, sumAllUserPages, sumAllRingSizes, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pipeId_ap_id, NoDupNat_uid_ap_id, c4, ga, c11]
  · grind [ValidPipeSys, stepPipeSys, NoDupNat, PIPE_BUF, findUser, updateUser, findPipe, updatePipe, sumUserRingSizes, sumAllUserPages, sumAllRingSizes, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pipeId_ap_id, NoDupNat_uid_ap_id, c4, ga, c11]
  · grind [ValidPipeSys, stepPipeSys, NoDupNat, PIPE_BUF, findUser, updateUser, findPipe, updatePipe, sumUserRingSizes, sumAllUserPages, sumAllRingSizes, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pipeId_ap_id, NoDupNat_uid_ap_id, c4, ga, c11]
  · grind [ValidPipeSys, stepPipeSys, NoDupNat, PIPE_BUF, findUser, updateUser, findPipe, updatePipe, sumUserRingSizes, sumAllUserPages, sumAllRingSizes, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pipeId_ap_id, NoDupNat_uid_ap_id, c4, ga, c11]
  · grind [ValidPipeSys, stepPipeSys, NoDupNat, PIPE_BUF, findUser, updateUser, findPipe, updatePipe, sumUserRingSizes, sumAllUserPages, sumAllRingSizes, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pipeId_ap_id, NoDupNat_uid_ap_id, c4, ga, c11]
  · grind [ValidPipeSys, stepPipeSys, NoDupNat, PIPE_BUF, findUser, updateUser, findPipe, updatePipe, sumUserRingSizes, sumAllUserPages, sumAllRingSizes, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pipeId_ap_id, NoDupNat_uid_ap_id, c4, ga, c11]
  · first | (rename_i h e g r a b; exact c11 _ _ _ _ _ e g r a b) | (rename_i h e g r a b q; exact c11 _ _ _ _ _ e g r a b)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
