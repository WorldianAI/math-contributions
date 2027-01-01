/-
  AutoPrize (autoprize.org), problem linux-signal-posix-rt-queue-sigmask-tif-pending
  Accepted 2026-12-31, proof id 60231, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem removeRtBySeq_mem (k : Nat) (l : List RtSig) (x : RtSig) (h : x ∈ removeRtBySeq k l) : x ∈ l := by
  induction l <;> first | grind [removeRtBySeq] | grind (splits := 20) [removeRtBySeq, Option.isSome]
theorem removeNat_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeNat k l) : x ∈ l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removeNat k l).length + 1 = l.length := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removeNat k l = l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removeNat k l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem NoDupNat_removeNat (k : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (removeNat k l) := by
  induction l <;> first | grind [removeNat, NoDupNat, removeNat_mem] | grind (splits := 20) [removeNat, NoDupNat, removeNat_mem, Option.isSome]
theorem removeNat_not (k : Nat) (l : List Nat) (h : NoDupNat l) : k ∉ removeNat k l := by
  induction l <;> first | grind [removeNat, NoDupNat, removeNat_mem] | grind (splits := 20) [removeNat, NoDupNat, removeNat_mem, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem removeRtBySeq_gm (seq : Nat) (l : List RtSig) (x : RtSig) (h : x ∈ removeRtBySeq seq l) : x ∈ l := by
  induction l <;> first | grind [removeRtBySeq] | grind (splits := 20) [removeRtBySeq, Option.isSome]
theorem removeRtBySeq_gk (seq : Nat) (l : List RtSig) (x : RtSig) (h : x ∈ l) (hc : ¬(x.seq == seq)) : x ∈ removeRtBySeq seq l := by
  induction l <;> first | grind [removeRtBySeq] | grind (splits := 20) [removeRtBySeq, Option.isSome]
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
theorem pickMinUnblockedStd_pk (blocked0 : List Nat)  (l : List Nat) : ∀ (best0 : Option Nat) (e : Nat) (h : pickMinUnblockedStd blocked0 best0 l = some e), best0 = some e ∨ e ∈ l := by
  induction l with
  | nil => intro o e h; simp [pickMinUnblockedStd] at h; simp [h]
  | cons a0 t ih => intro o e h; first | grind [pickMinUnblockedStd] | (cases o <;> simp only [pickMinUnblockedStd] at h <;> grind)
theorem pickMinUnblockedRt_pk (blocked0 : List Nat)  (l : List RtSig) : ∀ (best0 : Option RtSig) (e : RtSig) (h : pickMinUnblockedRt blocked0 best0 l = some e), best0 = some e ∨ e ∈ l := by
  induction l with
  | nil => intro o e h; simp [pickMinUnblockedRt] at h; simp [h]
  | cons a0 t ih => intro o e h; first | grind [pickMinUnblockedRt] | (cases o <;> simp only [pickMinUnblockedRt] at h <;> grind)
theorem removeRtBySeq_rz_hh (seq0 : Nat) (l : List RtSig) (h : ∀ y ∈ l, y.seq ≠ seq0) : removeRtBySeq seq0 l = l := by
  induction l with
  | nil => simp [removeRtBySeq]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeRtBySeq, *]
theorem removeRtBySeq_rk_hh (seq0 : Nat) (l : List RtSig) (hn : (l.map (·.seq)).Nodup) (x : RtSig) : x ∈ removeRtBySeq seq0 l ↔ x ∈ l ∧ x.seq ≠ seq0 := by
  induction l with
  | nil => simp [removeRtBySeq]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeRtBySeq_rz_hh seq0 t; have hm : ∀ y ∈ t, y.seq ≠ a0.seq := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.seq = seq0
    · have w := hz (by rw [← c]; exact hm); simp [removeRtBySeq, c, w]; grind
    · simp [removeRtBySeq, c, i]; grind
theorem List_length_removeRtBySeq_rm_hh  (seq0 : Nat) (l : List RtSig) (e : RtSig) (hn : (l.map (·.seq)).Nodup) (hm : e ∈ l) (hk : e.seq = seq0) : List.length  (removeRtBySeq seq0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeRtBySeq_rz_hh seq0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeRtBySeq, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.seq = seq0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeRtBySeq, List.length_cons, c] at *; omega
--auto
theorem pk (bl : List Nat) (ss : List Nat) : ∀ (o : Option Nat) (b : Nat), pickMinUnblockedStd bl o ss = some b → ((b ∈ ss ∧ bl.contains b = false) ∨ o = some b) ∧ (∀ x ∈ ss, bl.contains x = false → b ≤ x) ∧ (∀ c, o = some c → b ≤ c) := by
  induction ss with
  | nil => intro o b h; simp only [pickMinUnblockedStd] at h; subst h; exact ⟨Or.inr rfl, by simp, fun c e => by cases e; exact Nat.le_refl _⟩
  | cons a t ih =>
    intro o b h; simp only [pickMinUnblockedStd] at h; split at h
    · rename_i c; obtain ⟨i1, i2, i3⟩ := ih o b h; refine ⟨?_, fun x hx hb => ?_, i3⟩
      · rcases i1 with g | g
        · exact Or.inl ⟨by simp [g.1], g.2⟩
        · exact Or.inr g
      · rcases List.mem_cons.1 hx with g | g
        · rw [g, c] at hb; cases hb
        · exact i2 x g hb
    · rename_i c; have c' : bl.contains a = false := by simpa using c
      obtain ⟨i1, i2, i3⟩ := ih _ b h; have j := i3 _ rfl
      cases o with
      | none => simp only at i1 j; refine ⟨Or.inl ?_, fun x hx hb => ?_, by simp⟩
                · rcases i1 with g | g
                  · exact ⟨by simp [g.1], g.2⟩
                  · cases g; exact ⟨by simp, c'⟩
                · rcases List.mem_cons.1 hx with g | g
                  · rw [g]; exact j
                  · exact i2 x g hb
      | some d =>
        simp only at i1 j; refine ⟨?_, fun x hx hb => ?_, fun e he => ?_⟩
        · rcases i1 with g | g
          · exact Or.inl ⟨by simp [g.1], g.2⟩
          · split at g
            · cases g; exact Or.inl ⟨by simp, c'⟩
            · exact Or.inr g
        · rcases List.mem_cons.1 hx with g | g
          · rw [g]; split at j
            · exact j
            · rename_i q; simp at q; omega
          · exact i2 x g hb
        · cases he; split at j
          · rename_i q; simp at q; omega
          · exact j
theorem pr (bl : List Nat) (q : List RtSig) : ∀ (o : Option RtSig) (b : RtSig), pickMinUnblockedRt bl o q = some b → b ∈ q ∨ o = some b := by
  induction q with
  | nil => intro o b h; exact Or.inr h
  | cons a t ih =>
    intro o b h; simp only [pickMinUnblockedRt] at h; split at h
    · rcases ih _ _ h with g | g
      · exact Or.inl (by simp [g])
      · exact Or.inr g
    · rcases ih _ _ h with g | g
      · exact Or.inl (by simp [g])
      · cases o with
        | none => simp only at g; cases g; exact Or.inl (by simp)
        | some d => simp only at g; split at g
                    · cases g; exact Or.inl (by simp)
                    · exact Or.inr g
theorem rl (r : RtSig) (q : List RtSig) (h : r ∈ q) : (removeRtBySeq r.seq q).length + 1 = q.length := by
  induction q with
  | nil => simp at h
  | cons a t ih => simp only [removeRtBySeq]; split
                   · rfl
                   · rename_i c; rcases List.mem_cons.1 h with g | g
                     · subst g; simp at c
                     · simp only [List.length_cons, ih g]
--nohint pk
--nohint pr
--nohint rl

set_option maxHeartbeats 0 in
theorem step_ok (s : SigState) (op : SigOp) (h : ValidSig s) : ValidSig (stepSig s op) := by
  simp only [ValidSig] at h
  cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSig]); (repeat' apply And.intro)))
  · grind [isStdSig, hasDeliverable, recalcPending]
  · grind [isStdSig, hasDeliverable, recalcPending]
  · grind [NoDupNat, isStdSig, hasDeliverable, recalcPending, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [NoDupNat, isStdSig, hasDeliverable, recalcPending, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [isStdSig, hasDeliverable, recalcPending]
  · grind [isStdSig, hasDeliverable, recalcPending]
  · grind [isStdSig, hasDeliverable, recalcPending]
  · grind [isStdSig, hasDeliverable, recalcPending]
  · grind [isStdSig, hasDeliverable, recalcPending]
  · grind [isStdSig, hasDeliverable, recalcPending]
  · grind [isStdSig, isRtSig, hasDeliverable, recalcPending]
  · grind [isStdSig, isRtSig, hasDeliverable, recalcPending]
  · grind [NoDupNat, isStdSig, isRtSig, hasDeliverable, recalcPending, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [NoDupNat, isStdSig, isRtSig, hasDeliverable, recalcPending, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [isStdSig, isRtSig, hasDeliverable, recalcPending]
  · grind [isStdSig, isRtSig, hasDeliverable, recalcPending]
  · grind [isStdSig, isRtSig, hasDeliverable, recalcPending]
  · grind [isStdSig, isRtSig, hasDeliverable, recalcPending]
  · grind [isStdSig, isRtSig, hasDeliverable, recalcPending]
  · grind [isStdSig, isRtSig, hasDeliverable, recalcPending]
  · grind [isUnblockable, isStdSig, isRtSig, hasDeliverable, recalcPending]
  · grind [isUnblockable, isStdSig, isRtSig, hasDeliverable, recalcPending]
  · grind [NoDupNat, isUnblockable, isStdSig, isRtSig, hasDeliverable, recalcPending, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [NoDupNat, isUnblockable, isStdSig, isRtSig, hasDeliverable, recalcPending, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [isUnblockable, isStdSig, isRtSig, hasDeliverable, recalcPending]
  · grind [isUnblockable, isStdSig, isRtSig, hasDeliverable, recalcPending]
  · grind [isUnblockable, isStdSig, isRtSig, hasDeliverable, recalcPending]
  · grind [isUnblockable, isStdSig, isRtSig, hasDeliverable, recalcPending]
  · grind [isUnblockable, isStdSig, isRtSig, hasDeliverable, recalcPending]
  · grind [isUnblockable, isStdSig, isRtSig, hasDeliverable, recalcPending]
  · grind [removeNat, hasDeliverable, recalcPending, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne]
  · grind [removeNat, hasDeliverable, recalcPending, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne]
  · grind [NoDupNat, removeNat, hasDeliverable, recalcPending, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [NoDupNat, removeNat, hasDeliverable, recalcPending, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [removeNat, hasDeliverable, recalcPending, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne]
  · grind [removeNat, hasDeliverable, recalcPending, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne]
  · grind [removeNat, hasDeliverable, recalcPending, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne]
  · grind [removeNat, hasDeliverable, recalcPending, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne]
  · grind [removeNat, hasDeliverable, recalcPending, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne]
  · grind [removeNat, hasDeliverable, recalcPending, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne]
  · grind [removeNat, pickMinUnblockedStd, hasDeliverable, recalcPending, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, pickMinUnblockedStd_pk]
  · grind [removeNat, pickMinUnblockedStd, hasDeliverable, recalcPending, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, pickMinUnblockedStd_pk]
  · grind [NoDupNat, removeNat, pickMinUnblockedStd, hasDeliverable, recalcPending, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, pickMinUnblockedStd_pk]
  · grind [NoDupNat, removeNat, pickMinUnblockedStd, hasDeliverable, recalcPending, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, pickMinUnblockedStd_pk]
  · grind [removeNat, pickMinUnblockedStd, hasDeliverable, recalcPending, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, pickMinUnblockedStd_pk]
  · grind [removeNat, pickMinUnblockedStd, hasDeliverable, recalcPending, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, pickMinUnblockedStd_pk]
  · grind [removeNat, pickMinUnblockedStd, hasDeliverable, recalcPending, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, pickMinUnblockedStd_pk]
  · grind [removeNat, pickMinUnblockedStd, hasDeliverable, recalcPending, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, pickMinUnblockedStd_pk]
  · grind [removeNat, pickMinUnblockedStd, hasDeliverable, recalcPending, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, pickMinUnblockedStd_pk]
  · grind [removeNat, pickMinUnblockedStd, hasDeliverable, recalcPending, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, pickMinUnblockedStd_pk]
  · grind [removeRtBySeq, pickMinUnblockedStd, pickMinUnblockedRt, hasDeliverable, recalcPending, removeRtBySeq_mem, removeRtBySeq_gm, removeRtBySeq_gk, pickMinUnblockedStd_pk, pickMinUnblockedRt_pk]
  · grind [removeRtBySeq, pickMinUnblockedStd, pickMinUnblockedRt, hasDeliverable, recalcPending, removeRtBySeq_mem, removeRtBySeq_gm, removeRtBySeq_gk, pickMinUnblockedStd_pk, pickMinUnblockedRt_pk]
  · grind [NoDupNat, removeRtBySeq, pickMinUnblockedStd, pickMinUnblockedRt, hasDeliverable, recalcPending, removeRtBySeq_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeRtBySeq_gm, removeRtBySeq_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, pickMinUnblockedStd_pk, pickMinUnblockedRt_pk]
  · grind [NoDupNat, removeRtBySeq, pickMinUnblockedStd, pickMinUnblockedRt, hasDeliverable, recalcPending, removeRtBySeq_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeRtBySeq_gm, removeRtBySeq_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, pickMinUnblockedStd_pk, pickMinUnblockedRt_pk]
  · grind [removeRtBySeq, pickMinUnblockedStd, pickMinUnblockedRt, hasDeliverable, recalcPending, removeRtBySeq_mem, removeRtBySeq_gm, removeRtBySeq_gk, pickMinUnblockedStd_pk, pickMinUnblockedRt_pk]
  · grind [removeRtBySeq, pickMinUnblockedStd, pickMinUnblockedRt, hasDeliverable, recalcPending, removeRtBySeq_mem, removeRtBySeq_gm, removeRtBySeq_gk, pickMinUnblockedStd_pk, pickMinUnblockedRt_pk]
  · rename_i r e; have q := rl r s.rtQueue (by rcases pr _ _ _ _ e with g | g; exact g; cases g)
    have := h.2.2.2.2.2.2.1; show (removeRtBySeq r.seq s.rtQueue).length ≤ s.rlimPending; omega
  · grind [removeRtBySeq, pickMinUnblockedStd, pickMinUnblockedRt, hasDeliverable, recalcPending, removeRtBySeq_mem, removeRtBySeq_gm, removeRtBySeq_gk, pickMinUnblockedStd_pk, pickMinUnblockedRt_pk]
  · grind [removeRtBySeq, pickMinUnblockedStd, pickMinUnblockedRt, hasDeliverable, recalcPending, removeRtBySeq_mem, removeRtBySeq_gm, removeRtBySeq_gk, pickMinUnblockedStd_pk, pickMinUnblockedRt_pk]
  · rename_i r e; have q := rl r s.rtQueue (by rcases pr _ _ _ _ e with g | g; exact g; cases g)
    have := h.2.2.2.2.2.2.2.2.2; show (removeRtBySeq r.seq s.rtQueue).length + (s.rtDeliveredTotal + 1) = s.rtQueuedTotal; omega
theorem run_ok (ops : List SigOp) : ∀ s, ValidSig s → ValidSig (runSig s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (rlimPending : Nat) : ValidSig (initSig rlimPending) := by
  first | (simp [ValidSig, initSig, NoDupNat, isUnblockable, isStdSig, isRtSig, removeNat, removeRtBySeq, pickMinUnblockedStd, pickMinUnblockedRt, hasDeliverable, recalcPending, removeRtBySeq_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeRtBySeq_gm, removeRtBySeq_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, pickMinUnblockedStd_pk, pickMinUnblockedRt_pk]; done) | grind [ValidSig, initSig, NoDupNat, isUnblockable, isStdSig, isRtSig, removeNat, removeRtBySeq, pickMinUnblockedStd, pickMinUnblockedRt, hasDeliverable, recalcPending, removeRtBySeq_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeRtBySeq_gm, removeRtBySeq_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, pickMinUnblockedStd_pk, pickMinUnblockedRt_pk] | (simp [ValidSig, initSig, NoDupNat, isUnblockable, isStdSig, isRtSig, removeNat, removeRtBySeq, pickMinUnblockedStd, pickMinUnblockedRt, hasDeliverable, recalcPending, removeRtBySeq_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeRtBySeq_gm, removeRtBySeq_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, pickMinUnblockedStd_pk, pickMinUnblockedRt_pk]; omega)
theorem reach_ok (rlimPending : Nat) (ops : List SigOp) : ValidSig (runSig (initSig rlimPending) ops) := run_ok ops _ (init_ok rlimPending)
grind_pattern reach_ok => runSig (initSig rlimPending) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSig, initSig, NoDupNat, isUnblockable, isStdSig, isRtSig, removeNat, removeRtBySeq, pickMinUnblockedStd, pickMinUnblockedRt, hasDeliverable, recalcPending, removeRtBySeq_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeRtBySeq_gm, removeRtBySeq_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, pickMinUnblockedStd_pk, pickMinUnblockedRt_pk]; done) | grind [ValidSig, initSig, NoDupNat, isUnblockable, isStdSig, isRtSig, removeNat, removeRtBySeq, pickMinUnblockedStd, pickMinUnblockedRt, hasDeliverable, recalcPending, removeRtBySeq_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeRtBySeq_gm, removeRtBySeq_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, pickMinUnblockedStd_pk, pickMinUnblockedRt_pk] | (simp [ValidSig, initSig, NoDupNat, isUnblockable, isStdSig, isRtSig, removeNat, removeRtBySeq, pickMinUnblockedStd, pickMinUnblockedRt, hasDeliverable, recalcPending, removeRtBySeq_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeRtBySeq_gm, removeRtBySeq_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, pickMinUnblockedStd_pk, pickMinUnblockedRt_pk]; omega))
  · rfl
  · rfl
  · (simp_all [NoDupNat, isUnblockable, isStdSig, isRtSig, removeNat, removeRtBySeq, pickMinUnblockedStd, pickMinUnblockedRt, hasDeliverable, initSig, recalcPending, stepSig, runSig, ValidSig, sigWitnessTrace, removeRtBySeq_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeRtBySeq_gm, removeRtBySeq_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, pickMinUnblockedStd_pk, pickMinUnblockedRt_pk]; done)
  · (simp_all [NoDupNat, isUnblockable, isStdSig, isRtSig, removeNat, removeRtBySeq, pickMinUnblockedStd, pickMinUnblockedRt, hasDeliverable, initSig, recalcPending, stepSig, runSig, ValidSig, sigWitnessTrace, removeRtBySeq_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeRtBySeq_gm, removeRtBySeq_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, pickMinUnblockedStd_pk, pickMinUnblockedRt_pk]; done)
  · grind [ValidSig, stepSig, NoDupNat, isUnblockable, isStdSig, isRtSig, removeNat, removeRtBySeq, pickMinUnblockedStd, pickMinUnblockedRt, hasDeliverable, recalcPending, removeRtBySeq_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeRtBySeq_gm, removeRtBySeq_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, pickMinUnblockedStd_pk, pickMinUnblockedRt_pk]
  · rename_i e; rcases (pk _ _ _ _ e).1 with g | g
    · exact g.2
    · cases g
  · rename_i e x h1 h2; exact (pk _ _ _ _ e).2.1 x h1 h2
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, isUnblockable, isStdSig, isRtSig, removeNat, removeRtBySeq, pickMinUnblockedStd, pickMinUnblockedRt, hasDeliverable, recalcPending, removeRtBySeq_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeRtBySeq_gm, removeRtBySeq_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, pickMinUnblockedStd_pk, pickMinUnblockedRt_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, isUnblockable, isStdSig, isRtSig, removeNat, removeRtBySeq, pickMinUnblockedStd, pickMinUnblockedRt, hasDeliverable, recalcPending, removeRtBySeq_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeRtBySeq_gm, removeRtBySeq_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, pickMinUnblockedStd_pk, pickMinUnblockedRt_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, isUnblockable, isStdSig, isRtSig, removeNat, removeRtBySeq, pickMinUnblockedStd, pickMinUnblockedRt, hasDeliverable, recalcPending, removeRtBySeq_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeRtBySeq_gm, removeRtBySeq_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, pickMinUnblockedStd_pk, pickMinUnblockedRt_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, isUnblockable, isStdSig, isRtSig, removeNat, removeRtBySeq, pickMinUnblockedStd, pickMinUnblockedRt, hasDeliverable, recalcPending, removeRtBySeq_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeRtBySeq_gm, removeRtBySeq_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, pickMinUnblockedStd_pk, pickMinUnblockedRt_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, isUnblockable, isStdSig, isRtSig, removeNat, removeRtBySeq, pickMinUnblockedStd, pickMinUnblockedRt, hasDeliverable, recalcPending, removeRtBySeq_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeRtBySeq_gm, removeRtBySeq_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, pickMinUnblockedStd_pk, pickMinUnblockedRt_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, isUnblockable, isStdSig, isRtSig, removeNat, removeRtBySeq, pickMinUnblockedStd, pickMinUnblockedRt, hasDeliverable, recalcPending, removeRtBySeq_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeRtBySeq_gm, removeRtBySeq_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, pickMinUnblockedStd_pk, pickMinUnblockedRt_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, isUnblockable, isStdSig, isRtSig, removeNat, removeRtBySeq, pickMinUnblockedStd, pickMinUnblockedRt, hasDeliverable, recalcPending, removeRtBySeq_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeRtBySeq_gm, removeRtBySeq_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, pickMinUnblockedStd_pk, pickMinUnblockedRt_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, isUnblockable, isStdSig, isRtSig, removeNat, removeRtBySeq, pickMinUnblockedStd, pickMinUnblockedRt, hasDeliverable, recalcPending, removeRtBySeq_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeRtBySeq_gm, removeRtBySeq_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, pickMinUnblockedStd_pk, pickMinUnblockedRt_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, isUnblockable, isStdSig, isRtSig, removeNat, removeRtBySeq, pickMinUnblockedStd, pickMinUnblockedRt, hasDeliverable, recalcPending, removeRtBySeq_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeRtBySeq_gm, removeRtBySeq_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, pickMinUnblockedStd_pk, pickMinUnblockedRt_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, isUnblockable, isStdSig, isRtSig, removeNat, removeRtBySeq, pickMinUnblockedStd, pickMinUnblockedRt, hasDeliverable, recalcPending, removeRtBySeq_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeRtBySeq_gm, removeRtBySeq_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, pickMinUnblockedStd_pk, pickMinUnblockedRt_pk]))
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
