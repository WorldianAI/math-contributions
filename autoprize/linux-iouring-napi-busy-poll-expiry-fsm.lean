/-
  AutoPrize (autoprize.org), problem linux-iouring-napi-busy-poll-expiry-fsm
  Accepted 2026-12-31, proof id 59771, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem AllNapiIdsPos_mem (l : List NapiEntry) (e : NapiEntry) (h : AllNapiIdsPos l) (hm : e ∈ l) : 0 < e.napiId := by
  induction l <;> first | grind [AllNapiIdsPos] | grind (splits := 20) [AllNapiIdsPos, Option.isSome]
theorem AllNapiIdsPos_append (l m : List NapiEntry) : AllNapiIdsPos (l ++ m) ↔ AllNapiIdsPos l ∧ AllNapiIdsPos m := by
  induction l <;> first | grind [AllNapiIdsPos] | grind (splits := 20) [AllNapiIdsPos, Option.isSome]
theorem refreshNapiEntry_len_le (id newExp : Nat) (st : Bool) (l : List NapiEntry) : (refreshNapiEntry id newExp st l).length ≤ l.length := by
  induction l <;> first | grind [refreshNapiEntry] | grind (splits := 20) [refreshNapiEntry, Option.isSome]
theorem refreshNapiEntry_len_eq (id newExp : Nat) (st : Bool) (l : List NapiEntry) : (refreshNapiEntry id newExp st l).length = l.length := by
  induction l <;> first | grind [refreshNapiEntry] | grind (splits := 20) [refreshNapiEntry, Option.isSome]
theorem AllNapiIdsPos_refreshNapiEntry_p (id newExp : Nat) (st : Bool) (l : List NapiEntry) (h : AllNapiIdsPos l) : AllNapiIdsPos (refreshNapiEntry id newExp st l) := by
  induction l <;> first | grind [refreshNapiEntry, AllNapiIdsPos] | grind (splits := 20) [refreshNapiEntry, AllNapiIdsPos, Option.isSome]
theorem AllNapiIdsPos_cat (l m : List NapiEntry) : AllNapiIdsPos (l ++ m) ↔ AllNapiIdsPos l ∧ AllNapiIdsPos m := by
  induction l <;> first | grind [AllNapiIdsPos] | grind (splits := 20) [AllNapiIdsPos, Option.isSome]
theorem hasNapiId_ex_napiId (k : Nat) (l : List NapiEntry) : hasNapiId k l = true ↔ ∃ e ∈ l, e.napiId = k := by
  induction l <;> first | grind [hasNapiId] | grind (splits := 20) [hasNapiId, Option.isSome]
theorem AllDynamicUnexpired_cat (k : Nat) (l m : List NapiEntry) : AllDynamicUnexpired k (l ++ m) ↔ AllDynamicUnexpired k l ∧ AllDynamicUnexpired k m := by
  induction l <;> first | grind [AllDynamicUnexpired] | grind (splits := 20) [AllDynamicUnexpired, Option.isSome]
theorem hasNapiId_gx (id : Nat) (l : List NapiEntry) : hasNapiId id l = true ↔ ∃ x ∈ l, (x.napiId == id) := by
  induction l <;> first | grind [hasNapiId] | grind (splits := 20) [hasNapiId, Option.isSome]
theorem AllNapiIdsPos_gp  (l : List NapiEntry) (x : NapiEntry) (h : AllNapiIdsPos l) (hm : x ∈ l) : (0 < x.napiId) := by
  induction l <;> first | grind [AllNapiIdsPos] | grind (splits := 20) [AllNapiIdsPos, Option.isSome]
theorem AllDynamicUnexpired_gp (tick : Nat) (l : List NapiEntry) : AllDynamicUnexpired tick l ↔ ∀ x ∈ l, ((x.isStatic = false → tick < x.expiryTick)) := by
  induction l <;> first | grind [AllDynamicUnexpired] | grind (splits := 20) [AllDynamicUnexpired, Option.isSome]
theorem hasNapiId_app_or (id : Nat) (l m : List NapiEntry) : hasNapiId id (l ++ m) = (hasNapiId id l || hasNapiId id m) := by
  induction l <;> first | grind [hasNapiId] | grind (splits := 20) [hasNapiId, Option.isSome]
theorem UniqueNapiIds_n_hh (l : List NapiEntry) : (UniqueNapiIds l) ↔ (l.map (·.napiId)).Nodup := by
  induction l with
  | nil => simp [UniqueNapiIds]
  | cons a0 t ih => simp only [UniqueNapiIds, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem refreshNapiEntry_napiId_s_hh (id newExp : Nat) (st : Bool) (l : List NapiEntry) : ((refreshNapiEntry id newExp st l).map (·.napiId)).Sublist (l.map (·.napiId)) := by
  induction l with
  | nil => simp [refreshNapiEntry]
  | cons a0 t ih =>
    simp only [refreshNapiEntry, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem UniqueNapiIds_ap_id (a : NapiEntry) (l : List NapiEntry) (h : UniqueNapiIds l) (h2 : ∀ x ∈ l, x.napiId ≠ a.napiId) : UniqueNapiIds (l ++ [a]) := by
  rw [UniqueNapiIds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem UniqueNapiIds_refreshNapiEntry_id (id newExp : Nat) (st : Bool) (l : List NapiEntry) (h : UniqueNapiIds l) : UniqueNapiIds (refreshNapiEntry id newExp st l) := by
  rw [UniqueNapiIds_n_hh] at h ⊢; exact h.sublist (refreshNapiEntry_napiId_s_hh id newExp st l)
--w104
theorem ru (k n : Nat) (b : Bool) (l : List NapiEntry) : (refreshNapiEntry k n b l).length = l.length ∧ ∀ x ∈ refreshNapiEntry k n b l, ∃ y ∈ l, x.napiId = y.napiId := by
  induction l with
  | nil => exact ⟨rfl, by simp [refreshNapiEntry]⟩
  | cons a t ih => simp only [refreshNapiEntry]; split
                   · refine ⟨rfl, fun x hx => ?_⟩; rcases List.mem_cons.1 hx with q | q
                     · exact ⟨a, by simp, by rw [q]⟩
                     · exact ⟨x, by simp [q], rfl⟩
                   · refine ⟨by simp [ih.1], fun x hx => ?_⟩; rcases List.mem_cons.1 hx with q | q
                     · exact ⟨a, by simp, by rw [q]⟩
                     · obtain ⟨y, h1, h2⟩ := ih.2 x q; exact ⟨y, by simp [h1], h2⟩
theorem rn (k n : Nat) (b : Bool) (l : List NapiEntry) (h : UniqueNapiIds l) : UniqueNapiIds (refreshNapiEntry k n b l) := by
  induction l with
  | nil => exact h
  | cons a t ih => simp only [refreshNapiEntry]; split
                   · exact ⟨h.1, h.2⟩
                   · refine ⟨fun x hx => ?_, ih h.2⟩; obtain ⟨y, h1, h2⟩ := (ru _ _ _ _).2 x hx; rw [h2]; exact h.1 y h1
theorem rp (k n : Nat) (b : Bool) (l : List NapiEntry) (h : AllNapiIdsPos l) : AllNapiIdsPos (refreshNapiEntry k n b l) := by
  induction l with
  | nil => exact h
  | cons a t ih => simp only [refreshNapiEntry]; split
                   · exact ⟨h.1, h.2⟩
                   · exact ⟨h.1, ih h.2⟩
theorem rd (k n c : Nat) (b : Bool) (l : List NapiEntry) (h : AllDynamicUnexpired c l) (hn : c < n) : AllDynamicUnexpired c (refreshNapiEntry k n b l) := by
  induction l with
  | nil => exact h
  | cons a t ih => simp only [refreshNapiEntry]; split
                   · exact ⟨fun _ => hn, h.2⟩
                   · exact ⟨h.1, ih h.2⟩
theorem re (s : NapiState) (k : Nat) (b : Bool) (hv : ValidNapi s) (he : s.enabled = true) : AllDynamicUnexpired s.curTick (refreshNapiEntry k (s.curTick + s.busyPollTo) b s.entries) ∧ AllDynamicUnexpired s.curTick (refreshNapiEntry k (s.busyPollTo + s.curTick) b s.entries) := by
  have a := hv.2.2.2.2.1 he; have q := hv.2.2.2.2.2.2.2.2; exact ⟨rd _ _ _ _ _ q (by omega), rd _ _ _ _ _ q (by omega)⟩
theorem fn (p : NapiEntry → Bool) (l : List NapiEntry) (h : UniqueNapiIds l) : UniqueNapiIds (l.filter p) := by
  induction l with
  | nil => exact h
  | cons a t ih => rw [List.filter_cons]; split
                   · exact ⟨fun u hu => h.1 u (List.mem_filter.1 hu).1, ih h.2⟩
                   · exact ih h.2
theorem fp (p : NapiEntry → Bool) (l : List NapiEntry) (h : AllNapiIdsPos l) : AllNapiIdsPos (l.filter p) := by
  induction l with
  | nil => exact h
  | cons a t ih => rw [List.filter_cons]; split
                   · exact ⟨h.1, ih h.2⟩
                   · exact ih h.2
theorem fd (n : Nat) (l : List NapiEntry) : AllDynamicUnexpired n (l.filter (fun e => e.isStatic || decide (n < e.expiryTick))) := by
  induction l with
  | nil => trivial
  | cons a t ih => rw [List.filter_cons]; split
                   · rename_i c; simp at c; exact ⟨fun e => by simpa [e] using c, ih⟩
                   · exact ih
--nohint rd
--stepalt exact fd _ _
--stepalt exact fn _ _ h.2.2.2.2.2.2.2.1
--stepalt exact fp _ _ h.2.2.2.2.2.2.1

theorem step_ok (s : NapiState) (op : NapiOp) (h : ValidNapi s) : ValidNapi (stepNapi s op) := by
  have hv0 := h
  simp only [ValidNapi] at h
  cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidNapi]); (repeat' apply And.intro) <;> first | omega | (exact fd _ _) | (exact fn _ _ h.2.2.2.2.2.2.2.1) | (exact fp _ _ h.2.2.2.2.2.2.1) | grind [ValidNapi, hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd] | grind (splits := 20) [ValidNapi, Option.isSome, hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidNapi, hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd]) | ((skip) <;> grind [ValidNapi, Option.isSome, hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd]) | (simp_all [Option.isSome]; grind [hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd]) | grind (splits := 25) (ematch := 10) [ValidNapi, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd]))
theorem run_ok (ops : List NapiOp) : ∀ s, ValidNapi s → ValidNapi (runNapi s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (mt me : Nat) : ValidNapi (initNapi mt me) := by
  first | (simp [ValidNapi, initNapi, hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd]; done) | grind [ValidNapi, initNapi, hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd] | (simp [ValidNapi, initNapi, hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd]; omega)
theorem reach_ok (mt me : Nat) (ops : List NapiOp) : ValidNapi (runNapi (initNapi mt me) ops) := run_ok ops _ (init_ok mt me)
grind_pattern reach_ok => runNapi (initNapi mt me) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidNapi, initNapi, hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd]; done) | grind [ValidNapi, initNapi, hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd] | (simp [ValidNapi, initNapi, hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | rfl | grind [hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | rfl | grind [hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | rfl | grind [hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | rfl | grind [hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | rfl | grind [hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | rfl | grind [hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | rfl | grind [hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | rfl | grind [hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | rfl | grind [hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | rfl | grind [hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd]))
  · (simp_all [hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, initNapi, stepNapi, runNapi, ValidNapi, napiWitnessTrace, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd]; done)
  · (simp_all [hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, initNapi, stepNapi, runNapi, ValidNapi, napiWitnessTrace, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd]; done)
  · (simp_all [hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, initNapi, stepNapi, runNapi, ValidNapi, napiWitnessTrace, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd]; done)
  · (simp_all [hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, initNapi, stepNapi, runNapi, ValidNapi, napiWitnessTrace, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd]; done)
  · (simp_all [hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, initNapi, stepNapi, runNapi, ValidNapi, napiWitnessTrace, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd]; done)
  · grind [ValidNapi, stepNapi, hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd]
  · grind [ValidNapi, stepNapi, hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd]
  · grind [ValidNapi, stepNapi, hasNapiId, refreshNapiEntry, AllNapiIdsPos, UniqueNapiIds, AllDynamicUnexpired, AllNapiIdsPos_mem, AllNapiIdsPos_append, refreshNapiEntry_len_le, refreshNapiEntry_len_eq, AllNapiIdsPos_refreshNapiEntry_p, AllNapiIdsPos_cat, hasNapiId_ex_napiId, AllDynamicUnexpired_cat, hasNapiId_gx, AllNapiIdsPos_gp, AllDynamicUnexpired_gp, hasNapiId_app_or, UniqueNapiIds_ap_id, UniqueNapiIds_refreshNapiEntry_id, ru, rn, rp, re, fn, fp, fd]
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
