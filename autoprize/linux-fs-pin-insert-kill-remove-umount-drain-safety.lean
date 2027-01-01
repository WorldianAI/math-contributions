/-
  AutoPrize (autoprize.org), problem linux-fs-pin-insert-kill-remove-umount-drain-safety
  Accepted 2026-12-31, proof id 59979, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findPin_mem (k : Nat) (l : List FsPin) (e : FsPin) (h : findPin k l = some e) : e ∈ l ∧ e.pinId = k := by
  induction l <;> first | grind [findPin] | grind (splits := 20) [findPin, Option.isSome]
theorem findPin_none (k : Nat) (l : List FsPin) (h : findPin k l = none) : ∀ e ∈ l, e.pinId ≠ k := by
  induction l <;> first | grind [findPin] | grind (splits := 20) [findPin, Option.isSome]
theorem findPin_isNone (k : Nat) (l : List FsPin) (h : (findPin k l).isSome = false) : findPin k l = none := by
  induction l <;> first | grind [findPin, Option.isSome] | grind (splits := 20) [findPin, Option.isSome, Option.isSome]
theorem findPin_uniq (l : List FsPin) (e : FsPin) (hn : NoDupPins l) (h : e ∈ l) : findPin e.pinId l = some e := by
  induction l <;> first | grind [findPin, NoDupPins] | grind (splits := 20) [findPin, NoDupPins, Option.isSome]
theorem updPin_mem (k : Nat) (fn : FsPin → FsPin) (l : List FsPin) (x : FsPin) (h : x ∈ updPin k fn l) : x ∈ l ∨ ∃ e, findPin k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findPin, updPin] | grind (splits := 20) [findPin, updPin, Option.isSome]
theorem updPin_same (k : Nat) (fn : FsPin → FsPin) (l : List FsPin) (hf : ∀ e, (fn e).pinId = e.pinId) : findPin k (updPin k fn l) = (findPin k l).map fn := by
  induction l <;> first | grind [findPin, updPin] | grind (splits := 20) [findPin, updPin, Option.isSome]
theorem updPin_other (k j : Nat) (fn : FsPin → FsPin) (l : List FsPin) (hf : ∀ e, (fn e).pinId = e.pinId) (h : j ≠ k) : findPin j (updPin k fn l) = findPin j l := by
  induction l <;> first | grind [findPin, updPin] | grind (splits := 20) [findPin, updPin, Option.isSome]
theorem updPin_memk (k : Nat) (fn : FsPin → FsPin) (l : List FsPin) (x : FsPin) (hf : ∀ e, (fn e).pinId = e.pinId) (hn : NoDupPins l) (h : x ∈ updPin k fn l) : (x ∈ l ∧ x.pinId ≠ k) ∨ ∃ e, findPin k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findPin, updPin, NoDupPins, updPin_mem, findPin_mem] | grind (splits := 20) [findPin, updPin, NoDupPins, updPin_mem, findPin_mem, Option.isSome]
theorem updPin_length (k : Nat) (fn : FsPin → FsPin) (l : List FsPin) : (updPin k fn l).length = l.length := by
  induction l <;> first | grind [updPin] | grind (splits := 20) [updPin, Option.isSome]
theorem NoDupPins_updPin (k : Nat) (fn : FsPin → FsPin) (l : List FsPin) (hf : ∀ e, (fn e).pinId = e.pinId) (h : NoDupPins l) : NoDupPins (updPin k fn l) := by
  induction l <;> first | grind [updPin, NoDupPins, findPin_mem, updPin_mem] | grind (splits := 20) [updPin, NoDupPins, findPin_mem, updPin_mem, Option.isSome]
theorem NoDupPins_append (l : List FsPin) (a : FsPin) (h : NoDupPins l) (h2 : ∀ x ∈ l, x.pinId ≠ a.pinId) : NoDupPins (l ++ [a]) := by
  induction l <;> first | grind [NoDupPins] | grind (splits := 20) [NoDupPins, Option.isSome]
theorem NoDupPins_cat_pinId (l m : List FsPin) : NoDupPins (l ++ m) ↔ NoDupPins l ∧ NoDupPins m ∧ ∀ x ∈ l, ∀ y ∈ m, x.pinId ≠ y.pinId := by
  induction l <;> first | grind [NoDupPins] | grind (splits := 20) [NoDupPins, Option.isSome]
theorem findPin_gs (pid : Nat) (l : List FsPin) (x : FsPin) (h : findPin pid l = some x) : x ∈ l ∧ (x.pinId == pid) := by
  induction l <;> first | grind [findPin] | grind (splits := 20) [findPin, Option.isSome]
theorem findPin_gn (pid : Nat) (l : List FsPin) (h : findPin pid l = none) : ∀ x ∈ l, ¬(x.pinId == pid) := by
  induction l <;> first | grind [findPin] | grind (splits := 20) [findPin, Option.isSome]
theorem countPinPhase_app_add (ph : PinPhase) (l m : List FsPin) : countPinPhase ph (l ++ m) = countPinPhase ph l + countPinPhase ph m := by
  induction l <;> first | grind [countPinPhase] | grind (splits := 20) [countPinPhase, Option.isSome]
theorem countLivePinsForMnt_app_add (mnt : Nat) (l m : List FsPin) : countLivePinsForMnt mnt (l ++ m) = countLivePinsForMnt mnt l + countLivePinsForMnt mnt m := by
  induction l <;> first | grind [countLivePinsForMnt] | grind (splits := 20) [countLivePinsForMnt, Option.isSome]
theorem countPinPhase_updPin (ph : PinPhase) (k : Nat) (fn : FsPin → FsPin) (l : List FsPin) (e : FsPin) (h : findPin k l = some e) : countPinPhase ph (updPin k fn l) + ((if e.phase == ph then 1 else 0)) = countPinPhase ph l + ((if (fn e).phase == ph then 1 else 0)) := by
  induction l <;> first | grind [findPin, updPin, countPinPhase] | grind (splits := 20) [findPin, updPin, countPinPhase, Option.isSome]
theorem countLivePinsForMnt_updPin (mnt : Nat) (k : Nat) (fn : FsPin → FsPin) (l : List FsPin) (e : FsPin) (h : findPin k l = some e) : countLivePinsForMnt mnt (updPin k fn l) + ((if e.mntId == mnt && e.phase != .dead then 1 else 0)) = countLivePinsForMnt mnt l + ((if (fn e).mntId == mnt && (fn e).phase != .dead then 1 else 0)) := by
  induction l <;> first | grind [findPin, updPin, countLivePinsForMnt] | grind (splits := 20) [findPin, updPin, countLivePinsForMnt, Option.isSome]
theorem countPinPhase_findPin_ge (ph : PinPhase) (k : Nat) (l : List FsPin) (e : FsPin) (h : findPin k l = some e) : ((if e.phase == ph then 1 else 0)) ≤ countPinPhase ph l := by
  induction l <;> first | grind [findPin, countPinPhase] | grind (splits := 20) [findPin, countPinPhase, Option.isSome]
theorem countLivePinsForMnt_findPin_ge (mnt : Nat) (k : Nat) (l : List FsPin) (e : FsPin) (h : findPin k l = some e) : ((if e.mntId == mnt && e.phase != .dead then 1 else 0)) ≤ countLivePinsForMnt mnt l := by
  induction l <;> first | grind [findPin, countLivePinsForMnt] | grind (splits := 20) [findPin, countLivePinsForMnt, Option.isSome]
theorem NoDupPins_n_hh (l : List FsPin) : (NoDupPins l) ↔ (l.map (·.pinId)).Nodup := by
  induction l with
  | nil => simp [NoDupPins]
  | cons a0 t ih => simp only [NoDupPins, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupPins_ap_id (a : FsPin) (l : List FsPin) (h : NoDupPins l) (h2 : ∀ x ∈ l, x.pinId ≠ a.pinId) : NoDupPins (l ++ [a]) := by
  rw [NoDupPins_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updPin_pinId_s_hh (pid : Nat) (fn : FsPin → FsPin) (l : List FsPin) (hf_fn : ∀ x, (fn x).pinId = x.pinId) : ((updPin pid fn l).map (·.pinId)).Sublist (l.map (·.pinId)) := by
  induction l with
  | nil => simp [updPin]
  | cons a0 t ih =>
    simp only [updPin, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupPins_updPin_id (pid : Nat) (fn : FsPin → FsPin) (l : List FsPin) (hf_fn : ∀ x, (fn x).pinId = x.pinId) (h : NoDupPins l) : NoDupPins (updPin pid fn l) := by
  rw [NoDupPins_n_hh] at h ⊢; exact h.sublist (updPin_pinId_s_hh pid fn l hf_fn)
theorem countPinPhase_findPin_fle (ph : PinPhase) (k0 : Nat) (l0 : List FsPin) (e0 : FsPin) (h : findPin k0 l0 = some e0) : (if e0.phase == ph then 1 else 0) ≤ countPinPhase ph l0 := by
  induction l0 with
  | nil => simp [findPin] at h
  | cons a0 t0 ih =>
    simp only [findPin] at h; split at h
    · cases h; simp only [countPinPhase]; omega
    · have := ih h; simp only [countPinPhase]; omega
theorem countLivePinsForMnt_findPin_fle (mnt : Nat) (k0 : Nat) (l0 : List FsPin) (e0 : FsPin) (h : findPin k0 l0 = some e0) : (if e0.mntId == mnt && e0.phase != .dead then 1 else 0) ≤ countLivePinsForMnt mnt l0 := by
  induction l0 with
  | nil => simp [findPin] at h
  | cons a0 t0 ih =>
    simp only [findPin] at h; split at h
    · cases h; simp only [countLivePinsForMnt]; omega
    · have := ih h; simp only [countLivePinsForMnt]; omega
--auto
theorem clz (m : Nat) (l : List FsPin) : 0 < countLivePinsForMnt m l ↔ ∃ p ∈ l, p.mntId = m ∧ p.phase ≠ .dead := by
  induction l with
  | nil => simp [countLivePinsForMnt]
  | cons a t ih => simp only [countLivePinsForMnt]; split
                   · rename_i c; simp at c; exact ⟨fun _ => ⟨a, by simp, c.1, c.2⟩, fun _ => by omega⟩
                   · rename_i c; simp at c; rw [Nat.zero_add, ih]; constructor
                     · rintro ⟨p, a1, a2⟩; exact ⟨p, by simp [a1], a2⟩
                     · rintro ⟨p, a1, a2, a3⟩; rcases List.mem_cons.1 a1 with g | g
                       · subst g; exact absurd (c a2) a3
                       · exact ⟨p, g, a2, a3⟩
--nohint clz

theorem foz (j k : Nat) (f : FsPin → FsPin) (hf : ∀ x, (f x).pinId = x.pinId) (l : List FsPin) (h : j ≠ k) : findPin j (updPin k f l) = findPin j l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updPin]; split
                   · rename_i c; simp only [beq_iff_eq] at c; have z : ¬ (a.pinId == j) = true := by simp only [beq_iff_eq]; exact fun z => h (z.symm.trans c)
                     simp only [findPin, hf, if_neg z]
                   · simp only [findPin, ih]
theorem fqz (k : Nat) (f : FsPin → FsPin) (hf : ∀ x, (f x).pinId = x.pinId) (l : List FsPin) (e : FsPin) (h : findPin k l = some e) : findPin k (updPin k f l) = some (f e) := by
  induction l with
  | nil => simp [findPin] at h
  | cons a t ih => simp only [findPin] at h; simp only [updPin]; split at h
                   · rename_i c; rw [if_pos c]; have h := Option.some.inj h; subst h; simp only [findPin, hf, if_pos c]
                   · rename_i c; rw [if_neg c]; simp only [findPin, if_neg c]; exact ih h
--nohint foz
--nohint fqz

theorem fmz (k : Nat) (l : List FsPin) (v : FsPin) (h : findPin k l = some v) : v ∈ l ∧ v.pinId = k := by
  induction l with
  | nil => simp [findPin] at h
  | cons a t ih => simp only [findPin] at h; split at h
                   · rename_i c; cases h; exact ⟨by simp, by simpa using c⟩
                   · have := ih h; exact ⟨by simp [this.1], this.2⟩
theorem apz (k : Nat) (a v : FsPin) (l : List FsPin) (h : findPin k l = some v) : findPin k (l ++ [a]) = some v := by
  induction l with
  | nil => simp [findPin] at h
  | cons b t ih => simp only [List.cons_append, findPin] at h ⊢; split at h
                   · rename_i c; rw [if_pos c]; exact h
                   · rename_i c; rw [if_neg c]; exact ih h
theorem fzz (s : FsPinState) (op : FsPinOp) (k : Nat) (v : FsPin) (hv : ValidFsPin s) (hp : v.phase = PinPhase.dead) (h : findPin k s.pins = some v) : findPin k (stepFsPin s op).pins = some v := by
  have hm := fmz _ _ _ h
  cases op <;> simp only [stepFsPin] <;> (repeat' split) <;> first | exact h | exact apz _ _ _ _ h | (refine (foz _ _ _ (by intro _; rfl) _ ?_).trans h; intro e; subst e; simp_all; done) | (simp only [findPin]; split <;> simp_all; done) | (simp only [ValidFsPin] at hv; grind [findPin])
--nohint fmz
--nohint apz
--nohint fzz

theorem step_ok (s : FsPinState) (op : FsPinOp) (h : ValidFsPin s) : ValidFsPin (stepFsPin s op) := by
  have hv0 := h
  simp only [ValidFsPin] at h
  cases op <;> (try simp only [stepFsPin]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidFsPin]); (repeat' apply And.intro) <;> first | omega | grind [ValidFsPin, findPin, updPin, countPinPhase, countLivePinsForMnt, NoDupPins, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle] | ((try have q0 := countPinPhase_findPin_fle (h := by assumption) ..); (try have q1 := countLivePinsForMnt_findPin_fle (h := by assumption) ..); first | omega | grind [ValidFsPin, findPin, updPin, countPinPhase, countLivePinsForMnt, NoDupPins, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle]) | grind (splits := 20) [ValidFsPin, Option.isSome, findPin, updPin, countPinPhase, countLivePinsForMnt, NoDupPins, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle, cases PinPhase] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidFsPin, findPin, updPin, countPinPhase, countLivePinsForMnt, NoDupPins, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle, cases PinPhase]) | ((skip) <;> grind [ValidFsPin, Option.isSome, findPin, updPin, countPinPhase, countLivePinsForMnt, NoDupPins, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle, cases PinPhase]) | (simp_all [Option.isSome]; grind [findPin, updPin, countPinPhase, countLivePinsForMnt, NoDupPins, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle]) | grind (splits := 25) (ematch := 10) [ValidFsPin, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findPin, updPin, countPinPhase, countLivePinsForMnt, NoDupPins, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle, cases PinPhase]))
theorem run_ok (ops : List FsPinOp) : ∀ s, ValidFsPin s → ValidFsPin (runFsPin s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidFsPin (initFsPin ) := by
  first | (simp [ValidFsPin, initFsPin, findPin, updPin, countPinPhase, countLivePinsForMnt, NoDupPins, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle]; done) | grind [ValidFsPin, initFsPin, findPin, updPin, countPinPhase, countLivePinsForMnt, NoDupPins, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle] | (simp [ValidFsPin, initFsPin, findPin, updPin, countPinPhase, countLivePinsForMnt, NoDupPins, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle]; omega)
theorem reach_ok  (ops : List FsPinOp) : ValidFsPin (runFsPin (initFsPin ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runFsPin (initFsPin ) ops

theorem fzr (k : Nat) (v : FsPin) (hp : v.phase = PinPhase.dead) (ops : List FsPinOp) : ∀ s : FsPinState, ValidFsPin s → findPin k s.pins = some v → findPin k (runFsPin s ops).pins = some v := by
  induction ops with
  | nil => intro s _ h; exact h
  | cons o r ih => intro s hv h; exact ih _ (step_ok s o hv) (fzz s o k v hv hp h)


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidFsPin, initFsPin, findPin, updPin, countPinPhase, countLivePinsForMnt, NoDupPins, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle]; done) | grind [ValidFsPin, initFsPin, findPin, updPin, countPinPhase, countLivePinsForMnt, NoDupPins, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle] | (simp [ValidFsPin, initFsPin, findPin, updPin, countPinPhase, countLivePinsForMnt, NoDupPins, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle]; omega))
  · rename_i s m p h h1 h2 h3
    have c := (clz m s.pins).2 ⟨p, h1, h2, h3⟩
    simp only [stepFsPin]; rw [if_pos c]
  · rename_i s m p h h1 h2 h3
    have c := (clz m s.pins).2 ⟨p, h1, h2, h3⟩
    simp only [stepFsPin]; rw [if_pos c]
  · rename_i s m h h1
    have c : ¬ 0 < countLivePinsForMnt m s.pins := fun c => by obtain ⟨p, a, b, d⟩ := (clz m s.pins).1 c; exact d (h1 p a b)
    simp only [stepFsPin]; rw [if_neg c]
  · rename_i s m h h1
    have c : ¬ 0 < countLivePinsForMnt m s.pins := fun c => by obtain ⟨p, a, b, d⟩ := (clz m s.pins).1 c; exact d (h1 p a b)
    simp only [stepFsPin]; rw [if_neg c]
  · (simp_all [findPin, updPin, countPinPhase, countLivePinsForMnt, initFsPin, stepFsPin, runFsPin, NoDupPins, ValidFsPin, fsPinWitnessTrace, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle]; done)
  · (simp_all [findPin, updPin, countPinPhase, countLivePinsForMnt, initFsPin, stepFsPin, runFsPin, NoDupPins, ValidFsPin, fsPinWitnessTrace, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle]; done)
  · grind [ValidFsPin, stepFsPin, findPin, updPin, countPinPhase, countLivePinsForMnt, NoDupPins, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle]
  · grind [ValidFsPin, stepFsPin, findPin, updPin, countPinPhase, countLivePinsForMnt, NoDupPins, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle]
  · rename_i A0 A1 A2 A3 A4 A5 A6
    exact fzr _ _ A6 A1 A0 A4 A5
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFsPin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPin, updPin, countPinPhase, countLivePinsForMnt, NoDupPins, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFsPin]) <;> (repeat' split) <;> first | rfl | grind [findPin, updPin, countPinPhase, countLivePinsForMnt, NoDupPins, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFsPin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPin, updPin, countPinPhase, countLivePinsForMnt, NoDupPins, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFsPin]) <;> (repeat' split) <;> first | rfl | grind [findPin, updPin, countPinPhase, countLivePinsForMnt, NoDupPins, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFsPin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPin, updPin, countPinPhase, countLivePinsForMnt, NoDupPins, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFsPin]) <;> (repeat' split) <;> first | rfl | grind [findPin, updPin, countPinPhase, countLivePinsForMnt, NoDupPins, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFsPin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPin, updPin, countPinPhase, countLivePinsForMnt, NoDupPins, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFsPin]) <;> (repeat' split) <;> first | rfl | grind [findPin, updPin, countPinPhase, countLivePinsForMnt, NoDupPins, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFsPin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPin, updPin, countPinPhase, countLivePinsForMnt, NoDupPins, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFsPin]) <;> (repeat' split) <;> first | rfl | grind [findPin, updPin, countPinPhase, countLivePinsForMnt, NoDupPins, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFsPin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPin, updPin, countPinPhase, countLivePinsForMnt, NoDupPins, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFsPin]) <;> (repeat' split) <;> first | rfl | grind [findPin, updPin, countPinPhase, countLivePinsForMnt, NoDupPins, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFsPin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPin, updPin, countPinPhase, countLivePinsForMnt, NoDupPins, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFsPin]) <;> (repeat' split) <;> first | rfl | grind [findPin, updPin, countPinPhase, countLivePinsForMnt, NoDupPins, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFsPin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPin, updPin, countPinPhase, countLivePinsForMnt, NoDupPins, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFsPin]) <;> (repeat' split) <;> first | rfl | grind [findPin, updPin, countPinPhase, countLivePinsForMnt, NoDupPins, findPin_mem, findPin_none, findPin_isNone, findPin_uniq, updPin_mem, updPin_same, updPin_other, updPin_memk, updPin_length, NoDupPins_updPin, NoDupPins_append, NoDupPins_cat_pinId, findPin_gs, findPin_gn, countPinPhase_app_add, countLivePinsForMnt_app_add, countPinPhase_updPin, countLivePinsForMnt_updPin, countPinPhase_findPin_ge, countLivePinsForMnt_findPin_ge, NoDupPins_ap_id, NoDupPins_updPin_id, countPinPhase_findPin_fle, countLivePinsForMnt_findPin_fle]))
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
