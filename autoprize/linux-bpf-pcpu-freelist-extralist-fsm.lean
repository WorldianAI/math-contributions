/-
  AutoPrize (autoprize.org), problem linux-bpf-pcpu-freelist-extralist-fsm
  Accepted 2026-12-31, proof id 59787, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumList_append (l m : List Nat) : sumList (l ++ m) = sumList l + sumList m := by
  induction l <;> first | grind [sumList] | grind (splits := 20) [sumList, Option.isSome]
theorem sumList_app_add  (l m : List Nat) : sumList  (l ++ m) = sumList  l + sumList  m := by
  induction l <;> first | grind [sumList] | grind (splits := 20) [sumList, Option.isSome]
--w110
theorem aa (l : List Nat) (n : Nat) : ∀ i, (addAt l i n).length = l.length ∧ (i < l.length → sumList (addAt l i n) = sumList l + n) := by
  induction l with
  | nil => intro i; exact ⟨rfl, by simp⟩
  | cons a t ih => intro i; cases i with
    | zero => refine ⟨rfl, fun _ => ?_⟩; simp only [addAt, sumList]; omega
    | succ i => have q := ih i; refine ⟨by simp [addAt, q.1], fun h => ?_⟩; have := q.2 (by simpa using h); simp only [addAt, sumList]; omega
theorem am (l : List Nat) (n c k : Nat) (h : l.length = k) (hk : 1 ≤ k) : (addAt l (c % k) n).length = k ∧ sumList (addAt l (c % k) n) = sumList l + n := by
  have q := aa l n (c % k); exact ⟨q.1.trans h, q.2 (by rw [h]; exact Nat.mod_lt _ hk)⟩
theorem da (l : List Nat) : ∀ i, (decAt l i).length = l.length ∧ (0 < getAt l i → sumList (decAt l i) + 1 = sumList l) := by
  induction l with
  | nil => intro i; exact ⟨rfl, by simp [getAt]⟩
  | cons a t ih => intro i; cases i with
    | zero => refine ⟨rfl, fun h => ?_⟩; simp only [getAt] at h; simp only [decAt, sumList]; omega
    | succ i => have q := ih i; refine ⟨by simp [decAt, q.1], fun h => ?_⟩; have := q.2 h; simp only [decAt, sumList]; omega
theorem fz (l : List Nat) (n : Nat) : ∀ s i, findNonZero l s n = some i → 0 < getAt l i := by
  induction n with
  | zero => intro s i h; simp [findNonZero] at h
  | succ n ih => intro s i h; simp only [findNonZero] at h; split at h
                 · cases h
                 · split at h
                   · cases h; assumption
                   · exact ih _ _ h
theorem dz (l : List Nat) (s n i : Nat) (h : findNonZero l s n = some i) : (decAt l i).length = l.length ∧ sumList (decAt l i) + 1 = sumList l := ⟨(da l i).1, (da l i).2 (fz _ _ _ _ h)⟩
theorem rp (n : Nat) : sumList (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, sumList, ih]
--nohint aa
--nohint da
--nohint fz
--nohint am
--stepalt rw [(am _ _ _ _ h.2.2.1 h.1).1]
--stepalt rw [(am _ _ _ _ h.2.2.1 h.1).2]; omega
--stepalt have q := dz _ _ _ _ (by assumption); omega
--stepalt (rw [(am _ _ _ _ h.2.2.1 h.1).2]; simp at *; omega)

theorem step_ok (s : PcpuState) (op : PcpuOp) (h : ValidPcpu s) : ValidPcpu (stepPcpu s op) := by
  simp only [ValidPcpu] at h
  cases op <;> (try simp only [stepPcpu]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidPcpu]); (repeat' apply And.intro) <;> first | omega | (rw [(am _ _ _ _ h.2.2.1 h.1).1]) | (rw [(am _ _ _ _ h.2.2.1 h.1).2]; omega) | (have q := dz _ _ _ _ (by assumption); omega) | ((rw [(am _ _ _ _ h.2.2.1 h.1).2]; simp at *; omega)) | grind [ValidPcpu, sumList, getAt, addAt, decAt, findNonZero, sumList_append, sumList_app_add, dz, rp] | grind (splits := 20) [ValidPcpu, Option.isSome, sumList, getAt, addAt, decAt, findNonZero, sumList_append, sumList_app_add, dz, rp] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidPcpu, sumList, getAt, addAt, decAt, findNonZero, sumList_append, sumList_app_add, dz, rp]) | ((skip) <;> grind [ValidPcpu, Option.isSome, sumList, getAt, addAt, decAt, findNonZero, sumList_append, sumList_app_add, dz, rp]) | (simp_all [Option.isSome]; grind [sumList, getAt, addAt, decAt, findNonZero, sumList_append, sumList_app_add, dz, rp]) | grind (splits := 25) (ematch := 10) [ValidPcpu, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, sumList, getAt, addAt, decAt, findNonZero, sumList_append, sumList_app_add, dz, rp]))
theorem run_ok (ops : List PcpuOp) : ∀ s, ValidPcpu s → ValidPcpu (runPcpu s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cpus : Nat) : ValidPcpu (initPcpu cpus) := by
  first | (simp [ValidPcpu, initPcpu, sumList, getAt, addAt, decAt, findNonZero, sumList_append, sumList_app_add, dz, rp]; done) | grind [ValidPcpu, initPcpu, sumList, getAt, addAt, decAt, findNonZero, sumList_append, sumList_app_add, dz, rp] | (simp [ValidPcpu, initPcpu, sumList, getAt, addAt, decAt, findNonZero, sumList_append, sumList_app_add, dz, rp]; omega)
theorem reach_ok (cpus : Nat) (ops : List PcpuOp) : ValidPcpu (runPcpu (initPcpu cpus) ops) := run_ok ops _ (init_ok cpus)
grind_pattern reach_ok => runPcpu (initPcpu cpus) ops

theorem fnn (l : List Nat) (hl : 0 < l.length) (n : Nat) : ∀ s, findNonZero l s n = none → ∀ k, k < n → getAt l ((s + k) % l.length) = 0 := by
  induction n with
  | zero => intro s _ k h; omega
  | succ n ih => intro s h k hk; simp only [findNonZero] at h; split at h
                 · rename_i c; simp at c; rw [c] at hl; simp at hl
                 · split at h
                   · cases h
                   · rename_i c; cases k with
                     | zero => simpa using c
                     | succ k => have := ih _ h k (by omega); rw [show s + (k + 1) = s + 1 + k by omega]; exact this
theorem md (L s i : Nat) (h : i < L) : ∃ k, k < L ∧ (s + k) % L = i := by
  have r := Nat.mod_lt s (Nat.lt_of_le_of_lt (Nat.zero_le i) h); have d := Nat.div_add_mod s L
  by_cases c : s % L ≤ i
  · refine ⟨i - s % L, by omega, ?_⟩; rw [show s + (i - s % L) = L * (s / L) + i by omega, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt h
  · refine ⟨i + L - s % L, by omega, ?_⟩; rw [show s + (i + L - s % L) = L * (s / L + 1) + i by rw [Nat.mul_add]; omega, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt h
theorem sz (l : List Nat) (h : ∀ i, i < l.length → getAt l i = 0) : sumList l = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => have a0 := h 0 (by simp); simp only [getAt] at a0; simp only [sumList, a0, Nat.zero_add]; exact ih fun i hi => h (i + 1) (by simpa using hi)
theorem pp (s : PcpuState) (c : Nat) (h : ValidPcpu s) (h1 : 0 < sumList s.cpuCounts + s.extralist) : (stepPcpu s (.pop c)).inUse = s.inUse + 1 ∧ (stepPcpu s (.pop c)).totalPops = s.totalPops + 1 ∧ (stepPcpu s (.pop c)).emptyRejects = s.emptyRejects := by
  simp only [stepPcpu]; split
  · exact ⟨rfl, rfl, rfl⟩
  · rename_i e; have l1 := h.2.2.1; have l2 := h.1
    have z := sz s.cpuCounts fun i hi => by
      obtain ⟨k, k1, k2⟩ := md _ c i hi; rw [← k2]; exact fnn _ (by omega) _ _ e k (by omega)
    rw [if_pos (by omega)]; exact ⟨rfl, rfl, rfl⟩
--nohint fnn
--nohint md
--nohint sz
--nohint pp

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPcpu, initPcpu, sumList, getAt, addAt, decAt, findNonZero, sumList_append, sumList_app_add, dz, rp]; done) | grind [ValidPcpu, initPcpu, sumList, getAt, addAt, decAt, findNonZero, sumList_append, sumList_app_add, dz, rp] | (simp [ValidPcpu, initPcpu, sumList, getAt, addAt, decAt, findNonZero, sumList_append, sumList_app_add, dz, rp]; omega))
  · rename_i l i n h
    exact (aa l n i).1
  · rename_i l i n h
    exact (aa l n i).2 h
  · rename_i l i n h
    exact (da l _).1
  · rename_i l i n h h1
    exact (da l _).2 h1
  · rename_i s c h h1
    exact (pp s c h h1).1
  · rename_i s c h h1
    exact (pp s c h h1).2.1
  · rename_i s c h h1
    exact (pp s c h h1).2.2
  · grind [ValidPcpu, stepPcpu, sumList, getAt, addAt, decAt, findNonZero, sumList_append, sumList_app_add, dz, rp]
  · grind [ValidPcpu, stepPcpu, sumList, getAt, addAt, decAt, findNonZero, sumList_append, sumList_app_add, dz, rp]
  · grind [ValidPcpu, stepPcpu, sumList, getAt, addAt, decAt, findNonZero, sumList_append, sumList_app_add, dz, rp]
  · grind [ValidPcpu, stepPcpu, sumList, getAt, addAt, decAt, findNonZero, sumList_append, sumList_app_add, dz, rp]
  · grind [ValidPcpu, stepPcpu, sumList, getAt, addAt, decAt, findNonZero, sumList_append, sumList_app_add, dz, rp]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPcpu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumList, getAt, addAt, decAt, findNonZero, sumList_append, sumList_app_add, dz, rp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPcpu]) <;> (repeat' split) <;> first | rfl | grind [sumList, getAt, addAt, decAt, findNonZero, sumList_append, sumList_app_add, dz, rp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPcpu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumList, getAt, addAt, decAt, findNonZero, sumList_append, sumList_app_add, dz, rp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPcpu]) <;> (repeat' split) <;> first | rfl | grind [sumList, getAt, addAt, decAt, findNonZero, sumList_append, sumList_app_add, dz, rp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPcpu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumList, getAt, addAt, decAt, findNonZero, sumList_append, sumList_app_add, dz, rp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPcpu]) <;> (repeat' split) <;> first | rfl | grind [sumList, getAt, addAt, decAt, findNonZero, sumList_append, sumList_app_add, dz, rp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPcpu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumList, getAt, addAt, decAt, findNonZero, sumList_append, sumList_app_add, dz, rp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPcpu]) <;> (repeat' split) <;> first | rfl | grind [sumList, getAt, addAt, decAt, findNonZero, sumList_append, sumList_app_add, dz, rp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPcpu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumList, getAt, addAt, decAt, findNonZero, sumList_append, sumList_app_add, dz, rp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPcpu]) <;> (repeat' split) <;> first | rfl | grind [sumList, getAt, addAt, decAt, findNonZero, sumList_append, sumList_app_add, dz, rp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPcpu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumList, getAt, addAt, decAt, findNonZero, sumList_append, sumList_app_add, dz, rp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPcpu]) <;> (repeat' split) <;> first | rfl | grind [sumList, getAt, addAt, decAt, findNonZero, sumList_append, sumList_app_add, dz, rp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPcpu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumList, getAt, addAt, decAt, findNonZero, sumList_append, sumList_app_add, dz, rp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPcpu]) <;> (repeat' split) <;> first | rfl | grind [sumList, getAt, addAt, decAt, findNonZero, sumList_append, sumList_app_add, dz, rp]))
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
