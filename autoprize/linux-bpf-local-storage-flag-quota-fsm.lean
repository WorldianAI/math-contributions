/-
  AutoPrize (autoprize.org), problem linux-bpf-local-storage-flag-quota-fsm
  Accepted 2026-12-31, proof id 59715, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem rl (m v : Nat) (l : List (Nat × Nat)) : (replaceEntry m v l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => obtain ⟨k, u⟩ := a; simp only [replaceEntry]; split <;> simp [ih]
theorem rk (j m v : Nat) (l : List (Nat × Nat)) (h : lookupEntry j l = none) : lookupEntry j (replaceEntry m v l) = none := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨k, u⟩ := a; simp only [lookupEntry] at h; split at h
    · cases h
    · rename_i c; simp only [replaceEntry]; split <;> simp only [lookupEntry, c, Bool.false_eq_true, if_false]
      · exact h
      · exact ih h
theorem rd (m v : Nat) (l : List (Nat × Nat)) (h : keysDistinct l) : keysDistinct (replaceEntry m v l) := by
  induction l with
  | nil => exact h
  | cons a t ih =>
    obtain ⟨k, u⟩ := a; simp only [replaceEntry]; split
    · exact h
    · exact ⟨rk _ _ _ _ h.1, ih h.2⟩
theorem ak (j m v : Nat) (l : List (Nat × Nat)) (h : lookupEntry j l = none) (hj : j ≠ m) : lookupEntry j (l ++ [(m, v)]) = none := by
  induction l with
  | nil => simp [lookupEntry, hj.symm]
  | cons a t ih =>
    obtain ⟨k, u⟩ := a; simp only [lookupEntry] at h; split at h
    · cases h
    · rename_i c; simp only [List.cons_append, lookupEntry, c, Bool.false_eq_true, if_false]; exact ih h
theorem ad (m v : Nat) (l : List (Nat × Nat)) (h : keysDistinct l) (hn : lookupEntry m l = none) : keysDistinct (l ++ [(m, v)]) := by
  induction l with
  | nil => exact ⟨rfl, trivial⟩
  | cons a t ih =>
    obtain ⟨k, u⟩ := a; simp only [lookupEntry] at hn; split at hn
    · cases hn
    · rename_i c; simp at c; exact ⟨ak _ _ _ _ h.1 c, ih h.2 hn⟩
theorem mk (j m : Nat) (l : List (Nat × Nat)) (h : lookupEntry j l = none) : lookupEntry j (removeEntry m l) = none := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨k, u⟩ := a; simp only [lookupEntry] at h; split at h
    · cases h
    · rename_i c; simp only [removeEntry]; split
      · exact h
      · simp only [lookupEntry, c, Bool.false_eq_true, if_false]; exact ih h
theorem md (m : Nat) (l : List (Nat × Nat)) (h : keysDistinct l) : keysDistinct (removeEntry m l) := by
  induction l with
  | nil => exact h
  | cons a t ih =>
    obtain ⟨k, u⟩ := a; simp only [removeEntry]; split
    · exact h.2
    · exact ⟨mk _ _ _ h.1, ih h.2⟩
theorem ml (m v : Nat) (l : List (Nat × Nat)) (h : lookupEntry m l = some v) : (removeEntry m l).length + 1 = l.length := by
  induction l with
  | nil => simp [lookupEntry] at h
  | cons a t ih =>
    obtain ⟨k, u⟩ := a; simp only [lookupEntry] at h; simp only [removeEntry]; split at h
    · rename_i c; simp only [c, if_true, List.length_cons]
    · rename_i c; simp only [c, Bool.false_eq_true, if_false, List.length_cons, ih h]
theorem mm (m v e : Nat) (l : List (Nat × Nat)) (h : lookupEntry m l = some v) : (removeEntry m l).length * e + e = l.length * e := by
  rw [← ml m v l h, Nat.add_mul, Nat.one_mul]
theorem me (s : LocalStorageState) (m v : Nat) (hv : ValidLocalStorage s) (h : lookupEntry m s.entries = some v) : s.elemSize ≤ s.charged := by
  have := mm m v s.elemSize _ h; have := hv.2.2.2.1; omega
theorem aa (n e : Nat) : (n + 1) * e = n * e + e := by rw [Nat.add_mul, Nat.one_mul]

theorem step_ok (s : LocalStorageState) (op : LocalStorageOp) (h : ValidLocalStorage s) : ValidLocalStorage (stepLocalStorage s op) := by
  have hv0 := h
  simp only [ValidLocalStorage] at h
  cases op <;> (try simp only [stepLocalStorage]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidLocalStorage]); (repeat' apply And.intro) <;> first | omega | grind [ValidLocalStorage, lookupEntry, replaceEntry, removeEntry, keysDistinct, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa] | grind (splits := 20) [ValidLocalStorage, Option.isSome, lookupEntry, replaceEntry, removeEntry, keysDistinct, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa, cases StorageFlag] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidLocalStorage, lookupEntry, replaceEntry, removeEntry, keysDistinct, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa, cases StorageFlag]) | ((skip) <;> grind [ValidLocalStorage, Option.isSome, lookupEntry, replaceEntry, removeEntry, keysDistinct, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa, cases StorageFlag]) | (simp_all [Option.isSome]; grind [lookupEntry, replaceEntry, removeEntry, keysDistinct, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa]) | grind (splits := 25) (ematch := 10) [ValidLocalStorage, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, lookupEntry, replaceEntry, removeEntry, keysDistinct, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa, cases StorageFlag]))
theorem run_ok (ops : List LocalStorageOp) : ∀ s, ValidLocalStorage s → ValidLocalStorage (runLocalStorage s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (esize budget : Nat) : ValidLocalStorage (initLocalStorage esize budget) := by
  first | (simp [ValidLocalStorage, initLocalStorage, lookupEntry, replaceEntry, removeEntry, keysDistinct, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa]; done) | grind [ValidLocalStorage, initLocalStorage, lookupEntry, replaceEntry, removeEntry, keysDistinct, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa] | (simp [ValidLocalStorage, initLocalStorage, lookupEntry, replaceEntry, removeEntry, keysDistinct, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa]; omega)
theorem reach_ok (esize budget : Nat) (ops : List LocalStorageOp) : ValidLocalStorage (runLocalStorage (initLocalStorage esize budget) ops) := run_ok ops _ (init_ok esize budget)
grind_pattern reach_ok => runLocalStorage (initLocalStorage esize budget) ops

theorem lkr (m v u : Nat) (l : List (Nat × Nat)) (h : lookupEntry m l = some u) : lookupEntry m (replaceEntry m v l) = some v := by
  induction l with
  | nil => simp [lookupEntry] at h
  | cons a t ih =>
    obtain ⟨k, w⟩ := a; simp only [lookupEntry] at h; simp only [replaceEntry]; split at h
    · rename_i c; simp only [c, if_true, lookupEntry]
    · rename_i c; simp only [c, Bool.false_eq_true, if_false, lookupEntry]; exact ih h
theorem dst (s : LocalStorageState) (o : LocalStorageOp) (h : s.alive = false) : (stepLocalStorage s o).alive = false := by
  cases o <;> simp [stepLocalStorage, h]
theorem drn (ops : List LocalStorageOp) : ∀ s : LocalStorageState, s.alive = false → (runLocalStorage s ops).alive = false := by
  induction ops with
  | nil => intro s h; exact h
  | cons o t ih => intro s h; exact ih _ (dst _ _ h)
theorem dvv (ops : List LocalStorageOp) : ∀ s : LocalStorageState, ValidLocalStorage s → ValidLocalStorage (runLocalStorage s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons o t ih => intro s h; exact ih _ (step_ok _ _ h)
--nohint dst
--nohint dvv

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidLocalStorage, initLocalStorage, lookupEntry, replaceEntry, removeEntry, keysDistinct, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa]; done) | grind [ValidLocalStorage, initLocalStorage, lookupEntry, replaceEntry, removeEntry, keysDistinct, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa] | (simp [ValidLocalStorage, initLocalStorage, lookupEntry, replaceEntry, removeEntry, keysDistinct, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa]; omega))
  · (simp_all [lookupEntry, replaceEntry, removeEntry, keysDistinct, initLocalStorage, stepLocalStorage, runLocalStorage, ValidLocalStorage, storageWitnessOps, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa]; done)
  · (simp_all [lookupEntry, replaceEntry, removeEntry, keysDistinct, initLocalStorage, stepLocalStorage, runLocalStorage, ValidLocalStorage, storageWitnessOps, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa]; done)
  · (simp_all [lookupEntry, replaceEntry, removeEntry, keysDistinct, initLocalStorage, stepLocalStorage, runLocalStorage, ValidLocalStorage, storageWitnessOps, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa]; done)
  · rename_i s m v old ha h
    simp only [stepLocalStorage, ha, h, Bool.not_true, Bool.false_eq_true, if_false]
    exact lkr _ _ _ _ h
  · (simp_all [lookupEntry, replaceEntry, removeEntry, keysDistinct, initLocalStorage, stepLocalStorage, runLocalStorage, ValidLocalStorage, storageWitnessOps, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa]; done)
  · (simp_all [lookupEntry, replaceEntry, removeEntry, keysDistinct, initLocalStorage, stepLocalStorage, runLocalStorage, ValidLocalStorage, storageWitnessOps, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa]; done)
  · (simp_all [lookupEntry, replaceEntry, removeEntry, keysDistinct, initLocalStorage, stepLocalStorage, runLocalStorage, ValidLocalStorage, storageWitnessOps, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa]; done)
  · (simp_all [lookupEntry, replaceEntry, removeEntry, keysDistinct, initLocalStorage, stepLocalStorage, runLocalStorage, ValidLocalStorage, storageWitnessOps, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa]; done)
  · (simp_all [lookupEntry, replaceEntry, removeEntry, keysDistinct, initLocalStorage, stepLocalStorage, runLocalStorage, ValidLocalStorage, storageWitnessOps, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa]; done)
  · (simp_all [lookupEntry, replaceEntry, removeEntry, keysDistinct, initLocalStorage, stepLocalStorage, runLocalStorage, ValidLocalStorage, storageWitnessOps, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa]; done)
  · (simp_all [lookupEntry, replaceEntry, removeEntry, keysDistinct, initLocalStorage, stepLocalStorage, runLocalStorage, ValidLocalStorage, storageWitnessOps, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa]; done)
  · (simp_all [lookupEntry, replaceEntry, removeEntry, keysDistinct, initLocalStorage, stepLocalStorage, runLocalStorage, ValidLocalStorage, storageWitnessOps, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa]; done)
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runLocalStorage, lookupEntry, replaceEntry, removeEntry, keysDistinct, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa]
       | cons op t ih =>
         simp only [runLocalStorage] at *
         have h1 := ih (stepLocalStorage s op)
         cases op <;> simp only [stepLocalStorage] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLocalStorage, lookupEntry, replaceEntry, removeEntry, keysDistinct, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa])
  · rename_i s ops hv h
    exact ((dvv ops s hv).2.2.2.2.2.2.2 (drn ops s h)).1
  · rename_i s ops hv h
    exact ((dvv ops s hv).2.2.2.2.2.2.2 (drn ops s h)).2.1
  · rename_i s ops hv h
    exact ((dvv ops s hv).2.2.2.2.2.2.2 (drn ops s h)).2.2
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLocalStorage]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [lookupEntry, replaceEntry, removeEntry, keysDistinct, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLocalStorage]) <;> (repeat' split) <;> first | rfl | grind [lookupEntry, replaceEntry, removeEntry, keysDistinct, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLocalStorage]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [lookupEntry, replaceEntry, removeEntry, keysDistinct, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLocalStorage]) <;> (repeat' split) <;> first | rfl | grind [lookupEntry, replaceEntry, removeEntry, keysDistinct, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLocalStorage]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [lookupEntry, replaceEntry, removeEntry, keysDistinct, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLocalStorage]) <;> (repeat' split) <;> first | rfl | grind [lookupEntry, replaceEntry, removeEntry, keysDistinct, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLocalStorage]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [lookupEntry, replaceEntry, removeEntry, keysDistinct, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLocalStorage]) <;> (repeat' split) <;> first | rfl | grind [lookupEntry, replaceEntry, removeEntry, keysDistinct, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLocalStorage]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [lookupEntry, replaceEntry, removeEntry, keysDistinct, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLocalStorage]) <;> (repeat' split) <;> first | rfl | grind [lookupEntry, replaceEntry, removeEntry, keysDistinct, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLocalStorage]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [lookupEntry, replaceEntry, removeEntry, keysDistinct, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLocalStorage]) <;> (repeat' split) <;> first | rfl | grind [lookupEntry, replaceEntry, removeEntry, keysDistinct, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLocalStorage]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [lookupEntry, replaceEntry, removeEntry, keysDistinct, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLocalStorage]) <;> (repeat' split) <;> first | rfl | grind [lookupEntry, replaceEntry, removeEntry, keysDistinct, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLocalStorage]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [lookupEntry, replaceEntry, removeEntry, keysDistinct, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLocalStorage]) <;> (repeat' split) <;> first | rfl | grind [lookupEntry, replaceEntry, removeEntry, keysDistinct, rl, rk, rd, ak, ad, mk, md, ml, mm, me, aa]))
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
