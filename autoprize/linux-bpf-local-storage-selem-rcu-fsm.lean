/-
  AutoPrize (autoprize.org), problem linux-bpf-local-storage-selem-rcu-fsm
  Accepted 2026-12-31, proof id 60049, first solver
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
theorem sb (n e : Nat) (h : ¬ (n == 0) = true) : (n - 1) * e + e = n * e := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at h; omega⟩
  simp [Nat.add_mul]
--nohint sb

set_option maxHeartbeats 0 in
theorem step_ok (s : LocalStorageState) (op : LocalStorageOp) (h : ValidLocalStorage s) : ValidLocalStorage (stepLocalStorage s op) := by
  simp only [ValidLocalStorage] at h
  cases op <;> (try simp only [stepLocalStorage]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidLocalStorage]); (repeat' apply And.intro)))
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · grind []
  · omega
  · omega
  · omega
  · omega
  · have q := sb s.linkedElems s.elemSize (by intro c; simp_all); have := h.2.2.2.2.1; omega
  · grind []
  · have q := sb s.linkedElems s.elemSize (by intro c; simp_all); have := h.2.2.2.2.2.2.1; omega
  · grind []
  · grind []
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind []
  · grind []
theorem run_ok (ops : List LocalStorageOp) : ∀ s, ValidLocalStorage s → ValidLocalStorage (runLocalStorage s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (esz budget : Nat) : ValidLocalStorage (initLocalStorage esz budget) := by
  first | (simp [ValidLocalStorage, initLocalStorage]; done) | grind [ValidLocalStorage, initLocalStorage] | (simp [ValidLocalStorage, initLocalStorage]; omega)
theorem reach_ok (esz budget : Nat) (ops : List LocalStorageOp) : ValidLocalStorage (runLocalStorage (initLocalStorage esz budget) ops) := run_ok ops _ (init_ok esz budget)
grind_pattern reach_ok => runLocalStorage (initLocalStorage esz budget) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidLocalStorage, initLocalStorage]; done) | grind [ValidLocalStorage, initLocalStorage] | (simp [ValidLocalStorage, initLocalStorage]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runLocalStorage]
       | cons op t ih =>
         simp only [runLocalStorage] at *
         have h1 := ih (stepLocalStorage s op)
         cases op <;> simp only [stepLocalStorage] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLocalStorage])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runLocalStorage]
       | cons op t ih =>
         simp only [runLocalStorage] at *
         have h1 := ih (stepLocalStorage s op)
         cases op <;> simp only [stepLocalStorage] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLocalStorage])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runLocalStorage]
       | cons op t ih =>
         simp only [runLocalStorage] at *
         have h1 := ih (stepLocalStorage s op)
         cases op <;> simp only [stepLocalStorage] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLocalStorage])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runLocalStorage]
       | cons op t ih =>
         simp only [runLocalStorage] at *
         have h1 := ih (stepLocalStorage s op)
         cases op <;> simp only [stepLocalStorage] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLocalStorage])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runLocalStorage]
       | cons op t ih =>
         simp only [runLocalStorage] at *
         have h1 := ih (stepLocalStorage s op)
         cases op <;> simp only [stepLocalStorage] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLocalStorage])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runLocalStorage]
       | cons op t ih =>
         simp only [runLocalStorage] at *
         have h1 := ih (stepLocalStorage s op)
         cases op <;> simp only [stepLocalStorage] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLocalStorage])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runLocalStorage]
       | cons op t ih =>
         simp only [runLocalStorage] at *
         have h1 := ih (stepLocalStorage s op)
         cases op <;> simp only [stepLocalStorage] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLocalStorage])
  · (simp_all [initLocalStorage, stepLocalStorage, runLocalStorage, ValidLocalStorage, localStorageWitnessOps]; done)
  · (simp_all [initLocalStorage, stepLocalStorage, runLocalStorage, ValidLocalStorage, localStorageWitnessOps]; done)
  · (simp_all [initLocalStorage, stepLocalStorage, runLocalStorage, ValidLocalStorage, localStorageWitnessOps]; done)
  · (simp_all [initLocalStorage, stepLocalStorage, runLocalStorage, ValidLocalStorage, localStorageWitnessOps]; done)
  · (simp_all [initLocalStorage, stepLocalStorage, runLocalStorage, ValidLocalStorage, localStorageWitnessOps]; done)
  · (simp_all [initLocalStorage, stepLocalStorage, runLocalStorage, ValidLocalStorage, localStorageWitnessOps]; done)
  · (simp_all [initLocalStorage, stepLocalStorage, runLocalStorage, ValidLocalStorage, localStorageWitnessOps]; done)
  · (simp_all [initLocalStorage, stepLocalStorage, runLocalStorage, ValidLocalStorage, localStorageWitnessOps]; done)
  · (simp_all [initLocalStorage, stepLocalStorage, runLocalStorage, ValidLocalStorage, localStorageWitnessOps]; done)
  · grind [ValidLocalStorage, stepLocalStorage]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLocalStorage]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLocalStorage]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLocalStorage]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLocalStorage]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLocalStorage]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLocalStorage]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLocalStorage]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLocalStorage]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLocalStorage]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLocalStorage]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLocalStorage]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLocalStorage]) <;> (repeat' split) <;> first | rfl | grind []))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
