/-
  AutoPrize (autoprize.org), problem linux-kvm-virt-ioeventfd-datamatch-bus-fsm
  Accepted 2026-12-31, proof id 59658, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem removeEntry_len_le (e : IoeventEntry) (l : List IoeventEntry) : (removeEntry e l).length ≤ l.length := by
  induction l <;> first | grind [removeEntry] | grind (splits := 20) [removeEntry, Option.isSome]
theorem removeEntry_sub (e : IoeventEntry) (l : List IoeventEntry) (x : IoeventEntry) (h : x ∈ removeEntry e l) : x ∈ l := by
  induction l <;> first | grind [removeEntry] | grind (splits := 20) [removeEntry, Option.isSome]
theorem NoCollision_removeEntry_p (e : IoeventEntry) (l : List IoeventEntry) (h : NoCollision l) : NoCollision (removeEntry e l) := by
  induction l <;> first | grind [removeEntry, NoCollision, removeEntry_sub] | grind (splits := 20) [removeEntry, NoCollision, removeEntry_sub, Option.isSome]
theorem containsEntry_iff (k : IoeventEntry) (l : List IoeventEntry) : containsEntry k l = true ↔ k ∈ l := by
  induction l <;> first | grind [containsEntry] | grind (splits := 20) [containsEntry, Option.isSome]
theorem hasCollision_gx (e : IoeventEntry) (l : List IoeventEntry) : hasCollision e l = true ↔ ∃ x ∈ l, (entriesCollide e x) := by
  induction l <;> first | grind [hasCollision] | grind (splits := 20) [hasCollision, Option.isSome]
theorem containsEntry_gx (e : IoeventEntry) (l : List IoeventEntry) : containsEntry e l = true ↔ ∃ x ∈ l, ((x == e)) := by
  induction l <;> first | grind [containsEntry] | grind (splits := 20) [containsEntry, Option.isSome]
theorem removeEntry_gm (e : IoeventEntry) (l : List IoeventEntry) (x : IoeventEntry) (h : x ∈ removeEntry e l) : x ∈ l := by
  induction l <;> first | grind [removeEntry] | grind (splits := 20) [removeEntry, Option.isSome]
theorem removeEntry_gk (e : IoeventEntry) (l : List IoeventEntry) (x : IoeventEntry) (h : x ∈ l) (hc : ¬(x == e)) : x ∈ removeEntry e l := by
  induction l <;> first | grind [removeEntry] | grind (splits := 20) [removeEntry, Option.isSome]
theorem hasCollision_app_or (e : IoeventEntry) (l m : List IoeventEntry) : hasCollision e (l ++ m) = (hasCollision e l || hasCollision e m) := by
  induction l <;> first | grind [hasCollision] | grind (splits := 20) [hasCollision, Option.isSome]
theorem countMatches_app_add (addr len val : Nat) (l m : List IoeventEntry) : countMatches addr len val (l ++ m) = countMatches addr len val l + countMatches addr len val m := by
  induction l <;> first | grind [countMatches] | grind (splits := 20) [countMatches, Option.isSome]
theorem containsEntry_app_or (e : IoeventEntry) (l m : List IoeventEntry) : containsEntry e (l ++ m) = (containsEntry e l || containsEntry e m) := by
  induction l <;> first | grind [containsEntry] | grind (splits := 20) [containsEntry, Option.isSome]
theorem hc (e x : IoeventEntry) (l : List IoeventEntry) (h : x ∈ l) (h2 : entriesCollide e x = true) : hasCollision e l = true := by
  induction l <;> grind [hasCollision]
theorem rl (e : IoeventEntry) (l : List IoeventEntry) (h : containsEntry e l = true) : (removeEntry e l).length + 1 = l.length := by
  induction l <;> grind [containsEntry, removeEntry]
theorem mc (a n v : Nat) (e x : IoeventEntry) (h : matchesWrite a n v e = true) (h2 : matchesWrite a n v x = true) : entriesCollide e x = true := by
  rcases e with ⟨ea, el, ed⟩; rcases x with ⟨xa, xl, xd⟩
  cases ed <;> cases xd <;> simp_all [matchesWrite, entriesCollide]
theorem cz (a n v : Nat) (l : List IoeventEntry) (h : ∀ x ∈ l, matchesWrite a n v x = false) : countMatches a n v l = 0 := by
  induction l <;> simp_all [countMatches]
theorem c1 (a n v : Nat) (l : List IoeventEntry) (h : NoCollision l) : countMatches a n v l ≤ 1 := by
  induction l with
  | nil => simp [countMatches]
  | cons e t ih =>
    simp only [countMatches]; split
    · rename_i c
      rw [cz a n v t (fun x hx => by
        cases q : matchesWrite a n v x with
        | false => rfl
        | true => have := h.1 x hx; rw [mc a n v e x c q] at this; exact this)]
      exact Nat.le_refl _
    · have := ih h.2; omega
--nohint mc
--nohint cz
--nohint c1

theorem step_ok (s : IoeventState) (op : IoeventOp) (h : ValidIoevent s) : ValidIoevent (stepIoevent s op) := by
  simp only [ValidIoevent] at h
  cases op <;> (try simp only [stepIoevent]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidIoevent]); (repeat' apply And.intro) <;> first | omega | grind [ValidIoevent, entriesCollide, hasCollision, NoCollision, matchesWrite, countMatches, containsEntry, removeEntry, removeEntry_len_le, removeEntry_sub, NoCollision_removeEntry_p, containsEntry_iff, hasCollision_gx, containsEntry_gx, removeEntry_gm, removeEntry_gk, hasCollision_app_or, countMatches_app_add, containsEntry_app_or, hc, rl] | grind (splits := 20) [ValidIoevent, Option.isSome, entriesCollide, hasCollision, NoCollision, matchesWrite, countMatches, containsEntry, removeEntry, removeEntry_len_le, removeEntry_sub, NoCollision_removeEntry_p, containsEntry_iff, hasCollision_gx, containsEntry_gx, removeEntry_gm, removeEntry_gk, hasCollision_app_or, countMatches_app_add, containsEntry_app_or, hc, rl] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidIoevent, entriesCollide, hasCollision, NoCollision, matchesWrite, countMatches, containsEntry, removeEntry, removeEntry_len_le, removeEntry_sub, NoCollision_removeEntry_p, containsEntry_iff, hasCollision_gx, containsEntry_gx, removeEntry_gm, removeEntry_gk, hasCollision_app_or, countMatches_app_add, containsEntry_app_or, hc, rl]) | ((skip) <;> grind [ValidIoevent, Option.isSome, entriesCollide, hasCollision, NoCollision, matchesWrite, countMatches, containsEntry, removeEntry, removeEntry_len_le, removeEntry_sub, NoCollision_removeEntry_p, containsEntry_iff, hasCollision_gx, containsEntry_gx, removeEntry_gm, removeEntry_gk, hasCollision_app_or, countMatches_app_add, containsEntry_app_or, hc, rl]) | (simp_all [Option.isSome]; grind [entriesCollide, hasCollision, NoCollision, matchesWrite, countMatches, containsEntry, removeEntry, removeEntry_len_le, removeEntry_sub, NoCollision_removeEntry_p, containsEntry_iff, hasCollision_gx, containsEntry_gx, removeEntry_gm, removeEntry_gk, hasCollision_app_or, countMatches_app_add, containsEntry_app_or, hc, rl]) | grind (splits := 25) (ematch := 10) [ValidIoevent, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, entriesCollide, hasCollision, NoCollision, matchesWrite, countMatches, containsEntry, removeEntry, removeEntry_len_le, removeEntry_sub, NoCollision_removeEntry_p, containsEntry_iff, hasCollision_gx, containsEntry_gx, removeEntry_gm, removeEntry_gk, hasCollision_app_or, countMatches_app_add, containsEntry_app_or, hc, rl]))
theorem run_ok (ops : List IoeventOp) : ∀ s, ValidIoevent s → ValidIoevent (runIoevent s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (maxEntries : Nat) : ValidIoevent (initIoevent maxEntries) := by
  first | (simp [ValidIoevent, initIoevent, entriesCollide, hasCollision, NoCollision, matchesWrite, countMatches, containsEntry, removeEntry, removeEntry_len_le, removeEntry_sub, NoCollision_removeEntry_p, containsEntry_iff, hasCollision_gx, containsEntry_gx, removeEntry_gm, removeEntry_gk, hasCollision_app_or, countMatches_app_add, containsEntry_app_or, hc, rl]; done) | grind [ValidIoevent, initIoevent, entriesCollide, hasCollision, NoCollision, matchesWrite, countMatches, containsEntry, removeEntry, removeEntry_len_le, removeEntry_sub, NoCollision_removeEntry_p, containsEntry_iff, hasCollision_gx, containsEntry_gx, removeEntry_gm, removeEntry_gk, hasCollision_app_or, countMatches_app_add, containsEntry_app_or, hc, rl] | (simp [ValidIoevent, initIoevent, entriesCollide, hasCollision, NoCollision, matchesWrite, countMatches, containsEntry, removeEntry, removeEntry_len_le, removeEntry_sub, NoCollision_removeEntry_p, containsEntry_iff, hasCollision_gx, containsEntry_gx, removeEntry_gm, removeEntry_gk, hasCollision_app_or, countMatches_app_add, containsEntry_app_or, hc, rl]; omega)
theorem reach_ok (maxEntries : Nat) (ops : List IoeventOp) : ValidIoevent (runIoevent (initIoevent maxEntries) ops) := run_ok ops _ (init_ok maxEntries)
grind_pattern reach_ok => runIoevent (initIoevent maxEntries) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidIoevent, initIoevent, entriesCollide, hasCollision, NoCollision, matchesWrite, countMatches, containsEntry, removeEntry, removeEntry_len_le, removeEntry_sub, NoCollision_removeEntry_p, containsEntry_iff, hasCollision_gx, containsEntry_gx, removeEntry_gm, removeEntry_gk, hasCollision_app_or, countMatches_app_add, containsEntry_app_or, hc, rl]; done) | grind [ValidIoevent, initIoevent, entriesCollide, hasCollision, NoCollision, matchesWrite, countMatches, containsEntry, removeEntry, removeEntry_len_le, removeEntry_sub, NoCollision_removeEntry_p, containsEntry_iff, hasCollision_gx, containsEntry_gx, removeEntry_gm, removeEntry_gk, hasCollision_app_or, countMatches_app_add, containsEntry_app_or, hc, rl] | (simp [ValidIoevent, initIoevent, entriesCollide, hasCollision, NoCollision, matchesWrite, countMatches, containsEntry, removeEntry, removeEntry_len_le, removeEntry_sub, NoCollision_removeEntry_p, containsEntry_iff, hasCollision_gx, containsEntry_gx, removeEntry_gm, removeEntry_gk, hasCollision_app_or, countMatches_app_add, containsEntry_app_or, hc, rl]; omega))
  · rename_i h
    exact c1 _ _ _ _ h.1
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIoevent]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [entriesCollide, hasCollision, NoCollision, matchesWrite, countMatches, containsEntry, removeEntry, removeEntry_len_le, removeEntry_sub, NoCollision_removeEntry_p, containsEntry_iff, hasCollision_gx, containsEntry_gx, removeEntry_gm, removeEntry_gk, hasCollision_app_or, countMatches_app_add, containsEntry_app_or, hc, rl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIoevent]) <;> (repeat' split) <;> first | rfl | grind [entriesCollide, hasCollision, NoCollision, matchesWrite, countMatches, containsEntry, removeEntry, removeEntry_len_le, removeEntry_sub, NoCollision_removeEntry_p, containsEntry_iff, hasCollision_gx, containsEntry_gx, removeEntry_gm, removeEntry_gk, hasCollision_app_or, countMatches_app_add, containsEntry_app_or, hc, rl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIoevent]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [entriesCollide, hasCollision, NoCollision, matchesWrite, countMatches, containsEntry, removeEntry, removeEntry_len_le, removeEntry_sub, NoCollision_removeEntry_p, containsEntry_iff, hasCollision_gx, containsEntry_gx, removeEntry_gm, removeEntry_gk, hasCollision_app_or, countMatches_app_add, containsEntry_app_or, hc, rl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIoevent]) <;> (repeat' split) <;> first | rfl | grind [entriesCollide, hasCollision, NoCollision, matchesWrite, countMatches, containsEntry, removeEntry, removeEntry_len_le, removeEntry_sub, NoCollision_removeEntry_p, containsEntry_iff, hasCollision_gx, containsEntry_gx, removeEntry_gm, removeEntry_gk, hasCollision_app_or, countMatches_app_add, containsEntry_app_or, hc, rl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIoevent]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [entriesCollide, hasCollision, NoCollision, matchesWrite, countMatches, containsEntry, removeEntry, removeEntry_len_le, removeEntry_sub, NoCollision_removeEntry_p, containsEntry_iff, hasCollision_gx, containsEntry_gx, removeEntry_gm, removeEntry_gk, hasCollision_app_or, countMatches_app_add, containsEntry_app_or, hc, rl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIoevent]) <;> (repeat' split) <;> first | rfl | grind [entriesCollide, hasCollision, NoCollision, matchesWrite, countMatches, containsEntry, removeEntry, removeEntry_len_le, removeEntry_sub, NoCollision_removeEntry_p, containsEntry_iff, hasCollision_gx, containsEntry_gx, removeEntry_gm, removeEntry_gk, hasCollision_app_or, countMatches_app_add, containsEntry_app_or, hc, rl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIoevent]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [entriesCollide, hasCollision, NoCollision, matchesWrite, countMatches, containsEntry, removeEntry, removeEntry_len_le, removeEntry_sub, NoCollision_removeEntry_p, containsEntry_iff, hasCollision_gx, containsEntry_gx, removeEntry_gm, removeEntry_gk, hasCollision_app_or, countMatches_app_add, containsEntry_app_or, hc, rl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIoevent]) <;> (repeat' split) <;> first | rfl | grind [entriesCollide, hasCollision, NoCollision, matchesWrite, countMatches, containsEntry, removeEntry, removeEntry_len_le, removeEntry_sub, NoCollision_removeEntry_p, containsEntry_iff, hasCollision_gx, containsEntry_gx, removeEntry_gm, removeEntry_gk, hasCollision_app_or, countMatches_app_add, containsEntry_app_or, hc, rl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIoevent]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [entriesCollide, hasCollision, NoCollision, matchesWrite, countMatches, containsEntry, removeEntry, removeEntry_len_le, removeEntry_sub, NoCollision_removeEntry_p, containsEntry_iff, hasCollision_gx, containsEntry_gx, removeEntry_gm, removeEntry_gk, hasCollision_app_or, countMatches_app_add, containsEntry_app_or, hc, rl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIoevent]) <;> (repeat' split) <;> first | rfl | grind [entriesCollide, hasCollision, NoCollision, matchesWrite, countMatches, containsEntry, removeEntry, removeEntry_len_le, removeEntry_sub, NoCollision_removeEntry_p, containsEntry_iff, hasCollision_gx, containsEntry_gx, removeEntry_gm, removeEntry_gk, hasCollision_app_or, countMatches_app_add, containsEntry_app_or, hc, rl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIoevent]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [entriesCollide, hasCollision, NoCollision, matchesWrite, countMatches, containsEntry, removeEntry, removeEntry_len_le, removeEntry_sub, NoCollision_removeEntry_p, containsEntry_iff, hasCollision_gx, containsEntry_gx, removeEntry_gm, removeEntry_gk, hasCollision_app_or, countMatches_app_add, containsEntry_app_or, hc, rl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIoevent]) <;> (repeat' split) <;> first | rfl | grind [entriesCollide, hasCollision, NoCollision, matchesWrite, countMatches, containsEntry, removeEntry, removeEntry_len_le, removeEntry_sub, NoCollision_removeEntry_p, containsEntry_iff, hasCollision_gx, containsEntry_gx, removeEntry_gm, removeEntry_gk, hasCollision_app_or, countMatches_app_add, containsEntry_app_or, hc, rl]))
  · grind [ValidIoevent, stepIoevent, entriesCollide, hasCollision, NoCollision, matchesWrite, countMatches, containsEntry, removeEntry, removeEntry_len_le, removeEntry_sub, NoCollision_removeEntry_p, containsEntry_iff, hasCollision_gx, containsEntry_gx, removeEntry_gm, removeEntry_gk, hasCollision_app_or, countMatches_app_add, containsEntry_app_or, hc, rl]
  · grind [ValidIoevent, stepIoevent, entriesCollide, hasCollision, NoCollision, matchesWrite, countMatches, containsEntry, removeEntry, removeEntry_len_le, removeEntry_sub, NoCollision_removeEntry_p, containsEntry_iff, hasCollision_gx, containsEntry_gx, removeEntry_gm, removeEntry_gk, hasCollision_app_or, countMatches_app_add, containsEntry_app_or, hc, rl]
  · grind [ValidIoevent, stepIoevent, entriesCollide, hasCollision, NoCollision, matchesWrite, countMatches, containsEntry, removeEntry, removeEntry_len_le, removeEntry_sub, NoCollision_removeEntry_p, containsEntry_iff, hasCollision_gx, containsEntry_gx, removeEntry_gm, removeEntry_gk, hasCollision_app_or, countMatches_app_add, containsEntry_app_or, hc, rl]
  · grind [ValidIoevent, stepIoevent, entriesCollide, hasCollision, NoCollision, matchesWrite, countMatches, containsEntry, removeEntry, removeEntry_len_le, removeEntry_sub, NoCollision_removeEntry_p, containsEntry_iff, hasCollision_gx, containsEntry_gx, removeEntry_gm, removeEntry_gk, hasCollision_app_or, countMatches_app_add, containsEntry_app_or, hc, rl]
  · grind [ValidIoevent, stepIoevent, entriesCollide, hasCollision, NoCollision, matchesWrite, countMatches, containsEntry, removeEntry, removeEntry_len_le, removeEntry_sub, NoCollision_removeEntry_p, containsEntry_iff, hasCollision_gx, containsEntry_gx, removeEntry_gm, removeEntry_gk, hasCollision_app_or, countMatches_app_add, containsEntry_app_or, hc, rl]
  · grind [ValidIoevent, stepIoevent, entriesCollide, hasCollision, NoCollision, matchesWrite, countMatches, containsEntry, removeEntry, removeEntry_len_le, removeEntry_sub, NoCollision_removeEntry_p, containsEntry_iff, hasCollision_gx, containsEntry_gx, removeEntry_gm, removeEntry_gk, hasCollision_app_or, countMatches_app_add, containsEntry_app_or, hc, rl]
  · rfl
  · rfl
  · rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
