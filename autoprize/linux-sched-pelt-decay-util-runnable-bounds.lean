/-
  AutoPrize (autoprize.org), problem linux-sched-pelt-decay-util-runnable-bounds
  Accepted 2026-12-31, proof id 60804, first solver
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
theorem dm (a b : Nat) (h : a ≤ b) : decay1 a ≤ decay1 b := by simp only [decay1, decayNum, decayDen]; omega
theorem dl (a : Nat) : decay1 a ≤ a := by simp only [decay1, decayNum, decayDen]; omega
theorem df (a : Nat) (h : a ≤ 47738) : decay1 a + 1024 ≤ 47738 ∧ a ≤ decay1 a + 1024 := by simp only [decay1, decayNum, decayDen]; omega
theorem rm (k a b : Nat) (h : a ≤ b) : decayRem a k ≤ decayRem b k := by
  induction k generalizing a b with
  | zero => exact h
  | succ k ih => exact ih _ _ (dm a b h)
theorem rl (k a : Nat) : decayRem a k ≤ a := by
  induction k generalizing a with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans (ih _) (dl a)
theorem lm (a b p : Nat) (h : a ≤ b) : decayLoad a p ≤ decayLoad b p := rm _ _ _ (Nat.div_le_div_right h)
theorem ll (a p : Nat) : decayLoad a p ≤ a := Nat.le_trans (rl _ _) (Nat.div_le_self _ _)
theorem am (a b : Nat) (h : a ≤ b) : avgFromSum a ≤ avgFromSum b := Nat.div_le_div_right (Nat.mul_le_mul_right _ h)
theorem ax (a : Nat) (h : a ≤ 47738) : avgFromSum a ≤ 1024 := by simp only [avgFromSum, schedCapacityScale, loadAvgMax]; omega
theorem sp (st : EntityRunState) (c u r : Nat) (hc : c ≤ 1024) (h : u ≤ r) (m : r ≤ 47738) : (stepOnePeriod st c u r).1 ≤ (stepOnePeriod st c u r).2 ∧ (stepOnePeriod st c u r).2 ≤ 47738 := by
  have := dm u r h; have := df r m; have := dl r
  cases st <;> simp only [stepOnePeriod, schedCapacityScale] <;> omega
theorem ac (st : EntityRunState) (c n u r : Nat) (hc : c ≤ 1024) (h : u ≤ r) (m : r ≤ 47738) : (accumPeriods st c n u r).1 ≤ (accumPeriods st c n u r).2 ∧ (accumPeriods st c n u r).2 ≤ 47738 := by
  induction n generalizing u r with
  | zero => exact ⟨h, m⟩
  | succ n ih => have q := sp st c u r hc h m; exact ih _ _ q.1 q.2
theorem ag (n u r : Nat) (h : u ≤ 47738) (m : r ≤ 47738) : u ≤ (accumPeriods .running 1024 n u r).1 ∧ r ≤ (accumPeriods .running 1024 n u r).2 := by
  induction n generalizing u r with
  | zero => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ n ih => have a := df u h; have b := df r m; have q := ih _ _ a.1 b.1; exact ⟨Nat.le_trans a.2 q.1, Nat.le_trans b.2 q.2⟩
theorem ao (st : EntityRunState) (c n u r u' r' : Nat) (h : u ≤ u') (m : r ≤ r') : (accumPeriods st c n u r).1 ≤ (accumPeriods st c n u' r').1 ∧ (accumPeriods st c n u r).2 ≤ (accumPeriods st c n u' r').2 := by
  induction n generalizing u r u' r' with
  | zero => exact ⟨h, m⟩
  | succ n ih => have a := dm _ _ h; have b := dm _ _ m
                 refine ih _ _ _ _ ?_ ?_ <;> cases st <;> simp only [stepOnePeriod] <;> omega
def A (st : EntityRunState) (c n u r : Nat) : Nat × Nat := match st with
  | .sleeping => (decayLoad u n, decayLoad r n)
  | st => accumPeriods st c n u r
theorem av (s : PeltState) (n : Nat) : (stepPelt s (.advancePeriods n)).utilSum = (A s.runState s.cpuCap n s.utilSum s.runnableSum).1 ∧ (stepPelt s (.advancePeriods n)).runnableSum = (A s.runState s.cpuCap n s.utilSum s.runnableSum).2 ∧
    (stepPelt s (.advancePeriods n)).utilAvg = avgFromSum (A s.runState s.cpuCap n s.utilSum s.runnableSum).1 ∧ (stepPelt s (.advancePeriods n)).runnableAvg = avgFromSum (A s.runState s.cpuCap n s.utilSum s.runnableSum).2 ∧ (stepPelt s (.advancePeriods n)).cpuCap = s.cpuCap := by
  obtain ⟨rs, _, _, _, _, _, _, _, _, _⟩ := s; cases rs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem ap (st : EntityRunState) (c n u r : Nat) (hc : c ≤ 1024) (h : u ≤ r) (m : r ≤ 47738) : (A st c n u r).1 ≤ (A st c n u r).2 ∧ (A st c n u r).2 ≤ 47738 := by
  cases st
  all_goals first | exact ac _ c n u r hc h m | exact ⟨lm _ _ _ h, Nat.le_trans (ll _ _) m⟩
theorem step_ok (s : PeltState) (o : PeltOp) (h : ValidPelt s) : ValidPelt (stepPelt s o) := by
  have h0 := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases o with
  | setRunning => exact h0
  | setRunnable => exact h0
  | setSleeping => exact h0
  | setCpuCap c =>
    simp only [stepPelt]; split
    · exact h0
    · rename_i z; exact ⟨Nat.le_of_not_lt z, h2, h3, h4, h5, h6, h7⟩
  | advancePeriods n =>
    obtain ⟨a, b, c, d, e⟩ := av s n; have q := ap s.runState s.cpuCap n _ _ h1 h2 h3
    unfold ValidPelt; rw [a, b, c, d, e]; exact ⟨h1, q.1, q.2, rfl, rfl, am _ _ q.1, ax _ q.2⟩
theorem sl (s : PeltState) (n : Nat) (h : ValidPelt s) (z : s.runState = .sleeping) : (stepPelt s (.advancePeriods n)).utilSum ≤ s.utilSum ∧ (stepPelt s (.advancePeriods n)).runnableSum ≤ s.runnableSum ∧ (stepPelt s (.advancePeriods n)).utilAvg ≤ s.utilAvg ∧ (stepPelt s (.advancePeriods n)).runnableAvg ≤ s.runnableAvg := by
  obtain ⟨a, b, c, d, e⟩ := av s n; rw [a, b, c, d, z, h.2.2.2.1, h.2.2.2.2.1]
  exact ⟨ll _ _, ll _ _, am _ _ (ll _ _), am _ _ (ll _ _)⟩
theorem ru (s : PeltState) (n : Nat) (h : ValidPelt s) (z : s.runState = .running) (y : s.cpuCap = schedCapacityScale) : s.utilSum ≤ (stepPelt s (.advancePeriods n)).utilSum ∧ (stepPelt s (.advancePeriods n)).utilSum ≤ loadAvgMax ∧ s.runnableSum ≤ (stepPelt s (.advancePeriods n)).runnableSum ∧ (stepPelt s (.advancePeriods n)).runnableSum ≤ loadAvgMax := by
  obtain ⟨a, b, c, d, e⟩ := av s n; have q := ap s.runState s.cpuCap n _ _ h.1 h.2.1 h.2.2.1
  have g := ag n s.utilSum s.runnableSum (Nat.le_trans h.2.1 h.2.2.1) h.2.2.1
  rw [a, b]; rw [z, y] at q ⊢; exact ⟨g.1, Nat.le_trans q.1 q.2, g.2, q.2⟩
theorem mo (s t : PeltState) (n : Nat) (z : s.runState = t.runState) (y : s.cpuCap = t.cpuCap) (u : s.utilSum ≤ t.utilSum) (r : s.runnableSum ≤ t.runnableSum) : (stepPelt s (.advancePeriods n)).utilSum ≤ (stepPelt t (.advancePeriods n)).utilSum ∧ (stepPelt s (.advancePeriods n)).runnableSum ≤ (stepPelt t (.advancePeriods n)).runnableSum := by
  obtain ⟨a, b, _⟩ := av s n; obtain ⟨c, d, _⟩ := av t n; rw [a, b, c, d, z, y]
  cases t.runState
  all_goals first | exact ao _ _ _ _ _ _ _ u r | exact ⟨lm _ _ _ u, lm _ _ _ r⟩
--nohint dm
--nohint dl
--nohint df
--nohint rm
--nohint rl
--nohint lm
--nohint ll
--nohint am
--nohint ax
--nohint sp
--nohint ac
--nohint ag
--nohint ao
--nohint A
--nohint av
--nohint ap
--nohint sl
--nohint ru
--nohint mo



theorem run_ok (ops : List PeltOp) : ∀ s, ValidPelt s → ValidPelt (runPelt s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidPelt (initPelt ) := by
  first | (simp [ValidPelt, initPelt, schedCapacityScale, loadAvgPeriod, decayNum, decayDen, loadAvgMax, decay1, decayRem, decayLoad, avgFromSum, stepOnePeriod, accumPeriods]; done) | grind [ValidPelt, initPelt, schedCapacityScale, loadAvgPeriod, decayNum, decayDen, loadAvgMax, decay1, decayRem, decayLoad, avgFromSum, stepOnePeriod, accumPeriods] | (simp [ValidPelt, initPelt, schedCapacityScale, loadAvgPeriod, decayNum, decayDen, loadAvgMax, decay1, decayRem, decayLoad, avgFromSum, stepOnePeriod, accumPeriods]; omega)
theorem reach_ok  (ops : List PeltOp) : ValidPelt (runPelt (initPelt ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runPelt (initPelt ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPelt, initPelt, schedCapacityScale, loadAvgPeriod, decayNum, decayDen, loadAvgMax, decay1, decayRem, decayLoad, avgFromSum, stepOnePeriod, accumPeriods]; done) | grind [ValidPelt, initPelt, schedCapacityScale, loadAvgPeriod, decayNum, decayDen, loadAvgMax, decay1, decayRem, decayLoad, avgFromSum, stepOnePeriod, accumPeriods] | (simp [ValidPelt, initPelt, schedCapacityScale, loadAvgPeriod, decayNum, decayDen, loadAvgMax, decay1, decayRem, decayLoad, avgFromSum, stepOnePeriod, accumPeriods]; omega))
  · rfl
  · (simp_all [schedCapacityScale, loadAvgPeriod, decayNum, decayDen, loadAvgMax, decay1, decayRem, decayLoad, avgFromSum, initPelt, stepOnePeriod, accumPeriods, stepPelt, runPelt, ValidPelt, peltWitnessTrace]; done)
  · exact lm _ _ _ (by assumption)
  · grind [ValidPelt, stepPelt, schedCapacityScale, loadAvgPeriod, decayNum, decayDen, loadAvgMax, decay1, decayRem, decayLoad, avgFromSum, stepOnePeriod, accumPeriods]
  · grind [ValidPelt, stepPelt, schedCapacityScale, loadAvgPeriod, decayNum, decayDen, loadAvgMax, decay1, decayRem, decayLoad, avgFromSum, stepOnePeriod, accumPeriods]
  · grind [ValidPelt, stepPelt, schedCapacityScale, loadAvgPeriod, decayNum, decayDen, loadAvgMax, decay1, decayRem, decayLoad, avgFromSum, stepOnePeriod, accumPeriods]
  · exact (sl _ _ (by assumption) (by assumption)).1
  · exact (sl _ _ (by assumption) (by assumption)).2.1
  · exact (sl _ _ (by assumption) (by assumption)).2.2.1
  · exact (sl _ _ (by assumption) (by assumption)).2.2.2
  · exact (ru _ _ (by assumption) (by assumption) (by assumption)).1
  · exact (ru _ _ (by assumption) (by assumption) (by assumption)).2.1
  · exact (ru _ _ (by assumption) (by assumption) (by assumption)).2.2.1
  · exact (ru _ _ (by assumption) (by assumption) (by assumption)).2.2.2
  · exact (mo _ _ _ (by assumption) (by assumption) (by assumption) (by assumption)).1
  · exact (mo _ _ _ (by assumption) (by assumption) (by assumption) (by assumption)).2
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPelt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [schedCapacityScale, loadAvgPeriod, decayNum, decayDen, loadAvgMax, decay1, decayRem, decayLoad, avgFromSum, stepOnePeriod, accumPeriods])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPelt]) <;> (repeat' split) <;> first | rfl | grind [schedCapacityScale, loadAvgPeriod, decayNum, decayDen, loadAvgMax, decay1, decayRem, decayLoad, avgFromSum, stepOnePeriod, accumPeriods]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPelt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [schedCapacityScale, loadAvgPeriod, decayNum, decayDen, loadAvgMax, decay1, decayRem, decayLoad, avgFromSum, stepOnePeriod, accumPeriods])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPelt]) <;> (repeat' split) <;> first | rfl | grind [schedCapacityScale, loadAvgPeriod, decayNum, decayDen, loadAvgMax, decay1, decayRem, decayLoad, avgFromSum, stepOnePeriod, accumPeriods]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPelt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [schedCapacityScale, loadAvgPeriod, decayNum, decayDen, loadAvgMax, decay1, decayRem, decayLoad, avgFromSum, stepOnePeriod, accumPeriods])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPelt]) <;> (repeat' split) <;> first | rfl | grind [schedCapacityScale, loadAvgPeriod, decayNum, decayDen, loadAvgMax, decay1, decayRem, decayLoad, avgFromSum, stepOnePeriod, accumPeriods]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
