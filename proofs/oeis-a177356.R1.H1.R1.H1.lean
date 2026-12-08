import OMAReductions.R_oeis_a177356_R1_H1_R1
import Mathlib.Tactic

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem finite53 (n z0 : ℕ) (hn : 1 ≤ n) (hn53 : n ≤ 53)
    (hz : 1 ≤ z0) (hzn : z0 ≤ n) :
    ∃ m : ℕ, m ≤ 400 ∧ OMA.S_oeis_a177356.rumorSeq 2 n z0 m = 0 := by
  interval_cases n <;> interval_cases z0 <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a177356_R1_H1_R1.H1 := by
  intro n z0 hn hn54 hz hzn
  by_cases hn53 : n ≤ 53
  · obtain ⟨m, hm, hzero⟩ := finite53 n z0 hn hn53 hz hzn
    exact ⟨m, by omega, hzero⟩
  · have hnEq : n = 54 := by omega
    subst n
    interval_cases z0 <;> decide +kernel
