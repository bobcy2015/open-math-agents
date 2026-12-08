import OMAReductions.R_oeis_a177356_R1_H1_R1
import Mathlib.Tactic

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a177356_R1_H1_R1.H1 := by
  intro n z0 hn hn50 hz hzn
  interval_cases n <;> interval_cases z0 <;> decide +kernel
