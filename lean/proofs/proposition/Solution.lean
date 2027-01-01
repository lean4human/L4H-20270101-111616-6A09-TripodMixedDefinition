import Target
import Tripod.Stability

theorem wishpool_solution : wishpool_target_prop := by
  intro a b c _ha _hb _hc n cutoff hn
  exact solution_generic 2 1 2 (by omega) (by omega) (by omega) a b c n cutoff hn
