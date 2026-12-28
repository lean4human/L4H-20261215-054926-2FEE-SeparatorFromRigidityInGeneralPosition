import Target
import SeparatorProof

theorem wishpool_solution : wishpool_target_prop := by
  intro d n _ hn G hc _ hr
  exact OrthoRep.separate (k := n-d-1) (by omega) (by omega) hc hr
