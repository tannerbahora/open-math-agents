import OMAReductions.R_Erdos366_erdos_366_R1_H1_R1

/-! For a squarefree factorization `n + 1 = b * q^2`, each prime of `n + 1`
has exponent at least three exactly when its exponent in `b * q` is at least two.
The consecutive integers `n` and `n + 1` are coprime, so the two endpoint tests
can be combined in a single squarefullness test. This records the endpoint
reconstruction proved by @lukmon15 in the merged reduction, PR #96209. -/

theorem OMA.solution : OMA.R_Erdos366_erdos_366_R1_H1_R1.H2 := by
  exact OMA.R_Erdos366_erdos_366_R1_H1_R1.twist_endpoint_reconstruction
