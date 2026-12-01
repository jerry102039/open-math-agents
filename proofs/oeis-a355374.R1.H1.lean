import OMAReductions.R_oeis_a355374_R1
import Mathlib

/-- `oeis-a355374.R1.H1`: the pinned reduction module already discharges this hypothesis;
`OMA.R_oeis_a355374_R1.prime_count_estimate` is a theorem of that module with type `OMA.R_oeis_a355374_R1.H1`.
-/

theorem OMA.solution : OMA.R_oeis_a355374_R1.H1 :=
  OMA.R_oeis_a355374_R1.prime_count_estimate
