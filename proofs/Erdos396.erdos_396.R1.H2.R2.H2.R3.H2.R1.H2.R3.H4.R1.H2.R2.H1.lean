import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R3_H4_R1_H2_R2
import Mathlib

-- Transplanted from the merged proof of the same statement in proofs/Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R2.H3.R1.H1.lean
-- Step Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R2.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R2.H3.R1
-- Credit: @weed1231
-- Nat.factorization_def.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R3_H4_R1_H2_R2.H1 := by
  intro p m hp
  exact (Nat.factorization_def m hp).symm
