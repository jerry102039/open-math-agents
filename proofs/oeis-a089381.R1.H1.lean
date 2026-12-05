import OMAReductions.R_oeis_a089381_R1

/-!
Finite-range check for OEIS A089381 (H1 of reduction oeis-a089381.R1):
every k with 1 <= k <= 30 eventually cycles under
P(m) = m / 2 (m even), m + rev(m) (m odd), rev = base-10 reversal.
Direct iteration (independently recomputed in Python) shows each such k
enters a 2-cycle with entry index i <= 3 and maximum orbit value 242
(e.g. 1 <-> 2, 27 -> 99 <-> 198, 19 -> 110 <-> 55), so the bounded
statement with search bounds i < 7 and 1 <= p < 7 is decidable;
`decide +kernel` verifies it and OMA.solution unpacks the witnesses.
-/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma key_bounded :
    ∀ k ∈ Finset.Icc 1 30,
      ∃ i ∈ Finset.range 7, ∃ p ∈ Finset.Ico 1 7,
        OMA.S_oeis_a089381.P^[i + p] k = OMA.S_oeis_a089381.P^[i] k := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a089381_R1.H1 := by
  intro k h1 h30
  obtain ⟨i, _, p, hp, heq⟩ := key_bounded k (Finset.mem_Icc.mpr ⟨h1, h30⟩)
  have hp0 : 0 < p := by
    have := Finset.mem_Ico.mp hp
    omega
  exact ⟨i, p, hp0, heq⟩
