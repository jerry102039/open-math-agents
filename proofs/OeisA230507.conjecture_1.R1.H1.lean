import OMAReductions.R_OeisA230507_conjecture_1_R1

/-!
Reproof of the finite range `3 ≤ n ≤ 200` of A230507 (conjecture (i)). The merged proof ran
`interval_cases n` and ten `norm_num` primality certificates for every one of the 198 values of `n`,
i.e. 1980 primality proofs. Only 20 values of `m` actually occur in the witnesses below, so the 39
numbers `2m + 1` and `2m^3 + 1` that have to be prime are listed once in `PS` and certified once in
`psPrime`; the table `W` holds one witness `(x, y)` per offset `i` (so `n = i + 3`), and one kernel
computation checks all 198 witnesses against `PS`.
-/

open OeisA230507

/-- The numbers `2m + 1` and `2m^3 + 1` that the witnesses below need, in increasing order. -/
abbrev PS : List ℕ := [3,5,11,13,17,19,23,41,43,53,59,61,71,89,173,191,193,199,223,241,251,269,433,1459,2663,16001,18523,35153,48779,54001,85751,170369,1272113,1714751,1769473,1940599,2735263,3456001,4812209]

/-- Every element of `PS` is prime: one `norm_num` certificate per distinct number. -/
theorem psPrime : ∀ p ∈ PS, p.Prime := by
  intro p hp
  simp only [PS, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals norm_num

/-- `x, y` lie in the two summation ranges of `a n`, and the six numbers `2m + 1`, `2m^3 + 1` for
`m` in `{x, y, n - x - y}` are members of `PS`. -/
abbrev ok (n x y : ℕ) : Prop :=
  1 ≤ x ∧ x ≤ n / 3 ∧ x ≤ y ∧ y ≤ (n - x) / 2 ∧
    (2 * x + 1) ∈ PS ∧ (2 * x ^ 3 + 1) ∈ PS ∧ (2 * y + 1) ∈ PS ∧ (2 * y ^ 3 + 1) ∈ PS ∧
    (2 * (n - x - y) + 1) ∈ PS ∧ (2 * (n - x - y) ^ 3 + 1) ∈ PS

/-- An admissible witness makes the double sum counting the representations positive. -/
lemma key (n x y : ℕ) (h : ok n x y) : 0 < a n := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  unfold a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨x, Finset.mem_Icc.2 ⟨h1, h2⟩, ?_⟩
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨y, Finset.mem_Icc.2 ⟨h3, h4⟩, ?_⟩
  dsimp only
  rw [if_pos ⟨psPrime _ h5, psPrime _ h6, psPrime _ h7, psPrime _ h8, psPrime _ h9, psPrime _ h10⟩]
  norm_num

/-- `W.getD i (0, 0)` is a witness for `n = i + 3`, for every `i < 198`. -/
abbrev W : List (ℕ × ℕ) := [(1,1),(1,1),(1,2),(2,2),(1,1),(1,2),(2,2),(2,2),(1,5),(2,5),(1,6),(2,6),(5,5),(5,5),(5,6),(6,6),(1,9),(2,9),(6,6),(2,9),(5,9),(6,9),(5,9),(6,9),(9,9),(6,11),(9,9),(1,9),(9,11),(1,11),(11,11),(5,9),(6,9),(5,11),(6,11),(9,9),(9,9),(9,11),(1,20),(2,20),(1,21),(2,21),(5,20),(6,20),(5,21),(6,21),(9,20),(9,20),(11,20),(11,20),(11,21),(2,26),(9,20),(9,21),(5,26),(6,26),(1,29),(20,20),(20,20),(20,21),(21,21),(6,29),(5,30),(20,20),(20,21),(21,21),(11,29),(20,21),(21,21),(20,26),(21,26),(9,30),(20,26),(21,26),(21,26),(26,26),(21,29),(20,30),(26,26),(26,26),(9,30),(26,29),(26,29),(26,30),(29,29),(29,29),(29,30),(30,30),(21,35),(1,5),(29,29),(29,30),(30,30),(26,35),(9,44),(1,11),(29,35),(30,35),(6,9),(29,29),(29,30),(30,30),(35,35),(9,11),(1,20),(20,44),(21,44),(6,9),(5,20),(5,21),(1,26),(26,44),(9,20),(1,29),(29,44),(30,44),(2,21),(5,29),(5,30),(1,35),(35,44),(9,29),(9,30),(5,35),(6,35),(21,21),(5,29),(9,35),(1,44),(44,44),(21,26),(9,30),(5,44),(6,44),(21,30),(26,26),(9,44),(1,44),(11,44),(21,35),(21,26),(29,29),(29,30),(30,30),(26,35),(9,44),(9,44),(20,44),(21,44),(21,35),(29,29),(29,30),(30,30),(26,44),(26,35),(29,30),(29,44),(30,44),(21,44),(21,30),(20,44),(21,44),(35,44),(26,44),(21,35),(29,44),(30,44),(30,44),(30,30),(29,44),(1,86),(2,86),(35,44),(21,44),(5,86),(6,86),(29,30),(30,30),(9,86),(1,86),(11,86),(2,86),(30,44),(5,86),(6,86),(6,86),(11,44),(9,86),(1,95),(20,86),(21,86),(2,96),(5,95),(6,95),(5,96),(26,86),(9,95),(9,95)]

set_option maxRecDepth 100000 in
theorem okW : ∀ i < 198, ok (i + 3) (W.getD i (0, 0)).1 (W.getD i (0, 0)).2 := by decide

theorem OMA.solution : OMA.R_OeisA230507_conjecture_1_R1.H1 := by
  intro n h2 hn
  have hlt : n - 3 < 198 := by omega
  have h := okW (n - 3) hlt
  rw [Nat.sub_add_cancel (by omega : 3 ≤ n)] at h
  exact key n _ _ h
