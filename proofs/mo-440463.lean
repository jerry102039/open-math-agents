import OMAStatements.S_mo_440463
import Mathlib


open OMA.S_mo_440463

/-- The period is exhibited by its two residues and by exhaustively excluding the smaller candidates. -/
theorem pis (m n : ℕ) (h0 : 0 < n) (h1 : Nat.fib n % m = 0) (h2 : Nat.fib (n + 1) % m = 1 % m)
    (hl : ∀ k < n, ¬(0 < k ∧ Nat.fib k % m = 0 ∧ Nat.fib (k + 1) % m = 1 % m)) : IsPisano m n :=
  ⟨⟨h0, h1, h2⟩, fun k hk => Nat.not_lt.mp fun h => hl k h hk⟩

/-- Equal partitions is already stated as a bounded `∀`, so a matching bounded check is enough. -/
theorem same (m m' n : ℕ)
    (h : ∀ i < n, ∀ j < n, (Nat.fib i % m = Nat.fib j % m ↔ Nat.fib i % m' = Nat.fib j % m')) :
    SamePartition m m' n := h

/-- One pair of indices the two partitions separate. -/
theorem not_same {m m' n : ℕ} (i j : ℕ) (hi : i < n) (hj : j < n)
    (hL : Nat.fib i % m = Nat.fib j % m) (hR : Nat.fib i % m' ≠ Nat.fib j % m') :
    ¬ SamePartition m m' n := fun hs => hR ((hs i hi j hj).mp hL)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2048 in
theorem OMA.solution : type_of% @OMA.S_mo_440463.main :=
  ⟨⟨pis 3 8 (by decide) (by decide) (by decide) (by decide), by decide⟩,
    ⟨by norm_num, by norm_num, pis 6709 86 (by decide) (by decide) (by decide) (by decide),
      pis 144481 86 (by decide) (by decide) (by decide) (by decide),
      same 6709 144481 86 (by decide)⟩,
    ⟨by norm_num, by norm_num, by norm_num, pis 709 118 (by decide) (by decide) (by decide)
      (by decide), pis 8969 118 (by decide) (by decide) (by decide) (by decide),
      pis 336419 118 (by decide) (by decide) (by decide) (by decide),
      same 8969 336419 118 (by decide),
      not_same 17 28 (by decide) (by decide) (by decide) (by decide)⟩⟩