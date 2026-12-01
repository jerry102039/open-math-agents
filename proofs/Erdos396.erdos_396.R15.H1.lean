import OMAReductions.R_Erdos396_erdos_396_R15
import Mathlib

/-!
# `Erdos396.erdos_396.R15.H1`

Write `j := k + 1` and `M := ∏ q ∈ (Icc 1 B).filter Prime, q ^ j`. Along `M ∣ n + 1` with
`B ≥ k + 2`, every prime occurs in the falling factorial `n.descFactorial j` exactly as often as it
occurs in `j !`:

* a prime `p ≤ B` divides `n + 1` to the power `j`, so `n - i = (n + 1) - (i + 1)` carries the same
  power of `p` as `i + 1` for every `i < j`, and the two products `n.descFactorial j` and `j !`
  match factor by factor;
* a prime `p > k + 1` dividing `n + 1` divides no factor `n - i` (otherwise `p ∣ i + 1 ≤ j < p`)
  and does not occur in `j !` either.

Consequently `j ! ∣ n + 1` (the digit formula gives `v_p (j !) ≤ j`), `n + 1` is coprime to
`n.choose j`, no prime `p ≤ B` divides `n.choose j`, and the exact factorizations
`j ! * n.choose j = n.descFactorial j` and `(n + 1) * catalan n = n.centralBinom` upgrade to the
equivalence `n.descFactorial j ∣ n.centralBinom ↔ n.choose j ∣ catalan n`. Finally, excluding prime
squares `p ^ 2 ∣ n - i` for `p > B` leaves at most one factor `n - i` divisible by such a `p`, and
then only to the first power, so `v_p (n.choose j) ≤ 1` for every prime `p`: `n.choose j` is
squarefree.
-/

namespace OMA.R_Erdos396_erdos_396_R15

/-- `m < 2 ^ m` for a positive `m`. -/
private lemma lt_two_pow : ∀ m : ℕ, 1 ≤ m → m < 2 ^ m := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro hm
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · simp
    · calc m + 1 < 2 ^ m + 2 ^ m := by omega
        _ = 2 * 2 ^ m := by ring
        _ = 2 ^ (m + 1) := (pow_succ' 2 m).symm

/-- `a ^ m ≤ b ^ m` when `a ≤ b`. -/
private lemma pow_le_pow_left' {a b : ℕ} (hab : a ≤ b) : ∀ m : ℕ, a ^ m ≤ b ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' a m, pow_succ' b m]
    exact Nat.mul_le_mul hab ih

/-- Every positive integer is a power of the prime `p` times a number that `p` does not divide. -/
private lemma exists_pow_mul_not_dvd {p : ℕ} (hp : p.Prime) :
    ∀ m : ℕ, m ≠ 0 → ∃ b u : ℕ, m = p ^ b * u ∧ ¬ p ∣ u := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hpd : p ∣ m
    · obtain ⟨t, ht⟩ := hpd
      have ht0 : t ≠ 0 := fun h0 => hm (by rw [ht, h0, mul_zero])
      have hlt : t < m := by
        rw [ht]
        calc t = 1 * t := (Nat.one_mul t).symm
          _ < p * t := Nat.mul_lt_mul_of_pos_right (Nat.Prime.one_lt hp) (Nat.pos_of_ne_zero ht0)
      obtain ⟨b, u, hb, hu⟩ := ih t hlt ht0
      refine ⟨b + 1, u, ?_, hu⟩
      rw [ht, hb]
      ring
    · exact ⟨0, m, by simp, hpd⟩

/-- The `p`-adic valuation of `p ^ b * u` is `b` when `p` does not divide `u`. -/
private lemma val_pow_mul {p : ℕ} (hp : p.Prime) {m b u : ℕ} (hu : ¬ p ∣ u) (h : m = p ^ b * u) :
    m.factorization p = b := by
  have hu0 : u ≠ 0 := fun h0 => hu (by rw [h0]; exact dvd_zero p)
  have hpv : p.factorization p = 1 := hp.factorization_self
  have huv : u.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hu
  rw [h, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hu0, Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, hpv, huv]
  simp

/-- Along `p ^ a ∣ n + 1` the factor `n - i` carries the same power of `p` as `i + 1`, as long as
`i < a`: the cofactor `p ^ (a - b) * w` of `n + 1` is divisible by `p` while `u` is not. -/
private theorem val_sub_eq_val {p a n i : ℕ} (hp : p.Prime) (hpa : p ^ a ∣ n + 1) (hi : i < a) :
    (n - i).factorization p = (i + 1).factorization p := by
  have ha1 : 1 ≤ a := by omega
  have hA : p ^ a ≤ n + 1 := Nat.le_of_dvd (by omega) hpa
  obtain ⟨w, hw⟩ := hpa
  obtain ⟨b, u, hu_eq, hu_nd⟩ := exists_pow_mul_not_dvd hp (i + 1) (by omega)
  -- the exponent `b` of `i + 1` stays below `a`
  have hba : b < a := by
    by_contra hcon
    have h1 : p ^ a ∣ i + 1 := by
      have h2 : p ^ a ∣ p ^ b * u :=
        (Nat.pow_dvd_pow p (by omega)).trans (Nat.dvd_mul_right (p ^ b) u)
      rwa [← hu_eq] at h2
    have hle := Nat.le_of_dvd (by omega) h1
    have hp2 : 2 ^ a ≤ p ^ a := pow_le_pow_left' (Nat.Prime.two_le hp) a
    have ha2 : a < 2 ^ a := lt_two_pow a ha1
    omega
  have h2a : a < 2 ^ a := lt_two_pow a ha1
  have hpa2 : 2 ^ a ≤ p ^ a := pow_le_pow_left' (Nat.Prime.two_le hp) a
  have hpow : p ^ a * w = p ^ b * (p ^ (a - b) * w) := by
    have he : a = b + (a - b) := by omega
    conv_lhs => rw [he, pow_add]
    ring
  have huX : u ≤ p ^ (a - b) * w := by
    refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (Nat.Prime.pos hp) b)
    calc p ^ b * u = i + 1 := hu_eq.symm
      _ ≤ n + 1 := by omega
      _ = p ^ a * w := hw
      _ = p ^ b * (p ^ (a - b) * w) := hpow
  have hni : n - i = p ^ b * (p ^ (a - b) * w - u) := by
    have h1 : n - i = p ^ a * w - p ^ b * u := by
      have h2 : n + 1 = p ^ a * w := hw
      have h3 : i + 1 = p ^ b * u := hu_eq
      omega
    rw [h1, hpow, ← Nat.mul_sub_left_distrib]
  have hpw : p ∣ p ^ (a - b) * w := by
    refine ⟨p ^ (a - b - 1) * w, ?_⟩
    have he : a - b = (a - b - 1) + 1 := by omega
    conv_lhs => rw [he, pow_succ']
    ring
  have hnd : ¬ p ∣ p ^ (a - b) * w - u := by
    intro hsub
    obtain ⟨t, ht⟩ := hsub
    obtain ⟨s, hs⟩ := hpw
    have hEq : p * t + u = p * s := by omega
    have h2 : u = p * (s - t) := by
      rw [Nat.mul_sub_left_distrib]
      omega
    exact hu_nd ⟨s - t, h2⟩
  exact (val_pow_mul hp hnd hni).trans (val_pow_mul hp hu_nd hu_eq).symm

/-- `v_p (n.descFactorial (k+1)) = v_p ((k+1)!)` for primes `p ≤ B` along `M ∣ n + 1`. -/
private theorem desc_val_eq_fact_val {k B n p : ℕ} (hkn : k < n)
    (hM : (∏ q ∈ (Finset.Icc 1 B).filter Nat.Prime, q ^ (k + 1)) ∣ n + 1)
    (hp : p.Prime) (hpB : p ≤ B) :
    (n.descFactorial (k + 1)).factorization p = ((k + 1).factorial).factorization p := by
  have hpmem : p ∈ (Finset.Icc 1 B).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.Prime.one_le hp, hpB⟩, hp⟩
  have hpa : p ^ (k + 1) ∣ n + 1 :=
    (Finset.dvd_prod_of_mem (fun q => q ^ (k + 1)) hpmem).trans hM
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (n - i).factorization p = (i + 1).factorization p :=
    fun i hi => val_sub_eq_val hp hpa (Finset.mem_range.mp hi)
  have hnz : ∀ i ∈ Finset.range (k + 1), n - i ≠ 0 := fun i hi => by
    rw [Finset.mem_range] at hi
    omega
  have hL : (n.descFactorial (k + 1)).factorization p =
      ∑ i ∈ Finset.range (k + 1), (n - i).factorization p := by
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod hnz]
    simp
  have hR : ((k + 1).factorial).factorization p =
      ∑ i ∈ Finset.range (k + 1), (i + 1).factorization p := by
    rw [Nat.factorial_eq_prod_range_add_one, Nat.factorization_prod (fun i _ => by omega)]
    simp
  rw [hL, hR, Finset.sum_congr rfl hterm]

/-- Every prime that is either at most `B`, or exceeds `k + 1` while dividing `n + 1`, does not
divide the binomial coefficient `n.choose (k + 1)`. -/
private theorem choose_val_eq_zero {k B n p : ℕ} (hkn : k < n)
    (hM : (∏ q ∈ (Finset.Icc 1 B).filter Nat.Prime, q ^ (k + 1)) ∣ n + 1)
    (hp : p.Prime) (hcase : p ≤ B ∨ (k + 1 < p ∧ p ∣ n + 1)) :
    (n.choose (k + 1)).factorization p = 0 := by
  have hkn' : k + 1 ≤ n := by omega
  have hmul : (n.descFactorial (k + 1)).factorization p =
      ((k + 1).factorial).factorization p + (n.choose (k + 1)).factorization p := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_ne_zero hkn')]
    simp
  rcases hcase with hpB | ⟨hjp, hpd⟩
  · rw [desc_val_eq_fact_val hkn hM hp hpB] at hmul
    omega
  · have hfac0 : ((k + 1).factorial).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd
        (by
          intro h
          have := (Nat.Prime.dvd_factorial hp).mp h
          omega)
    have hnd : ∀ i ∈ Finset.range (k + 1), ¬ p ∣ n - i := by
      intro i hi hd
      rw [Finset.mem_range] at hi
      obtain ⟨t, ht⟩ := hpd
      obtain ⟨s, hs⟩ := hd
      have hdiv : p ∣ i + 1 := by
        refine ⟨t - s, ?_⟩
        have h3 : i + 1 = (n + 1) - (n - i) := by omega
        rw [h3, ht, hs, Nat.mul_sub_left_distrib]
      have hle := Nat.le_of_dvd (by omega) hdiv
      have hlt : i + 1 ≤ k + 1 := by omega
      omega
    have hL0 : (n.descFactorial (k + 1)).factorization p = 0 := by
      have hnz : ∀ i ∈ Finset.range (k + 1), n - i ≠ 0 := fun i hi => by
        rw [Finset.mem_range] at hi
        omega
      have heq : (n.descFactorial (k + 1)).factorization p =
          ∑ i ∈ Finset.range (k + 1), (n - i).factorization p := by
        rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod hnz]
        simp
      rw [heq]
      apply Finset.sum_eq_zero
      intro i hi
      exact Nat.factorization_eq_zero_of_not_dvd (hnd i hi)
    rw [hL0, hfac0] at hmul
    omega

/-- `(k + 1)!` divides every primorial power `M` with `B ≥ k + 2`. -/
private lemma fact_dvd_primorial_pow {k B : ℕ} (hB : k + 2 ≤ B) :
    (k + 1).factorial ∣ ∏ q ∈ (Finset.Icc 1 B).filter Nat.Prime, q ^ (k + 1) := by
  have hM0 : (∏ q ∈ (Finset.Icc 1 B).filter Nat.Prime, q ^ (k + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr
      (fun q hq => pow_ne_zero (k + 1) (Finset.mem_filter.mp hq).2.ne_zero)
  refine (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) hM0).mp
    (Finsupp.le_def.mpr fun p => ?_)
  by_cases hpmem : p ∈ (Finset.Icc 1 B).filter Nat.Prime
  · obtain ⟨_, hp⟩ := Finset.mem_filter.mp hpmem
    have hle : ((k + 1).factorial).factorization p ≤ k + 1 := by
      have hdig := Nat.sub_one_mul_factorization_factorial hp (n := k + 1)
      have hpos : 1 ≤ p - 1 := by
        have := Nat.Prime.two_le hp
        omega
      have hstep : ((k + 1).factorial).factorization p ≤
          (p - 1) * ((k + 1).factorial).factorization p := by
        have hmul : 1 * ((k + 1).factorial).factorization p ≤
            (p - 1) * ((k + 1).factorial).factorization p :=
          Nat.mul_le_mul hpos (Nat.le_refl _)
        rwa [Nat.one_mul] at hmul
      omega
    have hge : k + 1 ≤ (∏ q ∈ (Finset.Icc 1 B).filter Nat.Prime, q ^ (k + 1)).factorization p := by
      have h1 := (Nat.factorization_le_iff_dvd (pow_ne_zero (k + 1) hp.ne_zero) hM0).mpr
        (Finset.dvd_prod_of_mem (fun q => q ^ (k + 1)) hpmem)
      have h2 := Finsupp.le_def.mp h1 p
      rwa [Nat.factorization_pow_self hp] at h2
    omega
  · by_cases hp : p.Prime
    · have hpb : B < p := by
        by_contra hcon
        exact hpmem
          (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.Prime.one_le hp, by omega⟩, hp⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd
        (by
          intro h
          have := (Nat.Prime.dvd_factorial hp).mp h
          omega)]
      exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R15

/-- Coprime numbers have no common prime divisor, and conversely. -/
private theorem OMA.coprime_iff_no_common_prime {a b : ℕ} :
    Nat.Coprime a b ↔ ∀ p : ℕ, p.Prime → p ∣ a → ¬ p ∣ b := by
  refine ⟨fun h p hp hpa hb => ?_, fun h => Nat.coprime_iff_gcd_eq_one.mpr ?_⟩
  · have h1 : Nat.gcd a b = 1 := h
    exact absurd (by rw [← h1]; exact Nat.dvd_gcd hpa hb) hp.not_dvd_one
  · by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    exact h p hp (dvd_trans hpd (Nat.gcd_dvd_left a b)) (dvd_trans hpd (Nat.gcd_dvd_right a b))

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R15.H1 := by
  intro k B n hB hkn hM
  have hkn' : k + 1 ≤ n := by omega
  -- (k + 1)! is absorbed by `n + 1`
  have hfj : (k + 1).factorial ∣ n + 1 :=
    Nat.dvd_trans (OMA.R_Erdos396_erdos_396_R15.fact_dvd_primorial_pow hB) hM
  -- no prime `p ≤ B` divides `n.choose (k + 1)`
  have hnop : ∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ n.choose (k + 1) := by
    intro p hp hpB hd
    have h0 : (n.choose (k + 1)).factorization p = 0 :=
      OMA.R_Erdos396_erdos_396_R15.choose_val_eq_zero hkn hM hp (Or.inl hpB)
    have h1 : 0 < (n.choose (k + 1)).factorization p :=
      hp.factorization_pos_of_dvd (Nat.choose_ne_zero hkn') hd
    omega
  -- `n + 1` is coprime to `n.choose (k + 1)`
  have hcop : Nat.Coprime (n + 1) (n.choose (k + 1)) :=
    (OMA.coprime_iff_no_common_prime).mpr fun p hp hpa hd => by
      have hcase : p ≤ B ∨ (k + 1 < p ∧ p ∣ n + 1) := by
        rcases lt_or_ge p B with h | h
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, hpa⟩
      have h0 := OMA.R_Erdos396_erdos_396_R15.choose_val_eq_zero hkn hM hp hcase
      have h1 := hp.factorization_pos_of_dvd (Nat.choose_ne_zero hkn') hd
      omega
  -- the coprime Binomial-Catalan equivalence
  have hiff : n.descFactorial (k + 1) ∣ n.centralBinom ↔ n.choose (k + 1) ∣ catalan n := by
    obtain ⟨m, hm⟩ := hfj
    have hdesc : n.descFactorial (k + 1) = (k + 1).factorial * n.choose (k + 1) :=
      Nat.descFactorial_eq_factorial_mul_choose n (k + 1)
    have hCm : Nat.Coprime (n.choose (k + 1)) m :=
      (OMA.coprime_iff_no_common_prime (a := n.choose (k + 1)) (b := m)).mpr
        fun q hq hch hqm => by
          refine (OMA.coprime_iff_no_common_prime (a := n + 1) (b := n.choose (k + 1))).mp
            hcop q hq ?_ hch
          rw [hm]
          exact Nat.dvd_trans hqm (Nat.dvd_mul_left m (k + 1).factorial)
    constructor
    · intro h
      obtain ⟨t, ht⟩ := h
      have key : m * catalan n = n.choose (k + 1) * t := by
        have e1 : (k + 1).factorial * (m * catalan n) =
            (k + 1).factorial * (n.choose (k + 1) * t) :=
          calc (k + 1).factorial * (m * catalan n) = ((k + 1).factorial * m) * catalan n := by ring
            _ = (n + 1) * catalan n := by rw [hm]
            _ = n.centralBinom := succ_mul_catalan_eq_centralBinom n
            _ = n.descFactorial (k + 1) * t := ht
            _ = ((k + 1).factorial * n.choose (k + 1)) * t := by rw [hdesc]
            _ = (k + 1).factorial * (n.choose (k + 1) * t) := by ring
        exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (k + 1)) e1
      exact Nat.Coprime.dvd_of_dvd_mul_left hCm ⟨t, key⟩
    · intro h
      obtain ⟨t, ht⟩ := h
      refine ⟨m * t, ?_⟩
      rw [← succ_mul_catalan_eq_centralBinom n, hm, ht, hdesc]
      ring
  -- excluding prime squares leaves `n.choose (k + 1)` squarefree
  have hsf : (∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, ¬ p ^ 2 ∣ n - i) →
      Squarefree (n.choose (k + 1)) := by
    intro hsqr
    refine (Nat.squarefree_iff_factorization_le_one (Nat.choose_ne_zero hkn')).mpr ?_
    intro p
    by_cases hp : p.Prime
    · by_cases hpB : p ≤ B
      · have h0 := OMA.R_Erdos396_erdos_396_R15.choose_val_eq_zero hkn hM hp (Or.inl hpB)
        omega
      · have hjp : k + 1 < p := by omega
        have hBp : B < p := by omega
        have hmul : (n.descFactorial (k + 1)).factorization p =
            ((k + 1).factorial).factorization p + (n.choose (k + 1)).factorization p := by
          rw [Nat.descFactorial_eq_factorial_mul_choose,
            Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_ne_zero hkn')]
          simp
        have hfac0 : ((k + 1).factorial).factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd
            (by
              intro h
              have := (Nat.Prime.dvd_factorial hp).mp h
              omega)
        have hsum : (n.descFactorial (k + 1)).factorization p =
            ∑ i ∈ Finset.range (k + 1), (n - i).factorization p := by
          have hnz : ∀ i ∈ Finset.range (k + 1), n - i ≠ 0 := fun i hi => by
            rw [Finset.mem_range] at hi
            omega
          rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod hnz]
          simp
        -- every factor is divisible by `p` at most once ...
        have hv1 : ∀ i ∈ Finset.range (k + 1), (n - i).factorization p ≤ 1 := by
          intro i hi
          rw [Finset.mem_range] at hi
          have hik : i ≤ k := by omega
          have hnz : n - i ≠ 0 := by omega
          by_cases hd : p ∣ n - i
          · obtain ⟨t, ht⟩ := hd
            have ht0 : t ≠ 0 := fun h0 => hnz (by rw [ht, h0, mul_zero])
            have hts : ¬ p ∣ t := by
              intro hps
              obtain ⟨s, hs⟩ := hps
              exact absurd (⟨s, by rw [ht, hs]; ring⟩ : p ^ 2 ∣ n - i) (hsqr p hp hBp i hik)
            have hval : (n - i).factorization p = 1 := by
              rw [ht, Nat.factorization_mul hp.ne_zero ht0, Finsupp.add_apply,
                Nat.Prime.factorization_self hp, Nat.factorization_eq_zero_of_not_dvd hts]
            omega
          · rw [Nat.factorization_eq_zero_of_not_dvd hd]
            omega
        -- ... and two of them cannot be divisible by `p` at the same time
        have hatmost : ∀ i ∈ Finset.range (k + 1), ∀ i' ∈ Finset.range (k + 1),
            p ∣ n - i → p ∣ n - i' → i = i' := by
          intro i hi i' hi' hd hd'
          rw [Finset.mem_range] at hi hi'
          rcases Nat.lt_trichotomy i i' with hlt | heq | hgt
          · have hdiv : p ∣ i' - i := by
              obtain ⟨s, hs⟩ := hd
              obtain ⟨t, ht⟩ := hd'
              refine ⟨s - t, ?_⟩
              have h3 : i' - i = (n - i) - (n - i') := by omega
              rw [h3, hs, ht, Nat.mul_sub_left_distrib]
            have hle := Nat.le_of_dvd (by omega) hdiv
            have hlt' : i' - i < p := by omega
            omega
          · exact heq
          · have hdiv : p ∣ i - i' := by
              obtain ⟨s, hs⟩ := hd
              obtain ⟨t, ht⟩ := hd'
              refine ⟨t - s, ?_⟩
              have h3 : i - i' = (n - i') - (n - i) := by omega
              rw [h3, ht, hs, Nat.mul_sub_left_distrib]
            have hle := Nat.le_of_dvd (by omega) hdiv
            have hlt' : i - i' < p := by omega
            omega
        classical
        have hsum_le : ∑ i ∈ Finset.range (k + 1), (n - i).factorization p ≤ 1 := by
          by_cases hz : ∃ i ∈ Finset.range (k + 1), p ∣ n - i
          · obtain ⟨i0, hi0, hd0⟩ := hz
            have hne : ∀ i ∈ Finset.range (k + 1), i ≠ i0 → (n - i).factorization p = 0 := by
              intro i hi hio
              by_cases hd : p ∣ n - i
              · exact absurd (hatmost i hi i0 hi0 hd hd0) hio
              · exact Nat.factorization_eq_zero_of_not_dvd hd
            rw [Finset.sum_eq_single_of_mem i0 hi0 hne]
            exact hv1 i0 hi0
          · have hz0 : ∑ i ∈ Finset.range (k + 1), (n - i).factorization p = 0 := by
              apply Finset.sum_eq_zero
              intro i hi
              exact Nat.factorization_eq_zero_of_not_dvd fun hd => hz ⟨i, hi, hd⟩
            omega
        rw [hsum] at hmul
        omega
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      omega
  exact ⟨hfj, ⟨hcop, ⟨hnop, ⟨hiff, hsf⟩⟩⟩⟩
