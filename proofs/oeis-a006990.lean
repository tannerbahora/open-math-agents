import OMAStatements.S_oeis_a006990

namespace OMA.FactorialGap

open OMA.S_oeis_a006990

/-- Every prime factor of the gap from a prime above n to n! is itself above n. -/
theorem gap_factor_gt {n p r : ℕ} (hp : p.Prime) (hnp : n < p)
    (hpf : p ≤ n.factorial) (hr : r.Prime) (hd : r ∣ n.factorial - p) : n < r := by
  by_contra! hrn
  have hf := Nat.dvd_factorial hr.pos hrn
  have hdiff : r ∣ n.factorial - (n.factorial - p) := Nat.dvd_sub hf hd
  rw [Nat.sub_sub_self hpf] at hdiff
  have heq := (Nat.prime_dvd_prime_iff_eq hr hp).mp hdiff
  omega

/-- A positive composite factorial gap from a prime above n is at least (n+1)^2. -/
theorem composite_gap_lower_bound {n p : ℕ} (hp : p.Prime) (hnp : n < p)
    (hpf : p < n.factorial) (hne : n.factorial - p ≠ 1)
    (hc : ¬ (n.factorial - p).Prime) :
    (n + 1)^2 ≤ n.factorial - p := by
  let g := n.factorial - p
  have hpos : 0 < g := Nat.sub_pos_of_lt hpf
  have hmin : n < g.minFac := gap_factor_gt hp hnp hpf.le
    (Nat.minFac_prime hne) (Nat.minFac_dvd g)
  exact (Nat.pow_le_pow_left (show n + 1 ≤ g.minFac by omega) 2).trans
    (Nat.minFac_sq_le_self hpos hc)

/-- At the corrected starting index, a gap smaller than (n+1)^2 is 1 or prime. -/
theorem gap_one_or_prime_of_lt {n : ℕ} (hn : 3 ≤ n)
    (hsmall : n.factorial - a n < (n + 1)^2) :
    n.factorial - a n = 1 ∨ (n.factorial - a n).Prime := by
  have hfac : 6 ≤ n.factorial := Nat.factorial_le hn
  obtain ⟨q, hq, hdiv⟩ := Nat.exists_prime_and_dvd (show n.factorial - 1 ≠ 1 by omega)
  have hnq : n < q := by
    by_contra! hle
    have hd := Nat.dvd_sub (Nat.dvd_factorial hq.pos hle) hdiv
    rw [show n.factorial - (n.factorial - 1) = 1 by omega] at hd
    exact hq.not_dvd_one hd
  let primes : Set ℕ := {p | p.Prime ∧ p ≤ n.factorial}
  have hqmem : q ∈ primes :=
    ⟨hq, (Nat.le_of_dvd (by omega : 0 < n.factorial - 1) hdiv).trans (Nat.sub_le _ _)⟩
  have hbounded : BddAbove primes := ⟨n.factorial, fun _ h => h.2⟩
  have hmax : a n ∈ primes := Nat.sSup_mem ⟨q, hqmem⟩ hbounded
  have hlarge : n < a n := hnq.trans_le (le_csSup hbounded hqmem)
  have hlt : a n < n.factorial := by
    apply lt_of_le_of_ne hmax.2
    intro heq
    have hd : 2 ∣ a n := heq ▸ Nat.dvd_factorial (by decide) (by omega)
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hmax.1).mp hd
    omega
  by_cases hone : n.factorial - a n = 1
  · exact Or.inl hone
  right
  by_contra hcomp
  exact (Nat.not_le_of_lt hsmall) (composite_gap_lower_bound hmax.1 hlarge hlt hone hcomp)

theorem a_two : a 2 = 2 := by
  have h : IsGreatest {p : ℕ | p.Prime ∧ p ≤ Nat.factorial 2} 2 :=
    ⟨⟨Nat.prime_two, by decide⟩, fun _ hp => hp.2⟩
  exact h.csSup_eq

end OMA.FactorialGap

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a006990.main) := by
  intro h
  have htwo := h 2 (by decide)
  rw [OMA.FactorialGap.a_two] at htwo
  norm_num [Nat.factorial] at htwo
