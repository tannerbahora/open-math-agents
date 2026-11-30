import Mathlib

/-!
# OEIS A335431: the fixed points of A332214 are exactly the Mersenne primes times powers of 2

Source: https://oeis.org/A335431
Credit: Sudharsan Rajendiran

A335431 lists the numbers `q * 2^k` with `q` a Mersenne prime (A000668) and `k ≥ 0`. Antti Karttunen
(Jun 2020) conjectures that this sequence gives all fixed points of the map `n ↦ A332214(n)` (and of
its inverse A332215, which has the same fixed points). The entry notes that every term is a fixed
point; the conjecture is that there are no others. We state the full characterisation
`A332214(n) = n ↔ n ∈ A335431` for all `n ≥ 0`.

Definitions, following the OEIS entries:
* A003961 (prime shift): fully multiplicative, replacing each prime `p` by the next prime. Here the
  next prime after `p` is `Nat.nth Nat.Prime (Nat.primeCounting p)` (`Nat.nth` is 0-indexed).
* A163511 (offset 0): `a(0) = 1`, `a(1) = 2`, `a(2n) = 2 a(n)`, `a(2n+1) = A003961(a(n))`.
* A332211 (offset 1): the lexicographically earliest permutation of the primes with
  `a(n) = 2^n - 1` whenever `2^n - 1` is prime. Equivalently (checked against the data), for the other
  indices `n` it lists the primes that are not Mersenne primes in increasing order: `a(n)` is the
  `c`-th such prime (0-indexed), where `c` is the number of `j` in `1..n-1` with `2^j - 1` not prime.
* A332212: fully multiplicative with `a(p) = A332211(π(p))`, `π` = `Nat.primeCounting`.
* A332214 (offset 0): `a(n) = A332212(A163511(n))`.
-/

namespace OMA.S_oeis_a335431

/-- A003961: the prime shift, replacing each prime factor `p` by the next prime. -/
noncomputable def A003961 (n : ℕ) : ℕ :=
  n.factorization.prod fun p e => Nat.nth Nat.Prime (Nat.primeCounting p) ^ e

/-- A163511: `a(0) = 1`, `a(1) = 2`, `a(2n) = 2 a(n)`, `a(2n+1) = A003961(a(n))`. -/
noncomputable def A163511 : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n + 2 =>
    if (n + 2) % 2 = 0 then 2 * A163511 ((n + 2) / 2) else A003961 (A163511 ((n + 2) / 2))
decreasing_by all_goals omega

/-- `q` is a Mersenne prime (A000668). -/
def IsMersennePrime (q : ℕ) : Prop := q.Prime ∧ ∃ m : ℕ, q = 2 ^ m - 1

/-- The `c`-th (0-indexed) prime that is not a Mersenne prime. -/
noncomputable def nonMersennePrime (c : ℕ) : ℕ :=
  Nat.nth (fun p => p.Prime ∧ ¬ IsMersennePrime p) c

/-- A332211(n) (n ≥ 1): `2^n - 1` if that is prime, else the next unused non-Mersenne prime. -/
noncomputable def A332211 (n : ℕ) : ℕ :=
  if (2 ^ n - 1).Prime then 2 ^ n - 1
  else nonMersennePrime ((Finset.Icc 1 (n - 1)).filter (fun j => ¬ (2 ^ j - 1).Prime)).card

/-- A332212: fully multiplicative with `p ↦ A332211(π(p))`. -/
noncomputable def A332212 (n : ℕ) : ℕ :=
  n.factorization.prod fun p e => A332211 (Nat.primeCounting p) ^ e

/-- A332214(n) = A332212(A163511(n)). -/
noncomputable def A332214 (n : ℕ) : ℕ := A332212 (A163511 n)

def projectTarget : Prop :=
    ∀ n : ℕ, A332214 n = n ↔ ∃ q k : ℕ, IsMersennePrime q ∧ n = q * 2 ^ k

end OMA.S_oeis_a335431


/-! Fixed points of the binary prime permutation. Every nonzero input reduces to
its odd part. On an all-ones binary word the permutation has an explicit prime
value. This leaves the prime and composite cases for odd words with a zero. -/

namespace OMA.R_oeis_a335431_R1

open OMA.S_oeis_a335431

/-- Prime fixed points with odd input are Mersenne primes. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → Odd p → A332214 p = p → IsMersennePrime p

/-- An odd composite whose binary representation has a zero is never fixed. -/
def H2 : Prop := ∀ n : ℕ, Odd n → 1 < n → ¬ n.Prime →
    (∀ e : ℕ, n ≠ 2^e - 1) → A332214 n ≠ n

theorem two_not_mersenne : ¬ IsMersennePrime 2 := by
  rintro ⟨_, e, h⟩
  rcases e with _ | e
  · norm_num at h
  rcases e with _ | e
  · norm_num at h
  rw [pow_succ, pow_succ] at h
  have hp : 0 < (2:ℕ)^e := by positivity
  omega

theorem perm_one : A332211 1 = 2 := by
  classical
  let P := fun p : ℕ => p.Prime ∧ ¬ IsMersennePrime p
  have ht : P 2 := ⟨Nat.prime_two, two_not_mersenne⟩
  have hcount : Nat.count P 2 = 0 := by
    rw [Nat.count_succ P 1, Nat.count_succ P 0]
    simp [P, Nat.not_prime_zero, Nat.not_prime_one]
  have hh := Nat.nth_count ht
  rw [hcount] at hh
  simpa [A332211, nonMersennePrime, P, Nat.not_prime_one] using hh

theorem perm_prime_or_zero (j : ℕ) : (A332211 j).Prime ∨ A332211 j = 0 := by
  unfold A332211
  split
  · exact Or.inl ‹_›
  · let P := fun p : ℕ => p.Prime ∧ ¬ IsMersennePrime p
    let k := ((Finset.Icc 1 (j-1)).filter (fun i => ¬ (2^i-1).Prime)).card
    have hm : Nat.nth P k ∈ Set.range (Nat.nth P) := ⟨k, rfl⟩
    have h := Nat.range_nth_subset hm
    rcases h with hz | hp
    · exact Or.inr hz
    · exact Or.inl hp.1

theorem rank_nth (k : ℕ) : Nat.primeCounting (Nat.nth Nat.Prime k) = k+1 := by
  change Nat.count Nat.Prime (Nat.nth Nat.Prime k + 1) = k+1
  exact Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime k

theorem shift_prime {p : ℕ} (hp : p.Prime) :
    A003961 p = Nat.nth Nat.Prime (Nat.primeCounting p) := by
  rw [A003961, hp.factorization]
  simp [Finsupp.prod_single_index]

theorem relabel_prime {p : ℕ} (hp : p.Prime) :
    A332212 p = A332211 (Nat.primeCounting p) := by
  rw [A332212, hp.factorization]
  simp [Finsupp.prod_single_index]

theorem relabel_two : A332212 2 = 2 := by
  have hr := rank_nth 0
  rw [Nat.nth_prime_zero_eq_two] at hr
  rw [relabel_prime Nat.prime_two, hr]
  exact perm_one

theorem relabel_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    A332212 (a*b) = A332212 a * A332212 b := by
  simp only [A332212, Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem encode_double {n : ℕ} (hn : n ≠ 0) : A163511 (2*n) = 2 * A163511 n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [show 2*(m+1) = 2*m+2 by omega, A163511]
  rw [if_pos (by omega), show (2*m+2)/2=m+1 by omega]

theorem encode_double_add_one {n : ℕ} (hn : n ≠ 0) :
    A163511 (2*n+1) = A003961 (A163511 n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [show 2*(m+1)+1 = (2*m+1)+2 by omega, A163511]
  rw [if_neg (by omega), show (2*m+1+2)/2=m+1 by omega]

theorem encode_ne_zero (n : ℕ) : A163511 n ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · rw [A163511]; decide
    rcases n with _ | n
    · rw [A163511]; decide
    rw [A163511]
    split
    · exact mul_ne_zero (by decide) (ih _ (by omega))
    · unfold A003961 Finsupp.prod
      exact (Finset.prod_pos fun i _ => pow_pos (Nat.prime_nth_prime _).pos _).ne'

theorem double_image {n : ℕ} (hn : n ≠ 0) : A332214 (2*n) = 2*A332214 n := by
  unfold A332214
  rw [encode_double hn, relabel_mul (by decide) (encode_ne_zero n), relabel_two]

theorem encode_ones (t : ℕ) :
    A163511 (2^(t+1)-1) = Nat.nth Nat.Prime t := by
  induction t with
  | zero => simpa [A163511] using Nat.nth_prime_zero_eq_two.symm
  | succ t ih =>
    have one : 1 < (2:ℕ)^(t+1) := one_lt_pow₀ (by decide) (by omega)
    have he : 2^(t+1+1)-1 = 2*(2^(t+1)-1)+1 := by rw [pow_succ]; omega
    rw [he, encode_double_add_one (by omega), ih, shift_prime (Nat.prime_nth_prime _), rank_nth]

theorem ones_image (t : ℕ) : A332214 (2^(t+1)-1) = A332211 (t+1) := by
  rw [A332214, encode_ones, relabel_prime (Nat.prime_nth_prime _), rank_nth]

theorem mersenne_fixed {q : ℕ} (hq : IsMersennePrime q) : A332214 q = q := by
  obtain ⟨hp,e,rfl⟩ := hq
  cases e with
  | zero => norm_num at hp
  | succ t => rw [ones_image, A332211, if_pos hp]

theorem family_fixed {q : ℕ} (hq : IsMersennePrime q) (k : ℕ) :
    A332214 (q*2^k) = q*2^k := by
  induction k with
  | zero => simpa using mersenne_fixed hq
  | succ k ih =>
    have hm : q*2^(k+1) = 2*(q*2^k) := by ring
    rw [hm, double_image (mul_ne_zero hq.1.ne_zero (pow_ne_zero _ (by decide))), ih]

theorem ones_fixed_prime {n e : ℕ} (hn : 1 < n) (he : n = 2^e-1)
    (hf : A332214 n = n) : n.Prime := by
  cases e with
  | zero => simp at he; omega
  | succ t =>
    rw [he, ones_image] at hf
    obtain hp | hz := perm_prime_or_zero (t+1)
    · simpa only [he, ← hf] using hp
    · omega

theorem main : H1 → H2 → OMA.S_oeis_a335431.projectTarget := by
  intro hprime hcomp n
  constructor
  · induction n using Nat.strong_induction_on with
    | h n ih =>
      intro fixed
      by_cases hn : n ≤ 1
      · interval_cases n
        · simp [A332214, A163511, A332212] at fixed
        · have hf : A332214 1 = 2 := by simpa [A332214, A163511] using relabel_two
          omega
      by_cases he : n % 2 = 0
      · have nsplit : n = 2*(n/2) := by omega
        have hsub : A332214 (n/2) = n/2 := by
          have hmul := double_image (n := n/2) (by omega)
          rw [← nsplit, fixed] at hmul
          omega
        obtain ⟨q,k,hq,hk⟩ := ih (n/2) (by omega) hsub
        exact ⟨q,k+1,hq,by calc
          n = 2*(n/2) := nsplit
          _ = 2*(q*2^k) := by rw [hk]
          _ = q*2^(k+1) := by ring⟩
      · have odd : Odd n := Nat.odd_iff.mpr (by omega)
        by_cases hp : n.Prime
        · exact ⟨n,0,hprime n hp odd fixed, by simp⟩
        · exfalso
          apply hcomp n odd (by omega) hp _ fixed
          intro e heq
          exact hp (ones_fixed_prime (by omega) heq fixed)
  · rintro ⟨q,k,hq,rfl⟩
    exact family_fixed hq k

end OMA.R_oeis_a335431_R1

#print axioms OMA.R_oeis_a335431_R1.main


/-! The multiplicative relabeling and the prime shift cannot send a composite
positive integer to a prime. Consequently the prime outputs of the fixed-point
permutation can occur only at indices with an all-ones binary expansion. -/

namespace Fixed335431

open OMA.S_oeis_a335431 OMA.R_oeis_a335431_R1

private def weight (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  n.factorization.prod (fun p e => f p ^ e)

private theorem weight_prime (f : ℕ → ℕ) {p : ℕ} (hp : p.Prime) : weight f p = f p := by
  rw [weight, hp.factorization]
  simp [Finsupp.prod_single_index]

private theorem weight_mul (f : ℕ → ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    weight f (a*b) = weight f a * weight f b := by
  simp only [weight, Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

private theorem weight_ne_one {f : ℕ → ℕ} (hf : ∀ p : ℕ, p.Prime → f p ≠ 1)
    {n : ℕ} (hn : 1 < n) : weight f n ≠ 1 := by
  obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hm : m ≠ 0 := by intro hz; simp [hz] at hn
  rw [weight_mul f hp.ne_zero hm, weight_prime f hp]
  intro h
  exact hf p hp (Nat.dvd_one.mp ⟨weight f m, h.symm⟩)

private theorem prime_preimage {f : ℕ → ℕ} (hf : ∀ p : ℕ, p.Prime → f p ≠ 1)
    {n : ℕ} (h : (weight f n).Prime) : n.Prime := by
  by_cases hl : n ≤ 1
  · interval_cases n <;> simp [weight, Nat.not_prime_one] at h
  obtain ⟨p,hp,m,rfl⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hm : m ≠ 0 := by intro hz; simp [hz] at hl
  rw [weight_mul f hp.ne_zero hm, weight_prime f hp] at h
  rcases Nat.prime_mul_iff.mp h with ⟨_, simple⟩ | ⟨_, bad⟩
  · have he : m = 1 := by
      by_contra hn
      exact weight_ne_one hf (by omega : 1 < m) simple
    simpa [he] using hp
  · exact (hf p hp bad).elim

private theorem shift_nonunit (p : ℕ) (_ : p.Prime) :
    Nat.nth Nat.Prime (Nat.primeCounting p) ≠ 1 := (Nat.prime_nth_prime _).ne_one

private theorem encode_large (n : ℕ) (hn : 0 < n) : 1 < A163511 n := by
  have nonzero := encode_ne_zero n
  suffices A163511 n ≠ 1 by omega
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · omega
    rcases n with _ | n
    · rw [A163511]; decide
    rw [A163511]
    split
    · omega
    · have hpos : 0 < (n+2)/2 := by omega
      have hno := ih ((n+2)/2) (by omega) hpos (encode_ne_zero _)
      have hnonzero := encode_ne_zero ((n+2)/2)
      exact weight_ne_one shift_nonunit (by omega : 1 < A163511 ((n+2)/2))

theorem prime_output_word (n : ℕ) (hp : (A163511 n).Prime) : ∃ t : ℕ, n=2^t-1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlo : n ≤ 1
    · interval_cases n
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
    have hn : n/2 ≠ 0 := by omega
    by_cases he : n % 2 = 0
    · have hh := encode_double hn
      rw [show 2*(n/2)=n by omega] at hh
      rw [hh] at hp
      obtain ha | hb := Nat.prime_mul_iff.mp hp
      · have := encode_large (n/2) (by omega)
        omega
      · omega
    · have hh := encode_double_add_one hn
      rw [show 2*(n/2)+1=n by omega] at hh
      rw [hh] at hp
      have smaller := prime_preimage shift_nonunit hp
      obtain ⟨t,ht⟩ := ih (n/2) (by omega) smaller
      refine ⟨t+1,?_⟩
      have hpos : 0 < (2:ℕ)^t := by positivity
      rw [pow_succ]
      omega

theorem prime_fixed {n : ℕ} (hp : n.Prime) (hf : A332214 n = n) : IsMersennePrime n := by
  have hout : (A332214 n).Prime := by simpa only [hf] using hp
  have hmap (p : ℕ) (_ : p.Prime) : A332211 (Nat.primeCounting p) ≠ 1 := by
    rcases perm_prime_or_zero (Nat.primeCounting p) with h | h
    · exact h.ne_one
    · omega
  have he := prime_preimage hmap (n := A163511 n) hout
  exact ⟨hp, prime_output_word n he⟩

end Fixed335431

theorem OMA.solution : OMA.R_oeis_a335431_R1.H1 := by
  intro p hp _ hf
  exact Fixed335431.prime_fixed hp hf

#print axioms OMA.solution
