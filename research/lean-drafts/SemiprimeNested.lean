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


/-! The number of prime factors counts the nonleading zero bits plus one
for a fixed odd input. Exactly two factors give the one-zero case. -/

namespace OMA.R_oeis_a335431_R1_H2_R1

open OMA.S_oeis_a335431 ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- Odd semiprimes cannot be fixed points. -/
def H1 : Prop := ∀ n : ℕ, Odd n → Ω n = 2 → A332214 n ≠ n

/-- Odd inputs with at least three prime factors cannot be fixed points. -/
def H2 : Prop := ∀ n : ℕ, Odd n → 3 ≤ Ω n → A332214 n ≠ n

theorem main : H1 → H2 → OMA.R_oeis_a335431_R1.H2 := by
  intro two many n odd large composite _
  have positive := cardFactors_pos_iff_one_lt.mpr large
  have not_one : Ω n ≠ 1 := fun h => composite (cardFactors_eq_one_iff_prime.mp h)
  by_cases twice : Ω n = 2
  · exact two n odd twice
  · exact many n odd (by omega)

end OMA.R_oeis_a335431_R1_H2_R1

#print axioms OMA.R_oeis_a335431_R1_H2_R1.main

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

end Fixed335431

/-! A coarse lower bound for the prime count at a power of two, together with
a bound for selecting the k-th prime after removing the Mersenne primes. -/

open scoped Classical

namespace Fixed335431Bounds

private theorem quadratic (k : ℕ) (hk : 8 ≤ k) : k*(3*k+5)+2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_left k hk]

theorem dyadic_count (k : ℕ) (hk : 8 ≤ k) : 3*k+3 ≤ Nat.primeCounting (2^k) := by
  let N : ℕ := 2^k
  have hN : N ≠ 0 := pow_ne_zero _ (by decide)
  have lcb : Nat.lcmUpto N ≤ N ^ (Nat.primeCounting N) := by
    rw [Nat.lcmUpto_eq_prod_pow_log]
    calc
      _ ≤ ∏ _ ∈ Nat.primesLE N, N :=
        Finset.prod_le_prod' fun p _ => Nat.pow_log_le_self p hN
      _ = _ := by simp [Nat.primesLE_card_eq_primeCounting]
  have hp : 2^N ≤ 2^(k*(Nat.primeCounting N+1)+1) := calc
    _ ≤ (N+1)*Nat.lcmUpto N := Chebyshev.two_pow_le_mul_lcmUpto _
    _ ≤ (2*N)*(N^Nat.primeCounting N) :=
      Nat.mul_le_mul (by omega) lcb
    _ = (2^k)^(Nat.primeCounting N+1)*2 := by dsimp only [N]; rw [pow_succ]; ring
    _ = _ := by rw [pow_succ (2:ℕ) (k*(Nat.primeCounting N+1)), pow_mul]
  have ex : N ≤ k*(Nat.primeCounting N+1)+1 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp
  have quad : k*(3*k+5)+2 ≤ N := quadratic _ hk
  change 3*k+3 ≤ Nat.primeCounting N
  by_contra! h
  have hm := Nat.mul_le_mul_left k (show Nat.primeCounting N + 1 ≤ 3*k+3 by omega)
  nlinarith

private theorem mersenne_filter (k : ℕ) (hk : 1 ≤ k) :
    (((Finset.range (2^k+1)).filter fun n => n.Prime ∧ ∃ e : ℕ, n = 2^e-1).card) ≤ k+1 := by
  classical
  have sub : ((Finset.range (2^k+1)).filter fun n => n.Prime ∧ ∃ e : ℕ, n=2^e-1) ⊆
      (Finset.range (k+1)).image (fun e => 2^e-1) := by
    intro n hn
    obtain ⟨hr,_,e,rfl⟩ := Finset.mem_filter.mp hn
    apply Finset.mem_image.mpr
    refine ⟨e, Finset.mem_range.mpr ?_, rfl⟩
    have hb := Finset.mem_range.mp hr
    by_contra! h
    have p1 : 1 < (2:ℕ)^k := one_lt_pow₀ (by decide) (by omega)
    have p2 := Nat.pow_le_pow_right (by decide : 0 < 2) h
    rw [pow_succ] at p2
    omega
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp))

theorem nonmersenne_count (k : ℕ) (hk : 8 ≤ k) :
    2*k+2 ≤ Nat.count (fun p : ℕ => p.Prime ∧ ¬ ∃ e : ℕ, p=2^e-1) (2^k+1) := by
  classical
  let U := Finset.range (2^k+1)
  let P := U.filter Nat.Prime
  let split := fun p : ℕ => ∃ e : ℕ, p=2^e-1
  have hs := Finset.card_filter_add_card_filter_not (s := P) (p := split)
  have hbad := mersenne_filter k (by omega)
  have hgood := dyadic_count k hk
  change 3*k+3 ≤ Nat.count Nat.Prime (2^k+1) at hgood
  rw [Nat.count_eq_card_filter_range] at hgood ⊢
  have prime_card : 3*k+3 ≤ P.card := hgood
  dsimp only [P,U] at prime_card
  simp only [P,U,split,Finset.filter_filter] at hs
  omega

end Fixed335431Bounds


namespace Fixed335431Table

open OMA.S_oeis_a335431
open OMA.R_oeis_a335431_R1

/-- A decidable description of the primes omitted from the Mersenne slots. -/
def eligible (p : ℕ) : Prop := p.Prime ∧ p+1 ≠ 2^(p+1).log2

instance (p : ℕ) : Decidable (eligible p) := by unfold eligible; infer_instance

theorem power_iff (p : ℕ) : (∃ e : ℕ, p=2^e-1) ↔ p+1=2^(p+1).log2 := by
  constructor
  · rintro ⟨e,rfl⟩
    have hpos : 0 < (2:ℕ)^e := by positivity
    rw [Nat.sub_add_cancel hpos]
    simp [Nat.log2_eq_log_two]
  · intro h
    exact ⟨(p+1).log2, by omega⟩

theorem excluded_eq (p : ℕ) :
    (p.Prime ∧ ¬ IsMersennePrime p) ↔ eligible p := by
  rw [IsMersennePrime, eligible, power_iff]
  tauto

theorem nth_eligible (j : ℕ) : nonMersennePrime j = Nat.nth eligible j := by
  have he : (fun p : ℕ => p.Prime ∧ ¬IsMersennePrime p) = eligible :=
    funext fun p => propext (excluded_eq p)
  rw [nonMersennePrime, he]

theorem special_slot (i : ℕ) (hp : (2^i-1).Prime) : A332211 i = 2^i-1 := by
  rw [A332211, if_pos hp]

theorem ordinary_slot (i p : ℕ) (hc : ¬(2^i-1).Prime) (hp : eligible p)
    (hr : Nat.count eligible p = ((Finset.Icc 1 (i-1)).filter fun m => ¬ (2^m-1).Prime).card) :
    A332211 i = p := by
  rw [A332211, if_neg hc,nth_eligible,←hr]
  exact Nat.nth_count hp

def table : List ℕ := [2,2,3,7,5,31,11,127,13,17,19,23,29,8191,37,41]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem early (j : ℕ) (h : j<16) : A332211 j = table.getD j 0 := by
  interval_cases j <;>
    first
    | exact special_slot _ (by norm_num)
    | apply ordinary_slot <;> decide +kernel

theorem large_ordinary {s k : ℕ} (hk : 8≤k) (hs : s≤2*k+1) (hn : ¬(2^s-1).Prime) :
    A332211 s ≤ 2^k := by
  classical
  rw [A332211, if_neg hn,nth_eligible]
  let c := ((Finset.Icc 1 (s-1)).filter fun j => ¬(2^j-1).Prime).card
  have hc : c ≤ s := by
    dsimp [c]
    exact (Finset.card_filter_le _ _).trans (by simp)
  have he : (fun p : ℕ => p.Prime ∧ ¬ ∃ e : ℕ, p = 2^e-1) = eligible := by
    funext p
    apply propext
    rw [eligible,power_iff]
  have how := Fixed335431Bounds.nonmersenne_count k hk
  simp only [he] at how
  exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (p:=eligible)
    (show c < Nat.count eligible (2^k+1) by omega))

end Fixed335431Table


/-! No power of two is congruent to 3 modulo a nontrivial binary repunit.
This rules out one whole branch of a potential one-zero fixed point. -/

namespace Fixed335431OneZero

theorem power_not_three {k : ℕ} (hk : 2 ≤ k) (z : ℕ) :
    ¬ 2^z ≡ 3 [MOD 2^k-1] := by
  let M : ℕ := 2^k-1
  have large : 4 ≤ (2:ℕ)^k :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have mpos : 2 ≤ M := by dsimp [M]; omega
  have step : 2^k ≡ 1 [MOD M] := by
    have he : 2^k = M+1 := by dsimp [M]; omega
    rw [he]
    exact Nat.modEq_iff_dvd.mpr (by simp)
  have expcong : 2^z ≡ 2^(z%k) [MOD M] := by
    have prod := (step.pow (z/k)).mul_left (2^(z%k))
    simpa only [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] using prod
  intro bad
  have h := expcong.symm.trans bad
  have hsmall : (2:ℕ)^(z%k) < M := by
    have hmod := Nat.mod_lt z (show 0 < k by omega)
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show z%k ≤ k-1 by omega)
    have hk1 : (k-1)+1=k := by omega
    have hp : (2:ℕ)^k = 2^(k-1)*2 := by rw [← pow_succ,hk1]
    dsimp [M]
    omega
  change 2^(z%k) % M = 3 % M at h
  rw [Nat.mod_eq_of_lt hsmall] at h
  by_cases hM : M = 3
  · rw [hM] at h
    norm_num at h
  · have m3 : 3 < M := by dsimp [M] at *; omega
    rw [Nat.mod_eq_of_lt m3] at h
    cases hq : z%k with
    | zero => simp [hq] at h
    | succ l => rw [hq, pow_succ] at h; omega

theorem lower_mersenne_cannot_divide {b t : ℕ} (hb : 1 ≤ b) (ht : b < t) :
    ¬ (2^(b+1)-1) ∣ (2^(t+1)-2^b-1) := by
  intro hd
  let M : ℕ := 2^(b+1)-1
  let W : ℕ := 2^(t+1)-2^b-1
  have hp : 2^b < (2:ℕ)^(t+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hbpos : 0 < (2:ℕ)^b := by positivity
  have hbpow : 2^(b+1) = 2^b*2 := pow_succ _ _
  have id : 2^(t+1+1) = 2*W + (M+3) := by
    dsimp [W,M]
    rw [pow_succ (2:ℕ) (t+1),hbpow]
    omega
  have hm : M ∣ W := hd
  apply power_not_three (k:=b+1) (by omega) (t+1+1)
  change 2^(t+1+1) % M = 3 % M
  rw [id, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hm 2)]
  simp

end Fixed335431OneZero


namespace Fixed335431OneZero

open OMA.S_oeis_a335431 OMA.R_oeis_a335431_R1 Fixed335431Table

private theorem shift_mul {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) :
    A003961 (n*m) = A003961 n * A003961 m := by
  simp only [A003961, Nat.factorization_mul hn hm]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

/-- Append b binary ones to a word of a+1 ones and one zero. -/
private def word (a b : ℕ) := (2*(2^(a+1)-1)+1)*2^b-1

private theorem word_positive (a b : ℕ) : 0 < word a b := by
  have h1 : 1 < (2:ℕ)^(a+1) := one_lt_pow₀ (by decide) (by omega)
  have h2 : 0 < (2:ℕ)^b := by positivity
  have hmul := Nat.mul_le_mul_left (2*(2^(a+1)-1)+1) (show 1≤(2:ℕ)^b by omega)
  rw [Nat.mul_one] at hmul
  unfold word
  omega

private theorem word_succ (a b : ℕ) : word a (b+1) = 2*word a b+1 := by
  have h := word_positive a b
  dsimp [word] at *
  rw [pow_succ (2:ℕ) b, ← Nat.mul_assoc]
  omega

private theorem word_value (a b : ℕ) : word a b = 2^(a+b+1+1)-2^b-1 := by
  have ha : 0 < (2:ℕ)^(a+1) := by positivity
  have pos : 0 < (2:ℕ)^b := by positivity
  have key : (2*(2^(a+1)-1)+1)*2^b + 2^b = 2^(a+b+1+1) := by
    rw [show a+b+1+1=(a+1)+b+1 by omega, pow_succ (2:ℕ) ((a+1)+b), pow_add (2:ℕ) (a+1) b]
    have eqn : 2*(2^(a+1)-1)+1+1 = 2*2^(a+1) := by omega
    calc
      _ = (2*(2^(a+1)-1)+1+1)*2^b := by ring
      _ = _ := by rw [eqn]; ring
  unfold word
  omega

private theorem word_encode (a b : ℕ) :
    A163511 (word a b) = Nat.nth Nat.Prime b * Nat.nth Nat.Prime (a+b) := by
  induction b with
  | zero =>
    have ha : 1 < (2:ℕ)^(a+1) := one_lt_pow₀ (by decide) (by omega)
    have h : word a 0 = 2*(2^(a+1)-1) := by simp [word]
    rw [h, encode_double (by omega), encode_ones, Nat.nth_prime_zero_eq_two]
    simp
  | succ b ih =>
    rw [word_succ, encode_double_add_one (word_positive _ _).ne', ih,
      shift_mul (Nat.prime_nth_prime _).ne_zero (Nat.prime_nth_prime _).ne_zero,
      shift_prime (Nat.prime_nth_prime _), shift_prime (Nat.prime_nth_prime _),
      rank_nth, rank_nth]
    simp only [Nat.add_assoc]

theorem image_word (a b : ℕ) :
    A332214 (2^(a+b+1+1)-2^b-1) = A332211 (b+1) * A332211 (a+b+1) := by
  rw [← word_value, A332214, word_encode,
    relabel_mul (Nat.prime_nth_prime _).ne_zero (Nat.prime_nth_prime _).ne_zero,
    relabel_prime (Nat.prime_nth_prime _),relabel_prime (Nat.prime_nth_prime _),
    rank_nth,rank_nth]

private theorem small :
   ∀ t b : Fin 16, 1 ≤ b.val → b.val < t.val →
     table.getD (b.val+1) 0 * table.getD t.val 0 ≠ 2^(t.val+1)-2^b.val-1 := by
  decide +kernel

theorem one_zero_ne_fixed {a b : ℕ} (hb : 1 ≤ b) :
    A332214 (2^(a+b+1+1)-2^b-1) ≠ 2^(a+b+1+1)-2^b-1 := by
  rw [image_word]
  let t := a+b+1
  change A332211 (b+1)*A332211 t ≠ 2^(t+1)-2^b-1
  have ht : b < t := by dsimp [t]; omega
  by_cases early_t : t < 16
  · rw [early _ early_t, early _ (by omega : b+1 < 16)]
    exact small ⟨t,early_t⟩ ⟨b,by omega⟩ hb ht
  intro hf
  have hbt : (2:ℕ)^b < 2^t := Nat.pow_lt_pow_right (by decide) ht
  have hbp : 0 < (2:ℕ)^b := by positivity
  have hbp2 : 1 < (2:ℕ)^b := one_lt_pow₀ (by decide) (by omega)
  have hp2 : (2:ℕ)^(t+1) = 2^t*2 := pow_succ _ _
  have hw : 2^t ≤ (2:ℕ)^(t+1)-2^b-1 := by omega
  have hnotlow : ¬ (2^(b+1)-1).Prime := by
    intro hp
    rw [special_slot _ hp] at hf
    exact lower_mersenne_cannot_divide hb ht ⟨A332211 t,hf.symm⟩
  have hnothigh : ¬ (2^t-1).Prime := by
    intro hp
    rw [special_slot _ hp] at hf
    rcases perm_prime_or_zero (b+1) with p | z
    · have hlow := Nat.mul_le_mul_right (2^t-1) p.two_le
      omega
    · rw [z, zero_mul] at hf
      omega
  let k := t/2
  have hk : 8 ≤ k := by dsimp [k]; omega
  have htk : t ≤ 2*k+1 := by dsimp [k]; omega
  have hs := large_ordinary hk (by omega : b+1 ≤ 2*k+1) hnotlow
  have hl := large_ordinary hk htk hnothigh
  have hprod := Nat.mul_le_mul hs hl
  have he : (2:ℕ)^k * 2^k = 2^(2*k) := by rw [two_mul, pow_add]
  rw [he] at hprod
  have upper := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*k ≤ t by dsimp [k]; omega)
  have hstrict : 2^b+1 < (2:ℕ)^t := by
    have h₂ := Nat.pow_le_pow_right (by decide : 0<2) (show b+1 ≤ t by omega)
    have hnonunit : 1 < (2:ℕ)^b := one_lt_pow₀ (by decide) (by omega)
    rw [pow_succ] at h₂
    omega
  omega

end Fixed335431OneZero


namespace Fixed335431Semiprimes

open OMA.S_oeis_a335431 OMA.R_oeis_a335431_R1 Fixed335431OneZero
open scoped ArithmeticFunction.Omega

private def factorMap (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  n.factorization.prod fun p e => f p^e

private theorem map_mul (f : ℕ → ℕ) {n m : ℕ} (hn : n≠0) (hm : m≠0) :
    factorMap f (n*m) = factorMap f n * factorMap f m := by
  simp only [factorMap, Nat.factorization_mul hn hm]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

private theorem map_count (f : ℕ → ℕ) (primeOrZero : ∀ p : ℕ, p.Prime → (f p).Prime ∨ f p = 0)
    (n : ℕ) : n≠0 → factorMap f n ≠ 0 → Ω (factorMap f n) = Ω n := by
  induction n using Nat.recOnMul with
  | zero => simp
  | one => simp [factorMap]
  | prime p hp =>
    have hmap : factorMap f p=f p := by
      rw [factorMap, hp.factorization]
      simp [Finsupp.prod_single_index]
    rw [hmap]
    intro _ hn
    rw [ArithmeticFunction.cardFactors_apply_prime hp,
      ArithmeticFunction.cardFactors_apply_prime ((primeOrZero p hp).resolve_right hn)]
  | mul m n ih jh =>
    intro hmn hout
    have hm : m≠0 := left_ne_zero_of_mul hmn
    have hn : n≠0 := right_ne_zero_of_mul hmn
    rw [map_mul f hm hn] at hout ⊢
    have hm' := left_ne_zero_of_mul hout
    have hn' := right_ne_zero_of_mul hout
    rw [ArithmeticFunction.cardFactors_mul hm' hn',ArithmeticFunction.cardFactors_mul hm hn,
        ih hm hm', jh hn hn']

theorem encode_two_factor_input (n : ℕ) (hn : n≠0) (h : Ω (A163511 n)=2) :
    ∃ a b : ℕ, n = 2^(a+b+1+1)-2^b-1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hl : 1<n := by
      by_contra! small
      have eq : n=1 := by omega
      rw [eq, A163511, ArithmeticFunction.cardFactors_apply_prime Nat.prime_two] at h
      omega
    have pos : 0<n/2 := by omega
    have non := encode_ne_zero (n/2)
    by_cases even : n%2=0
    · have hd := encode_double pos.ne'
      rw [show 2*(n/2)=n by omega] at hd
      rw [hd,ArithmeticFunction.cardFactors_mul (by decide) non,
          ArithmeticFunction.cardFactors_apply_prime Nat.prime_two] at h
      obtain ⟨t, ht⟩ := Fixed335431.prime_output_word (n/2)
         (ArithmeticFunction.cardFactors_eq_one_iff_prime.mp (by omega))
      cases t with
      | zero => simp at ht; omega
      | succ t =>
        refine ⟨t,0,?_⟩
        have hv : 0 < (2:ℕ)^(t+1) := by positivity
        simp only [Nat.add_zero,pow_succ (2:ℕ) (t+1),pow_zero]
        omega
    · have hd := encode_double_add_one pos.ne'
      rw [show 2*(n/2)+1=n by omega] at hd
      rw [hd] at h
      have nonshift : A003961 (A163511 (n/2)) ≠ 0 := by
        rw [← hd]
        exact encode_ne_zero _
      have eq := map_count (fun p => Nat.nth Nat.Prime (Nat.primeCounting p))
        (fun p _ => Or.inl (Nat.prime_nth_prime _)) _ non nonshift
      change Ω (A003961 (A163511 (n/2))) = Ω (A163511 (n/2)) at eq
      obtain ⟨a,b,hh⟩ := ih (n/2) (by omega) pos.ne' (eq.symm.trans h)
      refine ⟨a,b+1,?_⟩
      have hb : (2:ℕ)^b < 2^(a+b+1+1) := Nat.pow_lt_pow_right (by decide) (by omega)
      rw [show a+(b+1)+1+1 = (a+b+1+1)+1 by omega, pow_succ _ (a+b+1+1),pow_succ _ b]
      omega

theorem no_odd_semiprime_fixed {n : ℕ} (hn : Odd n) (hΩ : Ω n=2) :
    A332214 n ≠ n := by
  intro hf
  have odd := Nat.odd_iff.mp hn
  have hn0 : n≠0 := by omega
  have hmap : A332212 (A163511 n) ≠ 0 := by
    change A332214 n≠0
    rw [hf]
    exact hn0
  have eq := map_count (fun p => A332211 (Nat.primeCounting p))
    (fun p _ => perm_prime_or_zero _) _ (encode_ne_zero n) hmap
  change Ω (A332214 n) = Ω (A163511 n) at eq
  rw [hf,hΩ] at eq
  obtain ⟨a,b,hw⟩ := encode_two_factor_input n hn0 eq.symm
  have hb : 1≤b := by
    by_contra! zero
    have hb0 : b=0 := by omega
    subst b
    have hp := pow_pos (by decide : 0<(2:ℕ)) (a+1)
    simp only [Nat.add_zero,pow_succ (2:ℕ) (a+1),pow_zero] at hw
    omega
  exact one_zero_ne_fixed (a:=a) hb (by simpa only [← hw] using hf)

end Fixed335431Semiprimes

theorem OMA.solution : OMA.R_oeis_a335431_R1_H2_R1.H1 := by
  intro n odd count
  exact Fixed335431Semiprimes.no_odd_semiprime_fixed odd count

#print axioms OMA.solution
