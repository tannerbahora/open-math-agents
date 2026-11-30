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

theorem mersenne_filter (k : ℕ) (hk : 1 ≤ k) :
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

namespace Fixed335431TwoZeros

/-- t one bits, with two missing positions b and c+1. -/
def twoWord (t b c : ℕ) := 2^(t+2)-2^(c+1)-2^b-1


end Fixed335431TwoZeros

namespace Fixed335431TwoZeros

open Fixed335431Table OMA.S_oeis_a335431
open scoped Classical

/-- Upper bounds for the ordinary labels at the finite transition lengths. -/
def smallCap (s : ℕ) : ℕ :=
  if s≤16 then 53 else if s≤17 then 59 else if s≤20 then 79 else if s≤25 then 103 else 256

private theorem ordinary_rank {s : ℕ} (hs : 16≤s) :
    ((Finset.Icc 1 (s-1)).filter (fun i => ¬ (2^i-1).Prime)).card ≤ s-4 := by
  classical
  let S := Finset.Icc 1 (s-1)
  let yes := fun i : ℕ => (2^i-1).Prime
  have sub : ({2,3,5} : Finset ℕ) ⊆ S.filter yes := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    all_goals
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_Icc.mpr ⟨by decide,by omega⟩,by decide⟩
  have card : 3 ≤ (S.filter yes).card := by simpa using Finset.card_le_card sub
  have sum := Finset.card_filter_add_card_filter_not (s:=S) (p:=yes)
  have size : S.card = s-1 := by simp [S]
  change (S.filter fun i => ¬yes i).card ≤ s-4
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem enough : ∀ s : Fin 50, 16≤s.val →
    s.val-4 < Nat.count eligible (smallCap s.val+1) := by decide +kernel

theorem small_ordinary {s : ℕ} (hs : 16≤s) (hu : s<50) (hn : ¬(2^s-1).Prime) :
    A332211 s ≤ smallCap s := by
  classical
  rw [A332211, if_neg hn,nth_eligible]
  apply Nat.le_of_lt_succ
  apply Nat.nth_lt_of_lt_count
  exact lt_of_le_of_lt (ordinary_rank hs) (enough ⟨s,hu⟩ hs)

private theorem growth (k : ℕ) (hk : 10≤k) : k*(6*k+10)+2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_left k hk]

private theorem prime_count (k : ℕ) (hk : 10≤k) : 6*k+7 ≤ Nat.primeCounting (2^k) := by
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
    _ ≤ (2*N)*(N^Nat.primeCounting N) := Nat.mul_le_mul (by omega) lcb
    _ = (2^k)^(Nat.primeCounting N+1)*2 := by dsimp only [N]; rw [pow_succ]; ring
    _ = _ := by rw [pow_succ (2:ℕ) (k*(Nat.primeCounting N+1)), pow_mul]
  have ex : N ≤ k*(Nat.primeCounting N+1)+1 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp
  have quad : k*(6*k+10)+2 ≤ N := growth _ hk
  change 6*k+7 ≤ Nat.primeCounting N
  by_contra! h
  have hm := Nat.mul_le_mul_left k (show Nat.primeCounting N + 1 ≤ 6*k+7 by omega)
  nlinarith

theorem five_ordinary {s k : ℕ} (hk : 10≤k) (hs : s≤5*k+4) (hn : ¬(2^s-1).Prime) :
    A332211 s ≤ 2^k := by
  classical
  let U := Finset.range (2^k+1)
  let P := U.filter Nat.Prime
  let split := fun p : ℕ => ∃ e : ℕ, p=2^e-1
  have partition := Finset.card_filter_add_card_filter_not (s:=P) (p:=split)
  have bad := Fixed335431Bounds.mersenne_filter k (by omega)
  have good := prime_count k hk
  change 6*k+7 ≤ Nat.count Nat.Prime (2^k+1) at good
  rw [Nat.count_eq_card_filter_range] at good
  have prime_card : 6*k+7 ≤ P.card := good
  dsimp only [P,U] at prime_card
  simp only [P,U,split,Finset.filter_filter] at partition
  have how : 5*k+5 ≤ Nat.count (fun p : ℕ => p.Prime ∧ ¬ ∃ e : ℕ, p=2^e-1) (2^k+1) := by
    rw [Nat.count_eq_card_filter_range]
    omega
  have he : (fun p : ℕ => p.Prime ∧ ¬ ∃ e : ℕ, p = 2^e-1) = eligible := by
    funext p
    apply propext
    rw [eligible,power_iff]
  simp only [he] at how
  rw [A332211,if_neg hn,nth_eligible]
  apply Nat.le_of_lt_succ
  apply Nat.nth_lt_of_lt_count
  have size : ((Finset.Icc 1 (s-1)).filter fun j => ¬(2^j-1).Prime).card ≤ s :=
    (Finset.card_filter_le _ _).trans (by simp)
  omega

/-- For a fixed word, the actual label must divide its value.
The highest slot is already known to be ordinary. -/
def finiteUpper (s t n : ℕ) : ℕ :=
  if s<16 then
    let v := table.getD s 0
    if v ∣ n then v else 0
  else if s<t ∧ (2^s-1)∣n then max (2^s-1) (smallCap s) else smallCap s

theorem finite_upper {s t n : ℕ} (hs : s≤t) (ht : t<50) (hd : A332211 s ∣ n)
    (top : ¬(2^t-1).Prime) : A332211 s ≤ finiteUpper s t n := by
  unfold finiteUpper
  split_ifs with small div special
  · rw [early s small]
  · exact (div (by simpa [early s small] using hd)).elim
  · by_cases hp : (2^s-1).Prime
    · rw [special_slot s hp]
      exact le_max_left _ _
    · exact (small_ordinary (by omega) (by omega) hp).trans (le_max_right _ _)
  · apply small_ordinary (by omega) (by omega)
    intro hp
    have elem := special_slot s hp
    apply special
    exact ⟨lt_of_le_of_ne hs (fun eq => top (eq ▸ hp)),elem ▸ hd⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem finite_three : ∀ t c b : Fin 50, 16≤t.val → 1≤b.val → b.val≤c.val → c.val<t.val →
    let n := twoWord t.val b.val c.val
    finiteUpper (b.val+1) t.val n * finiteUpper (c.val+1) t.val n * finiteUpper t.val t.val n < n := by
  decide +kernel

end Fixed335431TwoZeros

#print axioms Fixed335431TwoZeros.finite_three
