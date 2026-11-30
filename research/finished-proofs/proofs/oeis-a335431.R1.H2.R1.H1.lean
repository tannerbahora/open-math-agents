import OMAReductions.R_oeis_a335431_R1_H2_R1
import Mathlib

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
