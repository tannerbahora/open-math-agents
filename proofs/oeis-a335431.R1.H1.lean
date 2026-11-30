import OMAReductions.R_oeis_a335431_R1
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
