import Mathlib

namespace SunIntegerPolynomial
open Finset
private def bin (n k : ℕ) : ℤ := n.choose k
private def transform (u : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ range (n+1), bin n k * u k

private lemma bin_pascal (n k : ℕ) : bin (n+1) (k+1) = bin n k + bin n (k+1) := by
  simp [bin, Nat.choose_succ_succ', Nat.cast_add]

private lemma bin_next (n k : ℕ) : ((k:ℤ)+1) * bin n (k+1) = ((n:ℤ)-k) * bin n k := by
  by_cases h : k ≤ n
  · have hh := Nat.choose_succ_right_eq n k
    have hz := congrArg (fun x : ℕ => (x:ℤ)) hh
    push_cast [Nat.cast_sub h] at hz
    dsimp [bin]
    linear_combination hz
  · rw [show bin n k = 0 by simp [bin, Nat.choose_eq_zero_of_lt (by omega : n<k)],
        show bin n (k+1) = 0 by simp [bin, Nat.choose_eq_zero_of_lt (by omega : n<k+1)]]
    ring

private lemma bin_prev (n k : ℕ) : ((n:ℤ)+1) * bin n k = ((n:ℤ)+1-k) * bin (n+1) k := by
  by_cases h : k ≤ n+1
  · have hz := congrArg (fun x : ℕ => (x:ℤ)) (Nat.choose_mul_succ_eq n k)
    push_cast [Nat.cast_sub h] at hz
    dsimp [bin]
    linear_combination hz
  · simp [bin, Nat.choose_eq_zero_of_lt (by omega : n<k), Nat.choose_eq_zero_of_lt (by omega : n+1<k)]

private lemma coeff_succ (n k : ℕ) :
    ((n:ℤ)+2)^2 * bin (n+2) (k+1) + ((n:ℤ)+1)^2 * bin n (k+1) =
      ((k:ℤ)+1)^2 * bin (n+1) k +
      (((k:ℤ)+1)*((k:ℤ)+2)+1+2*((n:ℤ)+1)*((n:ℤ)+2)) * bin (n+1) (k+1) := by
  rw [bin_pascal (n+1) k]
  have h := bin_next (n+1) k
  have j := bin_prev n (k+1)
  push_cast at h j
  linear_combination -((n:ℤ)+k+3)*h + ((n:ℤ)+1)*j

private lemma coeff_zero (n : ℕ) :
    ((n:ℤ)+2)^2*bin (n+2) 0 + ((n:ℤ)+1)^2*bin n 0 =
      (1+2*((n:ℤ)+1)*((n:ℤ)+2))*bin (n+1) 0 := by simp [bin]; ring

private lemma extend (u : ℕ → ℤ) (n N : ℕ) (h : n ≤ N) :
    transform u n = ∑ k ∈ range (N+1), bin n k * u k := by
  unfold transform
  apply sum_subset_zero_on_sdiff (range_mono (by omega)) _ _
  · intro k hk hkn
    simp only [mem_range] at hk hkn
    simp [bin, Nat.choose_eq_zero_of_lt (by omega : n < k)]
  · intro k hk
    rfl

theorem transform_recurrence (X : ℤ) (u : ℕ → ℤ)
    (hu : ∀ k : ℕ, ((k:ℤ)+1)^2 * u (k+1) = (X-1-(k:ℤ)*((k:ℤ)+1))*u k) (n : ℕ) :
    ((n:ℤ)+2)^2*transform u (n+2) + ((n:ℤ)+1)^2*transform u n =
      (X+2*((n:ℤ)+1)*((n:ℤ)+2))*transform u (n+1) := by
  let K (k : ℕ) : ℤ := ((k:ℤ)*((k:ℤ)+1)+1+2*((n:ℤ)+1)*((n:ℤ)+2))*bin (n+1) k*u k
  let B (k : ℕ) : ℤ := bin (n+1) k * (((k:ℤ)+1)^2*u (k+1))
  have factor (k : ℕ) : (X+2*((n:ℤ)+1)*((n:ℤ)+2))*(bin (n+1) k*u k) = B k + K k := by
    dsimp only [B,K]
    rw [hu]
    ring
  have hzero : K (n+2) = 0 := by
    simp [K, bin, Nat.choose_eq_zero_of_lt (by omega : n+1<n+2)]
  rw [extend u n (n+2) (by omega)]
  unfold transform
  simp only [mul_sum]
  rw [← sum_add_distrib]
  simp only [factor, sum_add_distrib]
  rw [sum_range_succ' (fun k => ((n:ℤ)+2)^2*(bin (n+2) k*u k) + ((n:ℤ)+1)^2*(bin n k*u k))]
  have co (k : ℕ) : ((n:ℤ)+2)^2*(bin (n+2) (k+1)*u (k+1)) + ((n:ℤ)+1)^2*(bin n (k+1)*u (k+1)) = B k + K (k+1) := by
    dsimp only [B, K]
    push_cast
    linear_combination u (k+1) * coeff_succ n k
  simp only [co, sum_add_distrib]
  have c0 : ((n:ℤ)+2)^2*(bin (n+2) 0*u 0) + ((n:ℤ)+1)^2*(bin n 0*u 0) = K 0 := by
    dsimp only [K]
    push_cast
    linear_combination u 0 * coeff_zero n
  rw [c0]
  have aux := sum_range_succ' K (n+2)
  have tail := sum_range_succ K (n+2)
  rw [hzero,add_zero] at tail
  linarith

private def G (r k : ℕ) : ℤ := bin r k * bin (r+k) k

private theorem G_step (r k : ℕ) :
    ((k:ℤ)+1)^2 * G r (k+1) =
      (((r:ℤ)*((r:ℤ)+1)+1)-1-(k:ℤ)*((k:ℤ)+1))*G r k := by
  have h := bin_next r k
  have t := congrArg (fun a : ℕ => (a:ℤ)) (Nat.add_one_mul_choose_eq (r+k) k)
  push_cast at t
  change ((r:ℤ)+k+1)*bin (r+k) k = bin (r+k+1) (k+1)*((k:ℤ)+1) at t
  change ((k:ℤ)+1)^2 * (bin r (k+1) * bin (r+k+1) (k+1)) = _
  dsimp only [G]
  calc
    _ = (((k:ℤ)+1)*bin r (k+1)) * (bin (r+k+1) (k+1)*((k:ℤ)+1)) := by ring
    _ = _ := by rw [h, ←t]; ring

end SunIntegerPolynomial
#print axioms SunIntegerPolynomial.transform_recurrence

