import Mathlib
namespace OeisA217703

/-- Sequence defined by $a(0)=1$, $a(1)=0$, and
$a(n+1) = 2n(n+1)a(n) - n^4 a(n-1)$ for $n > 0$. -/
def a : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | k + 2 =>
    let m : ℤ := k + 1
    (2 * m * (m + 1)) * a (k + 1) - (m ^ 4) * a k

theorem a_0 : a 0 = 1 := by rfl

theorem a_1 : a 1 = 0 := by rfl

theorem a_2 : a 2 = -1 := by rfl

theorem a_3 : a 3 = -12 := by rfl

theorem a_4 : a 4 = -207 := by rfl

/-- The polynomial $S_n(x)$ defined by $S_0(x) = 1$, $S_1(x) = x$, and
$S_{n+1}(x) = (x + 2n(n+1)) S_n(x) - n^4 S_{n-1}(x)$ for $n > 0$. -/
noncomputable def polyS : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => Polynomial.X
  | k + 2 =>
    let m : ℤ := k + 1
    (Polynomial.X + Polynomial.C (2 * m * (m + 1))) * polyS (k + 1) -
      Polynomial.C (m ^ 4) * polyS k


end OeisA217703
namespace Sun217703Arithmetic

/-- The error in the approximation at precision `2^(L+1)` determines
whether to leave the natural index in place or add exactly that power of two. -/
theorem exists_quadratic_lift (d : ℤ) (hd : Even d) (n L : ℕ) :
    ∃ r : ℕ, n ≤ r ∧ (2 : ℤ)^L ∣ (r : ℤ)*((r : ℤ)+1)+d := by
  have lift (k : ℕ) : ∃ r : ℕ, n ≤ r ∧ (2 : ℤ)^(k+1) ∣ (r : ℤ)*((r : ℤ)+1)+d := by
    induction k with
    | zero =>
      obtain ⟨v,hv⟩ := hd
      refine ⟨2*n, by omega, (n:ℤ)*(2*(n:ℤ)+1)+v, ?_⟩
      rw [hv]
      push_cast
      ring
    | succ k ih =>
      obtain ⟨r,hr,u,hu⟩ := ih
      rcases Int.even_or_odd u with ⟨v,hv⟩ | ⟨v,hv⟩
      · refine ⟨r,hr,v,?_⟩
        rw [hu,hv]
        simp only [pow_succ]
        ring
      · refine ⟨r+2^(k+1),hr.trans (Nat.le_add_right _ _),v+(r:ℤ)+1+(2:ℤ)^k,?_⟩
        rw [hv] at hu
        push_cast
        simp only [pow_succ] at hu ⊢
        linear_combination hu
  cases L with
  | zero => exact ⟨n, le_rfl, by simp⟩
  | succ k => exact lift k

theorem exists_quadratic_modEq (d : ℤ) (hd : Even d) (n L : ℕ) :
    ∃ r : ℕ, n ≤ r ∧ (r : ℤ)*((r : ℤ)+1) ≡ -d [ZMOD (2 : ℤ)^L] := by
  obtain ⟨r,hr,u,hu⟩ := exists_quadratic_lift d hd n L
  refine ⟨r,hr,Int.modEq_iff_dvd.mpr ⟨-u,?_⟩⟩
  linear_combination -hu

/-- Choose first k marked locations and then k more, or choose all 2k
locations before designating k of them. This also covers k>r. -/
theorem choose_pair_factor (r k : ℕ) :
    r.choose k * (r+k).choose k = (2*k).choose k * (r+k).choose (2*k) := by
  have h := Nat.choose_mul (n:=r+k) (k:=2*k) (s:=k) (by omega)
  rw [Nat.add_sub_cancel, show 2*k-k=k by omega] at h
  simpa only [Nat.mul_comm] using h.symm

theorem two_dvd_choose_pair (r k : ℕ) (hk : 0 < k) :
    2 ∣ r.choose k * (r+k).choose k := by
  rw [choose_pair_factor]
  exact dvd_mul_of_dvd_left (Nat.two_dvd_centralBinom_of_one_le hk) _

theorem two_dvd_int_choose_pair (r k : ℕ) (hk : 0 < k) :
    (2 : ℤ) ∣ (r.choose k : ℤ) * ((r+k).choose k : ℤ) := by
  exact_mod_cast two_dvd_choose_pair r k hk

end Sun217703Arithmetic

#print axioms Sun217703Arithmetic.exists_quadratic_modEq
#print axioms Sun217703Arithmetic.two_dvd_int_choose_pair

namespace Sun217703Arithmetic

/-- A positive integer times an odd integer cannot be divisible by the
next power of two above the exact two-adic factor of the integer. -/
theorem power_excluding_odd_multiples (A : ℕ) (hA : A ≠ 0) :
    ∃ L : ℕ, ∀ z : ℤ, Odd z → ¬ (2 : ℤ)^L ∣ (A : ℤ)*z := by
  obtain ⟨e,t,ht,eqA⟩ := Nat.exists_eq_pow_mul_and_not_dvd hA 2 (by decide)
  refine ⟨e+1, ?_⟩
  have oddt : Odd t := by
    rcases Nat.even_or_odd t with ⟨v,hv⟩ | h
    · exact (ht ⟨v, by omega⟩).elim
    · exact h
  obtain ⟨v,hv⟩ := oddt
  have odd_int : Odd (t : ℤ) := ⟨(v : ℤ), by exact_mod_cast hv⟩
  intro z hz hdiv
  obtain ⟨b,hb⟩ := hdiv
  have eqZ : (A : ℤ) = (2 : ℤ)^e * t := by exact_mod_cast eqA
  rw [eqZ, pow_succ] at hb
  have eq : (2 : ℤ)^e*((t : ℤ)*z) = (2 : ℤ)^e*(2*b) := by linear_combination hb
  have cancel := mul_left_cancel₀ (by positivity : (2 : ℤ)^e ≠ 0) eq
  obtain ⟨w,hw⟩ := odd_int.mul hz
  omega

end Sun217703Arithmetic

#print axioms Sun217703Arithmetic.power_excluding_odd_multiples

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
  · intro k hk
    have hkn := (mem_sdiff.mp hk).2
    simp only [mem_range] at hkn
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
  simp only [factor, sum_add_distrib]
  conv_lhs => rw [← sum_add_distrib]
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


namespace SunIntegerPolynomial
open OeisA217703 Finset

private theorem step_eval (x : ℤ) (k : ℕ) : (polyS (k+2)).eval x =
    (x+2*((k:ℤ)+1)*((k:ℤ)+2))*(polyS (k+1)).eval x -
    ((k:ℤ)+1)^4*(polyS k).eval x := by
  rw [polyS]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C]
  ring

theorem quadratic_value (n r : ℕ) :
    (polyS n).eval ((r:ℤ)*((r:ℤ)+1)+1) = (n.factorial:ℤ)^2*transform (G r) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [polyS, transform, G, bin]
  | one =>
    simp [polyS, transform, Finset.sum_range_succ, G, bin, Nat.choose_succ_succ']
    ring
  | more k h0 h1 =>
    rw [step_eval, h1, h0]
    have h := transform_recurrence ((r:ℤ)*((r:ℤ)+1)+1) (G r) (G_step r) k
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    linear_combination -((((k:ℤ)+1)*(k.factorial:ℤ))^2) * h

theorem transform_odd (n r : ℕ) : Odd (transform (G r) n) := by
  unfold transform
  rw [sum_range_succ']
  have h : (2:ℤ) ∣ ∑ k ∈ range n, bin n (k+1)*G r (k+1) := by
    apply dvd_sum
    intro k _
    exact dvd_mul_of_dvd_right (Sun217703Arithmetic.two_dvd_int_choose_pair r (k+1) (by omega)) _
  obtain ⟨a,ha⟩ := h
  refine ⟨a, ?_⟩
  rw [ha]
  simp [bin,G]

private theorem eval_modEq {m x y : ℤ} (h : x ≡ y [ZMOD m]) (n : ℕ) :
    (polyS n).eval x ≡ (polyS n).eval y [ZMOD m] := by
  induction n using Nat.twoStepInduction with
  | zero => simp [polyS]
  | one => simpa [polyS] using h
  | more k h0 h1 =>
    rw [step_eval, step_eval]
    exact ((h.add (Int.ModEq.refl _)).mul h1).sub ((Int.ModEq.refl _).mul h0)

theorem no_odd_integer_root (n : ℕ) (d : ℤ) (hd : Even d) : (polyS n).eval (1-d) ≠ 0 := by
  obtain ⟨L, no⟩ := Sun217703Arithmetic.power_excluding_odd_multiples (n.factorial^2) (by positivity)
  obtain ⟨r,_,hr⟩ := Sun217703Arithmetic.exists_quadratic_modEq d hd n L
  have hx : ((r:ℤ)*((r:ℤ)+1)+1) ≡ (1-d) [ZMOD (2:ℤ)^L] := by
    simpa [sub_eq_add_neg, add_comm] using hr.add (Int.ModEq.refl 1)
  have hval := eval_modEq hx n
  intro hz
  rw [quadratic_value,hz] at hval
  apply no (transform (G r) n) (transform_odd n r)
  simpa using Int.modEq_iff_dvd.mp hval

end SunIntegerPolynomial

#print axioms SunIntegerPolynomial.no_odd_integer_root

