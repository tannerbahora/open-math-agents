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

namespace Sun217703Powers
open OeisA217703

private theorem eval_step (x : ℤ) (k : ℕ) :
    (polyS (k+2)).eval x =
      (x+2*((k:ℤ)+1)*((k:ℤ)+2))*(polyS (k+1)).eval x -
        ((k:ℤ)+1)^4*(polyS k).eval x := by
  rw [polyS]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C]
  ring

private theorem outside (n : ℕ) (d : ℤ) (hn : 2 ≤ n)
    (hd : 4*((n:ℤ)-1)*n+2 ≤ d) : (polyS n).eval (1-d) ≠ 0 := by
  let f (j : ℕ) : ℤ := (-1)^j*(polyS j).eval (1-d)
  have recurrence (k : ℕ) : f (k+2) =
      (d-1-2*((k:ℤ)+1)*((k:ℤ)+2))*f (k+1) - ((k:ℤ)+1)^4*f k := by
    have signTwo : (-1:ℤ)^(k+2) = (-1:ℤ)^k := by rw [pow_succ, pow_succ]; ring
    have signOne : (-1:ℤ)^(k+1) = -((-1:ℤ)^k) := by rw [pow_succ]; ring
    dsimp only [f]
    rw [eval_step, signTwo, signOne]
    ring
  have hnz : (2:ℤ) ≤ n := by exact_mod_cast hn
  have hd2 : 2 ≤ d := by nlinarith [mul_nonneg (show 0 ≤ (n:ℤ)-1 by omega) (Int.natCast_nonneg n)]
  have aux : ∀ k : ℕ, k < n → 0 < f k ∧ ((k:ℤ)+1)^2*f k ≤ f (k+1) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [f, polyS]
      omega
    | succ k ih =>
      intro hk
      obtain ⟨positive, growth⟩ := ih (by omega)
      have hp : 0 < f (k+1) := lt_of_lt_of_le (mul_pos (sq_pos_of_pos (by positivity)) positive) growth
      have hkn : (k:ℤ)+2 ≤ n := by exact_mod_cast (show k+2 ≤ n by omega)
      have hu : 4*((k:ℤ)+1)*((k:ℤ)+2)+2 ≤ d := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hkn) (show 0 ≤ (n:ℤ)+(k:ℤ)+1 by positivity)]
      have hcomp : ((k:ℤ)+2)^2+((k:ℤ)+1)^2 ≤ d-1-2*((k:ℤ)+1)*((k:ℤ)+2) := by nlinarith
      have hm := mul_le_mul_of_nonneg_right hcomp hp.le
      have hg : ((k:ℤ)+1)^4*f k ≤ ((k:ℤ)+1)^2*f (k+1) := by
        calc _ = ((k:ℤ)+1)^2*(((k:ℤ)+1)^2*f k) := by ring
             _ ≤ _ := mul_le_mul_of_nonneg_left growth (sq_nonneg _)
      refine ⟨hp, ?_⟩
      change (((k+1:ℕ):ℤ)+1)^2*f (k+1) ≤ f (k+2)
      rw [recurrence]
      push_cast
      nlinarith only [hm, hg]
  obtain ⟨hpos, hineq⟩ := aux (n-1) (by omega)
  have hp : 0 < f ((n-1)+1) := lt_of_lt_of_le (mul_pos (sq_pos_of_pos (by positivity)) hpos) hineq
  rw [show n-1+1=n by omega] at hp
  intro hz
  simp [f, hz] at hp

private theorem even_index_odd (z : ℤ) (k : ℕ) :
    Odd ((polyS (2*k)).eval (2*z)) := by
  induction k with
  | zero => simp [polyS]
  | succ k ih =>
    obtain ⟨b, hb⟩ := ih
    rw [show 2*(k+1)=2*k+2 by omega, eval_step, hb]
    let a : ℤ := 8*(k:ℤ)^4+16*(k:ℤ)^3+12*(k:ℤ)^2+4*(k:ℤ)
    refine ⟨(z+(2*(k:ℤ)+1)*(2*(k:ℤ)+2))*(polyS (2*k+1)).eval (2*z) -
      (a*(2*b+1)+b+1), ?_⟩
    dsimp [a]
    push_cast
    ring

/-- The unit of an odd integer provides a Bézout identity with 2. -/
private theorem cancel_two_power (s : ℕ) {x y : ℤ} (hy : Odd y)
    (h : (2:ℤ)^s ∣ x*y) : (2:ℤ)^s ∣ x := by
  obtain ⟨b,hb⟩ := hy
  have cop : IsCoprime (2:ℤ) y := ⟨-b,1,by rw [hb]; ring⟩
  exact (show IsCoprime ((2:ℤ)^s) y from cop.pow_left).dvd_of_dvd_mul_right h

private theorem even_value {m : ℕ} {d : ℤ} (hm : Even m) (hd : Odd d) :
    Odd ((polyS m).eval (1-d)) := by
  obtain ⟨k,hk⟩ := hm
  obtain ⟨t,ht⟩ := hd
  rw [show m=2*k by omega, show 1-d=2*(-t) by omega]
  exact even_index_odd (-t) k

/-- At a root the product on the left has the integral fourth-power factor on the right. -/
private theorem root_relation {m : ℕ} {x : ℤ} (hm : 0 < m)
    (h : (polyS (m+1)).eval x = 0) :
    (x+2*(m:ℤ)*((m:ℤ)+1))*(polyS m).eval x =
      (m:ℤ)^4*(polyS (m-1)).eval x := by
  cases m with
  | zero => omega
  | succ k =>
    have rel := eval_step x k
    rw [h] at rel
    push_cast
    linarith

private theorem root_mod_sixteen {m : ℕ} {d : ℤ} (hm : 0 < m) (he : Even m) (hd : Odd d)
    (h : (polyS (m+1)).eval (1-d) = 0) : (16:ℤ) ∣ 1-d+2*(m:ℤ)*((m:ℤ)+1) := by
  have rel := root_relation hm h
  have div : (16:ℤ) ∣ (1-d+2*(m:ℤ)*((m:ℤ)+1))*(polyS m).eval (1-d) := by
    rw [rel]
    obtain ⟨k,hk⟩ := he
    refine ⟨(k:ℤ)^4*(polyS (m-1)).eval (1-d), ?_⟩
    have em : (m:ℤ) = 2*(k:ℤ) := by exact_mod_cast (by omega : m=2*k)
    rw [em]
    ring
  exact cancel_two_power 4 (even_value he hd) div

theorem even_degree_odd_parameter {m : ℕ} {d : ℤ} (hm : Even m) (hd : Odd d) :
    (polyS m).eval (1-d) ≠ 0 := by
  obtain ⟨w,hw⟩ := even_value hm hd
  omega

/-- A large enough two-power in m^4 pins a hypothetical odd parameter
to the exact center; the two-level descent contradicts divisibility by 16. -/
theorem nonzero_large_two_part {m s : ℕ} {d : ℤ} (hm : 4 ≤ m) (he : Even m)
    (hd : 0 < d) (odd : Odd d) (div : (2:ℤ)^s ∣ (m:ℤ)^4)
    (large : 1+2*(m:ℤ)*((m:ℤ)+1) ≤ (2:ℤ)^s) :
    (polyS (m+1)).eval (1-d) ≠ 0 := by
  intro root
  have hM : (4:ℤ) ≤ m := by exact_mod_cast hm
  have bound : d < 4*(m:ℤ)*((m:ℤ)+1)+2 := by
    by_contra! beyond
    apply (outside (m+1) d (by omega) ?_) root
    push_cast
    nlinarith
  have rel := root_relation (by omega : 0 < m) root
  let c : ℤ := 1-d+2*(m:ℤ)*((m:ℤ)+1)
  have muldiv : (2:ℤ)^s ∣ c*(polyS m).eval (1-d) := by
    change (2:ℤ)^s ∣ (1-d+2*(m:ℤ)*((m:ℤ)+1))*(polyS m).eval (1-d)
    rw [rel]
    exact dvd_mul_of_dvd_left div _
  obtain ⟨q,hq⟩ := cancel_two_power s (even_value he odd) muldiv
  have center : c = 0 := by
    have ppos : 0 ≤ (2:ℤ)^s := by positivity
    rcases lt_trichotomy q 0 with lt | eq | gt
    · have hq' := mul_le_mul_of_nonneg_left (show q ≤ -1 by omega) ppos
      dsimp [c] at hq ⊢
      nlinarith
    · simpa [eq] using hq
    · have hq' := mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) ppos
      dsimp [c] at hq ⊢
      nlinarith
  have upper : d = 1+2*(m:ℤ)*((m:ℤ)+1) := by
    dsimp [c] at center
    linarith
  have prev : (polyS (m-1)).eval (1-d) = 0 := by
    change c*(polyS m).eval (1-d) = _ at rel
    rw [center,zero_mul] at rel
    exact (mul_eq_zero.mp rel.symm).resolve_left (by positivity)
  obtain ⟨k,hk⟩ := he
  have lowerEven : Even (m-2) := ⟨k-1, by omega⟩
  have lowerRoot : (polyS ((m-2)+1)).eval (1-d) = 0 := by
    rwa [show (m-2)+1=m-1 by omega]
  obtain ⟨t,ht⟩ := root_mod_sixteen (by omega : 0 < m-2) lowerEven odd lowerRoot
  have castSub : ((m-2:ℕ):ℤ) = (m:ℤ)-2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ m)] <;> norm_num
  rw [castSub,upper] at ht
  have absurd : (4:ℤ)-8*(m:ℤ) = 16*t := by linear_combination ht
  omega

/-- Every degree 2^s+1 with s≥2 is covered. -/
theorem power_of_two_degree {s : ℕ} (hs : 2 ≤ s) {d : ℤ} (hd : 0 < d) (odd : Odd d) :
    (polyS (2^s+1)).eval (1-d) ≠ 0 := by
  let m : ℕ := 2^s
  have hm : 4 ≤ m := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hs
  have evenM : Even m := by
    obtain ⟨j,hj⟩ : ∃ j, s=j+1 := ⟨s-1,by omega⟩
    exact ⟨2^j,by dsimp [m]; rw [hj,pow_succ]; ring⟩
  have exactPow : (2:ℤ)^(s*4) = (m:ℤ)^4 := by
    dsimp [m]
    push_cast
    rw [pow_mul]
  have hMz : (4:ℤ) ≤ m := by exact_mod_cast hm
  have sq : (16:ℤ) ≤ (m:ℤ)^2 := by
    nlinarith [mul_nonneg (by omega : 0 ≤ (m:ℤ)-4) (by omega : 0 ≤ (m:ℤ)+4)]
  have enough : 1+2*(m:ℤ)*((m:ℤ)+1) ≤ (m:ℤ)^4 := by
    nlinarith [mul_nonneg (by omega : 0 ≤ (m:ℤ)^2-16) (sq_nonneg (m:ℤ)),
      mul_nonneg (by omega : 0 ≤ (m:ℤ)-1) (by positivity : 0 ≤ (m:ℤ))]
  exact nonzero_large_two_part (s:=s*4) hm evenM hd odd (by rw [exactPow]) (by rw [exactPow]; exact enough)

end Sun217703Powers

namespace Sun217703Positive
open OeisA217703

private theorem eval_step (x : ℤ) (k : ℕ) :
    (polyS (k+2)).eval x =
      (x+2*((k:ℤ)+1)*((k:ℤ)+2))*(polyS (k+1)).eval x -
        ((k:ℤ)+1)^4*(polyS k).eval x := by
  rw [polyS]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C]
  ring

/-- Every polynomial from the recurrence is positive at every integer x≥1.
Its next value is at least (n+1)^2 times the preceding value. -/
theorem positive_growth (x : ℤ) (hx : 1 ≤ x) (n : ℕ) :
    0 < (polyS n).eval x ∧
      ((n:ℤ)+1)^2*(polyS n).eval x ≤ (polyS (n+1)).eval x := by
  induction n with
  | zero => simpa [polyS] using hx
  | succ n ih =>
    obtain ⟨hp,hg⟩ := ih
    have hnext : 0 < (polyS (n+1)).eval x :=
      lt_of_lt_of_le (mul_pos (sq_pos_of_pos (by positivity)) hp) hg
    have prev : ((n:ℤ)+1)^4*(polyS n).eval x ≤ ((n:ℤ)+1)^2*(polyS (n+1)).eval x := by
      calc _ = ((n:ℤ)+1)^2*(((n:ℤ)+1)^2*(polyS n).eval x) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left hg (sq_nonneg _)
    have rest := mul_nonneg (sub_nonneg.mpr hx) hnext.le
    refine ⟨hnext, ?_⟩
    rw [eval_step]
    push_cast
    nlinarith only [prev,rest]

theorem nonzero_nonpositive_parameter (n : ℕ) {d : ℤ} (hd : d ≤ 0) :
    (polyS n).eval (1-d) ≠ 0 :=
  (positive_growth (1-d) (by omega) n).1.ne'

end Sun217703Positive

namespace SunIntegerPolynomial
open OeisA217703
theorem even_degree_nonzero (n : ℕ) (hn : Even n) (d : ℤ) : (polyS n).eval (1-d) ≠ 0 := by
  rcases Int.even_or_odd d with ed | od
  · exact no_odd_integer_root n d ed
  · exact Sun217703Powers.even_degree_odd_parameter hn od
theorem power_degree_nonzero (s : ℕ) (hs : 2 ≤ s) (d : ℤ) : (polyS (2^s+1)).eval (1-d) ≠ 0 := by
  rcases Int.even_or_odd d with ed | od
  · exact no_odd_integer_root _ d ed
  · by_cases pos : 0 < d
    · exact Sun217703Powers.power_of_two_degree hs pos od
    · exact Sun217703Positive.nonzero_nonpositive_parameter _ (by omega)
theorem odd_input_valuation (n e : ℕ) (d : ℤ) (hd : Even d) (he : (2:ℤ)^e ∣ (n.factorial:ℤ)^2) :
    (polyS n).eval (1-d) ≡ (n.factorial:ℤ)^2 [ZMOD (2:ℤ)^(e+1)] := by
  obtain ⟨r,_,hr⟩ := Sun217703Arithmetic.exists_quadratic_modEq d hd n (e+1)
  have hx : (r:ℤ)*((r:ℤ)+1)+1 ≡ (1-d) [ZMOD (2:ℤ)^(e+1)] := by
    simpa [sub_eq_add_neg,add_comm] using hr.add (Int.ModEq.refl 1)
  have hval := eval_modEq hx n
  rw [quadratic_value] at hval
  apply hval.symm.trans
  obtain ⟨u,hu⟩ := he
  obtain ⟨t,ht⟩ := transform_odd n r
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-(u*t), by rw [hu,ht,pow_succ]; ring⟩
end SunIntegerPolynomial
#print axioms SunIntegerPolynomial.no_odd_integer_root
#print axioms SunIntegerPolynomial.odd_input_valuation
#print axioms SunIntegerPolynomial.even_degree_nonzero
#print axioms SunIntegerPolynomial.power_degree_nonzero
