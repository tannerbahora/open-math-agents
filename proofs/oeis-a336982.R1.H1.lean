import OMAReductions.R_oeis_a336982_R1
import Mathlib

/-! Seven never divides the reduced denominator of Sun's sequence A336982.
A coefficient estimate for quadratic polynomial powers measures the number
of base-seven digits equal to three. It controls the two trinomial factors
at precisely the indices where division by a power of seven is required. -/

namespace A336982Seven
open OMA.S_oeis_a336982 Polynomial


noncomputable def weight (k : ℕ) : ℤ :=
  (540*(k:ℤ)+137) * k.centralBinom * T k 2 81 * T k 14 81

noncomputable def numerator (m : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (m+1), 3136^(m-k)*weight k

theorem numerator_rec (m : ℕ) : numerator (m+1) = 3136*numerator m + weight (m+1) := by
  unfold numerator
  rw [Finset.sum_range_succ, Finset.mul_sum]
  simp only [Nat.sub_self, pow_zero, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hle := Finset.mem_range.mp hk
  rw [show m+1-k = m-k+1 by omega, pow_succ]
  ring

def denominator (m : ℕ) : ℤ := 2*((m:ℤ)+1)*(m+1).centralBinom

theorem ratio (m : ℕ) : a (m+1) = (numerator m : ℚ)/(denominator m : ℚ) := by
  unfold a numerator denominator weight Nat.centralBinom
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem trinomial_pos (n : ℕ) (b : ℤ) (hb : 0 < b) : 0 < T n b 81 := by
  let F : ℕ[X] := X^2 + C b.toNat * X + C 81
  have coeff_one : F.coeff 1 = b.toNat := by
    simp [F, coeff_X_pow]
  have pos : ∀ k : ℕ, 0 < (F^k).coeff k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, coeff_mul]
      have one_term : 0 < (F^k).coeff k * F.coeff 1 := by
        rw [coeff_one]
        exact Nat.mul_pos ih (by omega)
      exact one_term.trans_le (Finset.single_le_sum
        (f := fun ij : ℕ × ℕ => (F^k).coeff ij.1 * F.coeff ij.2)
        (fun _ _ => Nat.zero_le _) (show (k,1) ∈ Finset.HasAntidiagonal.antidiagonal k.succ by simp))
  have mapF : F.map (Nat.castRingHom ℤ) = X^2 + C b * X + C 81 := by
    simp only [F, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X]
    rw [show (Nat.castRingHom ℤ) b.toNat = b from Int.toNat_of_nonneg hb.le]
    rfl
  have hc : ((F.map (Nat.castRingHom ℤ))^n).coeff n = (((F^n).coeff n : ℕ):ℤ) := by
    rw [← Polynomial.map_pow, coeff_map]
    rfl
  rw [T, ← mapF, hc]
  exact_mod_cast pos n

theorem weight_pos (n : ℕ) : 0 < weight n := by
  have h₂ := trinomial_pos n 2 (by decide)
  have h₁₄ := trinomial_pos n 14 (by decide)
  have hc : (0:ℤ) < (n.centralBinom:ℤ) := by exact_mod_cast Nat.centralBinom_pos n
  unfold weight
  positivity

theorem numerator_pos (m : ℕ) : 0 < numerator m := by
  induction m with
  | zero => simpa [numerator] using weight_pos 0
  | succ m ih =>
    rw [numerator_rec]
    have hp := weight_pos (m+1)
    positivity

theorem denominator_pos (m : ℕ) : 0 < denominator m := by
  have hc : (0:ℤ) < ((m+1).centralBinom:ℤ) := by exact_mod_cast Nat.centralBinom_pos (m+1)
  unfold denominator
  positivity


end A336982Seven

namespace A336982Seven

/-- Descend from an earlier integral term through the r-1 indices preceding a
denominator divisible by 7^r. B j denotes the valuation at index n-j. -/
theorem backward_bound (B : ℕ → ℤ) (r : ℕ) (hr : 0 < r)
    (base : 0 ≤ B (r-1))
    (step : ∀ j : ℕ, 0 < j → j < r →
      min (2+B j) ((r:ℤ)-(j:ℤ)) ≤ (padicValNat 7 j : ℤ) + B (j-1)) :
    (r:ℤ)-1 ≤ B 0 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have ind : ∀ t : ℕ, t ≤ r-1 →
      (r:ℤ)-1-2*((r-1-t : ℕ):ℤ)+(padicValNat 7 (r-1-t).factorial : ℤ) ≤
        B (r-1-t) := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      have h := padicValNat_factorial_le 7 (r-1)
      omega
    | succ t ih =>
      intro ht
      let j := r-1-t
      have hj : 0 < j := by dsimp [j]; omega
      have hjr : j < r := by dsimp [j]; omega
      have hprev := ih (by omega)
      change (r:ℤ)-1-2*(j:ℤ)+(padicValNat 7 j.factorial:ℤ) ≤ B j at hprev
      have hsmall := padicValNat_factorial_lt_of_ne_zero 7 hj.ne'
      have hfac : padicValNat 7 j.factorial =
          padicValNat 7 j + padicValNat 7 (j-1).factorial := by
        obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
        rw [hs, Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
        rfl
      have hstep := step j hj hjr
      have hmin : (r:ℤ)+1-2*(j:ℤ)+(padicValNat 7 j.factorial:ℤ) ≤
          min (2+B j) ((r:ℤ)-(j:ℤ)) := le_min (by omega) (by omega)
      have h := hmin.trans hstep
      rw [show r-1-t.succ = j-1 by dsimp [j]; omega]
      omega
  have h := ind (r-1) le_rfl
  simpa using h


def threes (n : ℕ) := (Nat.digits 7 n).count 3

theorem threes_rec (n : ℕ) : threes n =
    threes (n/7) + (if n%7 = 3 then 1 else 0) := by
  by_cases hn : n = 0
  · subst n; simp [threes]
  · unfold threes
    rw [Nat.digits_of_two_le_of_pos (by decide) (Nat.pos_of_ne_zero hn)]
    by_cases h : n%7=3 <;> simp [h]

/-- If 7^r divides 2n+1, subtracting j leaves at least r-j digits equal to
three. Dividing the decremented integer by seven costs at most j-1 units of
the decrement, which avoids an explicit expansion of 7^r. -/
theorem threes_before (r n j : ℕ) (h : 7^r ∣ 2*n+1) : r ≤ threes (n-j)+j := by
  induction r generalizing n j with
  | zero => omega
  | succ r ih =>
    have h7 : 7 ∣ 2*n+1 := (dvd_pow_self 7 (Nat.succ_ne_zero r)).trans h
    have hn : n = 7*(n/7)+3 := by omega
    obtain ⟨w,hw⟩ := h
    have hw' : 2*n+1 = 7*(7^r*w) := by rw [hw,pow_succ]; ring
    have hsmall : 7^r ∣ 2*(n/7)+1 := ⟨w,by omega⟩
    cases j with
    | zero =>
      have hh := ih (n/7) 0 hsmall
      simp only [Nat.sub_zero, Nat.add_zero] at hh ⊢
      rw [threes_rec n, if_pos (by omega : n%7=3)]
      omega
    | succ j =>
      let d := (j+4)/7
      have hd : d ≤ j := by dsimp [d]; omega
      have he : (n-(j+1))/7 = n/7-d := by dsimp [d]; omega
      have hh := ih (n/7) d hsmall
      have hm := threes_rec (n-(j+1))
      rw [he] at hm
      omega

theorem seven_val_before (n r j : ℕ) (hj : 0 < j) (hjn : j ≤ n) (hjr : j < r)
    (hr : padicValNat 7 (2*n+1) = r) :
    padicValNat 7 (2*(n-j)+1) = padicValNat 7 j := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have ht : padicValNat 7 2 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv : padicValNat 7 (2*j) = padicValNat 7 j := by
    rw [padicValNat.mul (by decide) hj.ne', ht, zero_add]
  have hb : padicValNat 7 j ≤ j := (padicValNat_le_nat_log j).trans (Nat.log_le_self 7 j)
  let a : ℚ := -(↑(2*j : ℕ) : ℚ)
  let b : ℚ := ↑(2*n+1 : ℕ)
  have ha : a ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast Nat.mul_ne_zero (by decide : 2 ≠ 0) hj.ne')
  have hbp : b ≠ 0 := by dsimp [b]; positivity
  have hs : a+b = ↑(2*(n-j)+1 : ℕ) := by
    dsimp [a,b]
    push_cast [Nat.cast_sub hjn]
    ring
  have hsn : a+b ≠ 0 := by rw [hs]; positivity
  have hlt : padicValRat 7 a < padicValRat 7 b := by
    dsimp [a,b]
    rw [padicValRat.neg, padicValRat.of_nat, padicValRat.of_nat, hv, hr]
    omega
  have he := padicValRat.add_eq_of_lt hsn ha hbp hlt
  rw [hs, padicValRat.of_nat] at he
  dsimp [a] at he
  rw [padicValRat.neg, padicValRat.of_nat, hv] at he
  exact_mod_cast he


private theorem linear_le_pow (r : ℕ) : 2*r+1 ≤ 7^r := by
  induction r with
  | zero => decide
  | succ r ih => rw [pow_succ]; omega

/-- A sequence with the indicated base-seven digit gains and recurrence is
integral at seven at every positive index. -/
theorem integrality_of_step (v w : ℕ → ℤ)
    (base : 0 ≤ v 1)
    (weights : ∀ n, (threes n : ℤ) ≤ w n)
    (step : ∀ n : ℕ, 0 < n → min (2 + v n) (w n) ≤
      (padicValNat 7 (2*n+1) : ℤ) + v (n+1)) :
    ∀ n : ℕ, 0 < n → 0 ≤ v n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    change 0 ≤ v (m+1)
    by_cases hm : m = 0
    · simpa [hm] using base
    let r := padicValNat 7 (2*m+1)
    have hpow : 7^r ∣ 2*m+1 := pow_padicValNat_dvd
    have hrm : r ≤ m := by
      have h₁ := Nat.le_of_dvd (by omega : 0 < 2*m+1) hpow
      have h₂ := linear_le_pow r
      omega
    have w₀ := weights m
    have w₁ := threes_before r m 0 hpow
    simp only [Nat.sub_zero, Nat.add_zero] at w₁
    have hrw : (r:ℤ) ≤ w m := by omega
    have actual := step m (by omega)
    change min (2+v m) (w m) ≤ (r:ℤ)+v (m+1) at actual
    by_cases hr : r = 0
    · have hvm := ih m (by omega) (by omega)
      have hgood : (r:ℤ) ≤ min (2+v m) (w m) := le_min (by omega) hrw
      omega
    · have start : 0 ≤ v (m-(r-1)) := ih _ (by omega) (by omega)
      have endval := backward_bound (fun j => v (m-j)) r (by omega) start (by
        intro j hj hjr
        have hjm : j ≤ m := by omega
        have hv := seven_val_before m r j hj hjm hjr rfl
        have h := step (m-j) (by omega)
        rw [hv, ← show m-(j-1)=m-j+1 by omega] at h
        have wt := weights (m-j)
        have ds := threes_before r m j hpow
        exact (min_le_min_left _ (by omega : (r:ℤ)-(j:ℤ) ≤ w (m-j))).trans h)
      simp only [Nat.sub_zero] at endval
      have hgood : (r:ℤ) ≤ min (2+v m) (w m) := le_min (by omega) hrw
      omega

end A336982Seven

namespace A336982Seven
open OMA.R_oeis_a336982_R1 OMA.S_oeis_a336982

noncomputable def scaled (n : ℕ) : ℚ := 4 * a n
noncomputable def trinomials (n : ℕ) : ℤ := T n 2 81 * T n 14 81

theorem scaled_one : scaled 1 = 137 := by
  norm_num [scaled, a, T, Nat.choose]

theorem scaled_ne_zero (n : ℕ) (hn : 0 < n) : scaled n ≠ 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [scaled, ratio]
  apply mul_ne_zero (by norm_num)
  apply div_ne_zero
  · exact_mod_cast (numerator_pos m).ne'
  · exact_mod_cast (denominator_pos m).ne'

theorem trinomials_ne_zero (n : ℕ) : trinomials n ≠ 0 :=
  mul_ne_zero (trinomial_pos n 2 (by decide)).ne'
    (trinomial_pos n 14 (by decide)).ne'

theorem scaled_step (n : ℕ) (hn : 0 < n) :
    ((2*n+1 : ℕ) : ℚ) * scaled (n+1) =
      1568 * (n:ℚ) * scaled n + ((540*n+137 : ℕ):ℚ) * (trinomials n : ℚ) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hd : (denominator (m+1):ℚ) =
      4 * (2*((m:ℚ)+1)+1) * ↑(m+1).centralBinom := by
    have h : (((m+1:ℕ):ℚ)+1)*↑(m+1+1).centralBinom =
        2*(2*((m+1:ℕ):ℚ)+1)*↑(m+1).centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ (m+1)
    unfold denominator
    push_cast at h ⊢
    linear_combination 2*h
  have hc : ((m+1).centralBinom : ℚ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero (m+1)
  simp only [Nat.succ_eq_add_one, scaled, ratio]
  rw [hd, numerator_rec]
  simp only [weight, trinomials, denominator]
  push_cast
  field_simp [hc, show (m:ℚ)+1 ≠ 0 by positivity, show 2*((m:ℚ)+1)+1 ≠ 0 by positivity]
  ring

theorem valuation_step (n : ℕ) (hn : 0 < n) :
    min (2 + padicValRat 7 (scaled n)) (padicValInt 7 (trinomials n) : ℤ) ≤
      (padicValNat 7 (2*n+1) : ℤ) + padicValRat 7 (scaled (n+1)) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h := scaled_step n hn
  have hs : ((2*n+1 : ℕ) : ℚ) ≠ 0 := by positivity
  have ht : ((540*n+137 : ℕ) : ℚ) ≠ 0 := by positivity
  have hq : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hu : (trinomials n : ℚ) ≠ 0 := by exact_mod_cast trinomials_ne_zero n
  have hsum := padicValRat.min_le_padicValRat_add (p := 7)
    (h ▸ mul_ne_zero hs (scaled_ne_zero (n+1) (by omega)))
  rw [← h, padicValRat.mul hs (scaled_ne_zero (n+1) (by omega)), padicValRat.of_nat,
    padicValRat.mul (mul_ne_zero (by norm_num : (1568 : ℚ) ≠ 0) hq) (scaled_ne_zero n hn),
    padicValRat.mul (by norm_num : (1568 : ℚ) ≠ 0) hq, padicValRat.of_nat,
    padicValRat.mul ht hu, padicValRat.of_nat, padicValRat.of_int] at hsum
  have h1568 : padicValRat 7 1568 = 2 := by
    change padicValRat 7 (↑(1568:ℕ)) = 2
    rw [padicValRat.of_nat]
    have lo := (padicValNat_dvd_iff_le (by decide : 1568 ≠ 0)).mp
      (by decide : 7^2 ∣ 1568)
    have hi := mt (padicValNat_dvd_iff_le (by decide : 1568 ≠ 0)).mpr
      (by decide : ¬ 7^3 ∣ 1568)
    omega
  rw [h1568] at hsum
  exact (min_le_min (by omega) (by omega)).trans hsum

/-- The full seven-adic part of the original problem follows from a digit
valuation bound on the product of its two generalized central trinomials. -/
theorem seven_of_digits
    (digits : ∀ n : ℕ, threes n ≤ padicValInt 7 (trinomials n)) (m : ℕ) :
    padicValInt 7 (denominator m) ≤ padicValInt 7 (numerator m) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have base : 0 ≤ padicValRat 7 (scaled 1) := by
    rw [scaled_one]
    change 0 ≤ padicValRat 7 (↑(137:ℕ))
    rw [padicValRat.of_nat]
    positivity
  have h := integrality_of_step (fun k => padicValRat 7 (scaled k))
    (fun k => (padicValInt 7 (trinomials k) : ℤ)) base
    (fun n => by exact_mod_cast digits n) valuation_step (m+1) (by omega)
  have hz : a (m+1) ≠ 0 := fun h0 => scaled_ne_zero (m+1) (by omega) (by simp [scaled,h0])
  have hnum : (numerator m : ℚ) ≠ 0 := by
    exact_mod_cast (numerator_pos m).ne'
  have hden : (denominator m : ℚ) ≠ 0 := by
    exact_mod_cast (denominator_pos m).ne'
  have hfour : padicValRat 7 4 = 0 := by
    change padicValRat 7 (↑(4:ℕ)) = 0
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by decide : ¬ 7 ∣ 4)]
    rfl
  change 0 ≤ padicValRat 7 (scaled (m+1)) at h
  rw [scaled, padicValRat.mul (by norm_num) hz, hfour, zero_add, ratio,
    padicValRat.div hnum hden, padicValRat.of_int, padicValRat.of_int] at h
  omega

end A336982Seven

namespace A336982Seven
open Polynomial

/-- Separate the powers which take a factor of seven in one base-seven step. -/
private theorem poly_split (P G : ℤ[X]) (a e : ℕ)
    (lifted : P^7 = C 7 * G + expand ℤ 7 P) :
    P^(e+7*a) = ∑ h ∈ Finset.range (a+1),
      C ((7:ℤ)^h * (a.choose h : ℤ)) *
        ((P^e * G^h) * expand ℤ 7 (P^(a-h))) := by
  rw [pow_add, pow_mul, lifted, add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  simp only [mul_pow, map_mul, map_pow, map_natCast]
  ring

/-- An off-center coefficient with k polynomial factors removed still gains
one power of seven for every two base-seven threes beyond those k factors. -/
theorem coefficient_digits (P G : ℤ[X]) (hp : P.natDegree ≤ 2) (hg : G.natDegree ≤ 14)
    (lifted : P^7 = C 7 * G + expand ℤ 7 P) (three : (7:ℤ) ∣ (P^3).coeff 3) :
    ∀ n k l q : ℕ, k ≤ n → l ≤ n → l ≤ 2*k → 2*q+k < threes n →
      (7:ℤ)^(q+1) ∣ (P^(n-k)).coeff (n-l) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k l q hkn hln hlk hq
    have hn : n ≠ 0 := by
      rintro rfl
      simp [threes] at hq
    let m := n/7
    let d := n%7
    let a := (n-k)/7
    let e := (n-k)%7
    let c := m-a
    have hn' : n = 7*m+d := by dsimp [m,d]; omega
    have hd : d < 7 := by dsimp [d]; omega
    have ha : a ≤ m := by dsimp [a,m]; omega
    have he : e < 7 := by dsimp [e]; omega
    have hnke : n-k=e+7*a := by dsimp [e,a]; omega
    have hce : k+e=7*c+d := by dsimp [c]; omega
    have hm : m < n := by dsimp [m]; omega
    have hdigits : threes n = threes m + (if d=3 then 1 else 0) := threes_rec n
    rw [hnke, poly_split P G a e lifted, finsetSum_coeff]
    apply Finset.dvd_sum
    intro h hh
    have hha : h ≤ a := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hh
    rw [coeff_C_mul, coeff_mul, Finset.mul_sum]
    apply Finset.dvd_sum
    rintro ⟨x,y⟩ hxy
    have hsum : x+y=n-l := by simpa using hxy
    rw [coeff_expand (by decide : 0 < 7)]
    by_cases hy : 7 ∣ y
    · rw [if_pos hy]
      obtain ⟨z,hz⟩ := hy
      have hyz : y/7=z := by omega
      rw [hyz]
      by_cases hx : (P^e * G^h).coeff x = 0
      · simp [hx]
      have hxdeg : x ≤ e*2+h*14 := by
        have hdeg := natDegree_mul_le_of_le (natDegree_pow_le_of_le e hp) (natDegree_pow_le_of_le h hg)
        by_contra! hbad
        exact hx (coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hbad))
      have hzm : z ≤ m := by omega
      have hlt : m-z ≤ 2*(c+h) := by omega
      have hpow : a-h = m-(c+h) := by dsimp [c]; omega
      by_cases special : k=0 ∧ h=0 ∧ d=3
      · obtain ⟨hk,hh0,hd3⟩ := special
        have hl0 : l=0 := by omega
        have hc0 : c=0 := by omega
        have he3 : e=3 := by omega
        have hx3 : x=3 := by omega
        have hzm' : z=m := by omega
        have hma : a=m := by dsimp [c] at hc0; omega
        have small : (7:ℤ)^q ∣ (P^m).coeff m := by
          cases q with
          | zero => simp
          | succ q =>
            have hs := ih m hm 0 0 q (by omega) (by omega) (by omega) (by
              rw [if_pos hd3] at hdigits
              omega)
            simpa using hs
        have full := mul_dvd_mul three small
        rw [pow_succ'] 
        simpa [hh0, he3, hx3, hzm', hma] using full
      · by_cases hqp : q < h
        · exact dvd_trans (pow_dvd_pow (7:ℤ) (show q+1≤h by omega))
            (by use (a.choose h : ℤ) * ((P^e * G^h).coeff x * (P^(a-h)).coeff z); ring)
        have hc : c ≤ k := by omega
        have hc' : d=3 → c < k+h := by
          intro hd3
          by_cases hk : k=0
          · have : h ≠ 0 := fun hh0 => special ⟨hk,hh0,hd3⟩
            omega
          · omega
        have small := ih m hm (c+h) (m-z) (q-h) (by dsimp [c]; omega) (by omega) hlt (by
          by_cases hd3 : d=3
          · rw [if_pos hd3] at hdigits
            have hcost := hc' hd3
            omega
          · rw [if_neg hd3] at hdigits
            omega)
        rw [← hpow, show m-(m-z)=z by omega] at small
        have full := mul_dvd_mul (dvd_refl ((7:ℤ)^h)) small
        rw [← pow_add, show h+(q-h+1)=q+1 by omega] at full
        convert dvd_mul_of_dvd_left full ((a.choose h : ℤ) * (P^e * G^h).coeff x) using 1
        ring
    · simp [hy]


/-- Freshman's dream over the integers, with a degree bound for the
coefficientwise quotient by seven. -/
theorem polynomial_lift (P : ℤ[X]) (hp : P.natDegree ≤ 2) :
    ∃ G : ℤ[X], G.natDegree ≤ 14 ∧ P^7 = C 7 * G + expand ℤ 7 P := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let f := Int.castRingHom (ZMod 7)
  have hf : frobenius (ZMod 7) 7 = RingHom.id (ZMod 7) := by
    apply RingHom.ext
    exact (by decide : ∀ x : ZMod 7, x^7=x)
  have mapped : (P^7 - expand ℤ 7 P).map f = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_expand, ← map_frobenius_expand 7,
      hf, Polynomial.map_id, sub_self]
  have hdiv : C (7:ℤ) ∣ P^7 - expand ℤ 7 P := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    have h := congrArg (fun F : (ZMod 7)[X] => F.coeff i) mapped
    rw [coeff_map, coeff_zero] at h
    exact h
  obtain ⟨G,hG⟩ := hdiv
  refine ⟨G, ?_, sub_eq_iff_eq_add.mp hG⟩
  have h₁ : (P^7).natDegree ≤ 14 := natDegree_pow_le_of_le 7 hp
  have h₂ : (expand ℤ 7 P).natDegree ≤ 14 := by rw [natDegree_expand]; omega
  have h := natDegree_sub_le_of_le h₁ h₂
  rw [hG, natDegree_C_mul (by decide : (7:ℤ) ≠ 0)] at h
  simpa using h

open OMA.R_oeis_a336982_R1 OMA.S_oeis_a336982

theorem trinomial_sevens (n : ℕ) (b : ℤ) (hb : 0 < b) (h₃ : (7:ℤ) ∣ T 3 b 81) :
    (threes n+1)/2 ≤ padicValInt 7 (T n b 81) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let P : ℤ[X] := X^2 + C b * X + C 81
  have hP : P.natDegree ≤ 2 := by dsimp [P]; compute_degree
  obtain ⟨G,hG,lifted⟩ := polynomial_lift P hP
  have hnz := (trinomial_pos n b hb).ne'
  by_contra! he
  let q := padicValInt 7 (T n b 81)
  have hi := coefficient_digits P G hP hG lifted h₃ n 0 0 q (by omega) (by omega) (by omega)
    (by dsimp [q]; omega)
  have hd : (7:ℤ)^(q+1) ∣ T n b 81 := by
    change (7:ℤ)^(q+1) ∣ (P^n).coeff n
    simpa only [Nat.sub_zero] using hi
  have hm := (padicValInt_dvd_iff (p := 7) (q+1) (T n b 81)).mp hd
  dsimp [q] at hm
  omega

theorem digit_product (n : ℕ) : threes n ≤ padicValInt 7 (trinomials n) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have two : T 3 2 81 = 980 := by
    rw [expansion]; norm_num [Finset.sum_range_succ, Nat.centralBinom, Nat.choose]
  have fourteen : T 3 14 81 = 9548 := by
    rw [expansion]; norm_num [Finset.sum_range_succ, Nat.centralBinom, Nat.choose]
  have h₂ := trinomial_sevens n 2 (by decide) (by rw [two]; decide)
  have h₁₄ := trinomial_sevens n 14 (by decide) (by rw [fourteen]; decide)
  rw [trinomials, padicValInt.mul (trinomial_pos n 2 (by decide)).ne'
    (trinomial_pos n 14 (by decide)).ne']
  omega

theorem seven_integrality (m : ℕ) :
    padicValInt 7 (denominator m) ≤ padicValInt 7 (numerator m) := seven_of_digits digit_product m

end A336982Seven

theorem OMA.solution : OMA.R_oeis_a336982_R1.H1 := by
  intro m _
  exact A336982Seven.seven_integrality m
