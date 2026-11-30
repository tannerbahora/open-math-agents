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
    simp only [Nat.succ_sub_one]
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

#print axioms Sun217703Powers.nonzero_large_two_part
#print axioms Sun217703Powers.power_of_two_degree
