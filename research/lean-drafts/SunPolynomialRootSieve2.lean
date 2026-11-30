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
namespace OMA.R_OeisA217703_conjecture_1_R2
open OeisA217703
def H2 : Prop := ∀ (n : ℕ) (d : ℤ), 2 ≤ n → 0 < d → d ∣ (n.factorial : ℤ)^2 → (polyS n).eval (1-d) ≠ 0
end OMA.R_OeisA217703_conjecture_1_R2
/-! A quadratic root bound and a 2-adic sieve for Sun's polynomials.
The signed recurrence is monotone past the last row-sum bound.
On odd candidate divisors, the even-index values are odd, so the
preceding recurrence imposes a residue class modulo sixteen. -/

namespace OMA.R_OeisA217703_conjecture_1_R2_H2_R1
open OeisA217703

/-- Test the even divisors only inside the quadratic root bound. -/
def H1 : Prop := ∀ (n : ℕ) (d : ℤ), 2 ≤ n → 0 < d →
    d < 4 * ((n : ℤ) - 1) * n + 2 → d ∣ (n.factorial : ℤ)^2 →
    Even d → (polyS n).eval (1-d) ≠ 0

/-- An odd candidate can occur only at an odd index and in this residue class. -/
def H2 : Prop := ∀ (k : ℕ) (d : ℤ), 0 < k → 0 < d →
    d < 4 * (2*(k:ℤ)) * (2*(k:ℤ)+1) + 2 →
    d ∣ ((2*k+1).factorial : ℤ)^2 → Odd d →
    (16:ℤ) ∣ 1-d+2*(2*(k:ℤ))*(2*(k:ℤ)+1) →
    (polyS (2*k+1)).eval (1-d) ≠ 0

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

private theorem cancel_odd_sixteen (a b : ℤ) (hb : Odd b) (hd : (16:ℤ) ∣ a*b) : (16:ℤ) ∣ a := by
  obtain ⟨c, hc⟩ := hb
  obtain ⟨t, ht⟩ := hd
  rw [hc] at ht
  refine ⟨t*(1-2*c+4*c^2-8*c^3)+a*c^4, ?_⟩
  linear_combination (1-2*c+4*c^2-8*c^3)*ht

theorem main : H1 → H2 → OMA.R_OeisA217703_conjecture_1_R2.H2 := by
  intro evenCase oddCase n d hn hd hdiv hz
  have bound : d < 4*((n:ℤ)-1)*n+2 := by
    by_contra! h
    exact outside n d hn h hz
  rcases Int.even_or_odd d with de | do'
  · exact evenCase n d hn hd bound hdiv de hz
  obtain ⟨t, ht⟩ := do'
  have xd : 1-d = 2*(-t) := by omega
  rcases Nat.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
  · have r : n=2*k := by omega
    have ho := even_index_odd (-t) k
    rw [←r, ←xd, hz] at ho
    simpa using ho
  · have r : n=2*k+1 := by omega
    subst n
    have hkpos : 0<k := by omega
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
    let m : ℤ := 2*((s:ℤ)+1)
    have ho : Odd ((polyS (2*(s+1))).eval (1-d)) := by
      rw [xd]
      exact even_index_odd (-t) (s+1)
    have e := eval_step (1-d) (2*s+1)
    rw [show 2*s+1+2=2*(s+1)+1 by omega, show 2*s+1+1=2*(s+1) by omega, hz] at e
    have heq : (1-d+2*m*(m+1)) * (polyS (2*(s+1))).eval (1-d) =
        m^4*(polyS (2*s+1)).eval (1-d) := by
      dsimp [m]
      push_cast at e ⊢
      nlinarith only [e]
    have dv : (16:ℤ) ∣ (1-d+2*m*(m+1)) * (polyS (2*(s+1))).eval (1-d) := by
      rw [heq]
      exact ⟨((s:ℤ)+1)^4*(polyS (2*s+1)).eval (1-d), by dsimp [m]; ring⟩
    apply oddCase (s+1) d (by omega) hd (by push_cast at bound ⊢; linarith) hdiv ⟨t,ht⟩ _ hz
    simpa [m, Nat.cast_add] using cancel_odd_sixteen _ _ ho dv

end OMA.R_OeisA217703_conjecture_1_R2_H2_R1

#print axioms OMA.R_OeisA217703_conjecture_1_R2_H2_R1.main

