import Mathlib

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
      · refine ⟨r+2^(k+1),by omega,v+(r:ℤ)+1+(2:ℤ)^k,?_⟩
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
