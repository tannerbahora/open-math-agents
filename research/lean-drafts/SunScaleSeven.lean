import Mathlib

namespace OeisA160324

/-- $p_k(x) = \frac{(k-2)x(x-1)}{2} + x$ is the $x$-th $k$-gonal number. -/
def polygonalNumber (k x : ℕ) : ℕ :=
  (k - 2) * (x * (x - 1) / 2) + x

/-- $p_5(y) = \frac{3y^2 - y}{2}$ is the $y$-th pentagonal number. -/
def pentagonal (y : ℕ) : ℕ := polygonalNumber 5 y

/-- $p_6(z) = 2z^2 - z$ is the $z$-th hexagonal number. -/
def hexagonal (z : ℕ) : ℕ := polygonalNumber 6 z

/-- Number of representations of $n$ as sum of square, pentagonal, and hexagonal numbers. -/
def a (n : ℕ) : ℕ :=
  let max_coord_bound := n.sqrt + 2
  ∑ x ∈ Finset.range max_coord_bound,
    ∑ y ∈ Finset.range max_coord_bound,
      ∑ z ∈ Finset.range max_coord_bound,
        if x ^ 2 + pentagonal y + hexagonal z = n then 1 else 0



end OeisA160324

namespace OMA.R_OeisA160324_conjecture1_R1

def H2 : Prop :=
  ∀ n : ℕ, 1000000 < n → 0 < OeisA160324.a n



end OMA.R_OeisA160324_conjecture1_R1

/-! Two coprime natural-index dilations for a square, a pentagonal and a
hexagonal number propagate positivity along two arithmetic progressions.
The cutoffs ensure each descent stays within the parent's open tail. The
elementary `twice_poly` identity follows the proof already used in the
registry's `proofs/OeisA160324.conjecture5.lean`. -/
namespace OMA.R_OeisA160324_conjecture1_R1_H2_R1

open OeisA160324

def H1 : Prop := ∀ x y z : ℕ,
  (∃ X Y Z : ℕ, X^2+OeisA160324.pentagonal Y+hexagonal Z = 25*(x^2+OeisA160324.pentagonal y+hexagonal z)+4) ∧
  (∃ X Y Z : ℕ, X^2+OeisA160324.pentagonal Y+hexagonal Z = 1369*(x^2+OeisA160324.pentagonal y+hexagonal z)+228)

def H2 : Prop := ∀ n : ℕ, 1000000 < n →
  (n/25 ≤ 1000000 ∨ n%25 ≠ 4) →
  (n/1369 ≤ 1000000 ∨ n%1369 ≠ 228) → 0 < a n

lemma twice_poly (k x : ℕ) (hk : 2 ≤ k) :
    2 * (polygonalNumber k x : ℤ) = ((k : ℤ) - 2) * x * (x - 1) + 2 * x := by
  cases x with
  | zero => simp [polygonalNumber]
  | succ x =>
    have hf : (2 * ((x + 1) * x / 2) : ℤ) = (x + 1 : ℤ) * x := by
      exact_mod_cast Nat.mul_div_cancel' (x + 1).even_mul_pred_self.two_dvd
    unfold polygonalNumber
    push_cast [Nat.cast_sub hk]
    linear_combination ((k : ℤ) - 2) * hf

lemma square_bound (k t : ℕ) (hk : 4 ≤ k) : t^2 ≤ polygonalNumber k t := by
  have h := twice_poly k t (by omega)
  have ht : 0 ≤ (t:ℤ)*((t:ℤ)-1) := by
    rcases t with _ | t
    · norm_num
    · push_cast; nlinarith [sq_nonneg (t:ℤ)]
  have hc : (2:ℤ) ≤ (k:ℤ)-2 := by omega
  have bound := mul_le_mul_of_nonneg_right hc ht
  exact_mod_cast (show (t:ℤ)^2 ≤ (polygonalNumber k t:ℤ) by nlinarith only [h,bound])

lemma count_iff {n : ℕ} : 0 < a n ↔ ∃ x y z : ℕ, x^2+OeisA160324.pentagonal y+hexagonal z = n := by
  constructor
  · intro pos
    by_contra! no
    unfold a at pos
    simp [no] at pos
  · rintro ⟨x,y,z,eqn⟩
    have hx : x ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
    have ys : y^2 ≤ OeisA160324.pentagonal y := square_bound 5 y (by decide)
    have zs : z^2 ≤ hexagonal z := square_bound 6 z (by decide)
    have hy : y ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
    have hz : z ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
    unfold a
    dsimp only
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨x, Finset.mem_range.mpr (by omega), ?_⟩
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨y, Finset.mem_range.mpr (by omega), ?_⟩
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨z, Finset.mem_range.mpr (by omega), ?_⟩
    simp [eqn]

theorem main : H1 → H2 → OMA.R_OeisA160324_conjecture1_R1.H2 := by
  intro lift residue n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have descend (D B : ℕ) (d : 1<D) (prev : 1000000<n/D) (rem : n%D=B)
        (moves : ∀ x y z : ℕ, ∃ X Y Z : ℕ, X^2+OeisA160324.pentagonal Y+hexagonal Z=
          D*(x^2+OeisA160324.pentagonal y+hexagonal z)+B) : 0<a n := by
      have step : D*(n/D)+B=n := by rw [add_comm,← rem,Nat.mod_add_div]
      obtain ⟨x,y,z,e⟩ := count_iff.mp (ih (n/D) (Nat.div_lt_self (by omega) d) prev)
      obtain ⟨X,Y,Z,E⟩ := moves x y z
      exact count_iff.mpr ⟨X,Y,Z,by simpa only [e,step] using E⟩
    by_cases f : n/25 ≤ 1000000 ∨ n%25 ≠ 4
    · by_cases s : n/1369 ≤ 1000000 ∨ n%1369 ≠ 228
      · exact residue n hn f s
      · exact descend 1369 228 (by decide) (by omega) (by omega) (fun x y z => (lift x y z).2)
    · exact descend 25 4 (by decide) (by omega) (by omega) (fun x y z => (lift x y z).1)

end OMA.R_OeisA160324_conjecture1_R1_H2_R1


/-! For the dilation by five, a single affine map covers positive hexagonal
indices. On its boundary the square index modulo three and pentagonal index
modulo two determine the remaining formulas. For the dilation by 37 the two
boundary formulas rotate the binary norm r²+3s² using 13²+3·20²=37². -/
namespace Sun37

open OeisA160324 OMA.R_OeisA160324_conjecture1_R1_H2_R1

def value (x y z : ℕ) : ℕ := x^2+OeisA160324.pentagonal y+hexagonal z

def form (x y z : ℤ) := 24*x^2+(6*y-1)^2+3*(4*z-1)^2

lemma completed (x y z : ℕ) : 24*(value x y z:ℤ)+4 = form x y z := by
  have hp := twice_poly 5 y (by decide)
  have hh := twice_poly 6 z (by decide)
  simp only [value,OeisA160324.pentagonal,hexagonal, Nat.cast_add,Nat.cast_pow,form]
  linear_combination 12*hp+12*hh

lemma of_scaled_form (S B x y z X Y Z : ℕ) (shift : (S:ℤ)*4=24*(B:ℤ)+4)
    (h : form X Y Z = (S:ℤ)*form x y z) : value X Y Z = S*value x y z+B := by
  have orig := completed x y z
  have newval := completed X Y Z
  have full : 24*(value X Y Z:ℤ)=24*((S:ℤ)*(value x y z:ℤ)+(B:ℤ)) := by
    linear_combination newval+h-(S:ℤ)*orig+shift
  exact_mod_cast (show (value X Y Z:ℤ)=(S:ℤ)*(value x y z:ℤ)+(B:ℤ) by omega)

lemma of_form (x y z X Y Z : ℕ) (h : form X Y Z = 1369*form x y z) :
    value X Y Z = 1369*value x y z+228 :=
  of_scaled_form 1369 228 x y z X Y Z (by decide) h

end Sun37

open Sun37 OMA.R_OeisA160324_conjecture1_R1_H2_R1 in
theorem Sun37.lift_thirty_seven (x y z : ℕ) : ∃ X Y Z : ℕ,
    value X Y Z = 1369*value x y z+228 := by
  cases y with
  | zero =>
    cases z with
    | zero =>
      cases x with
      | zero => exact ⟨11,8,3,by decide⟩
      | succ t =>
        refine ⟨25*t+14,22*t+30,3*t+6,of_form _ _ _ _ _ _ ?_⟩
        dsimp only [form]; push_cast; ring
    | succ t =>
      refine ⟨37*x,40*t+28,13*t+15,of_form _ _ _ _ _ _ ?_⟩
      dsimp only [form]; push_cast; ring
  | succ u =>
    cases z with
    | zero =>
      refine ⟨37*x,13*u+21,30*u+22,of_form _ _ _ _ _ _ ?_⟩
      dsimp only [form]; push_cast; ring
    | succ v =>
      refine ⟨37*x,37*u+31,37*v+28,of_form _ _ _ _ _ _ ?_⟩
      dsimp only [form]; push_cast; ring

open Sun37 OMA.R_OeisA160324_conjecture1_R1_H2_R1

private lemma five_chart (x y z : ℕ) (A B C : ℤ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : form A B C = 25 * form x y z) :
    ∃ X Y Z : ℕ, value X Y Z = 25 * value x y z + 4 := by
  refine ⟨A.natAbs, B.toNat, C.toNat, of_scaled_form 25 4 _ _ _ _ _ _ (by norm_num) ?_⟩
  simpa only [form, Int.natCast_natAbs, Int.toNat_of_nonneg hB,
    Int.toNat_of_nonneg hC, Nat.cast_ofNat, sq_abs] using h

/-- A natural square, OeisA160324.pentagonal and hexagonal representation lifts from n to 25n+4. -/
theorem lift_five (x y z : ℕ) : ∃ X Y Z : ℕ, value X Y Z = 25 * value x y z + 4 := by
  cases z with
  | succ t =>
    apply five_chart x y (t + 1) ((x : ℤ) - 6*y + 1) (4*(x : ℤ) + y)
      (5*(t : ℤ) + 4) (by omega) (by omega)
    dsimp only [form]; push_cast; ring
  | zero =>
    obtain ⟨a, hx⟩ : ∃ a : ℕ, x = 3*a ∨ x = 3*a+1 ∨ x = 3*a+2 := ⟨x/3, by omega⟩
    rcases hx with rfl | rfl | rfl
    · by_cases h : a = 0 ∧ y = 0
      · rcases h with ⟨rfl, rfl⟩
        exact ⟨2, 0, 0, by decide⟩
      · apply five_chart (3*a) y 0 (11*(a : ℤ) - 4*y + 1) (8*(a : ℤ) + 3*y - 1)
          (2*(a : ℤ) + 2*y + 1) (by omega) (by omega)
        dsimp only [form]; push_cast; ring
    · apply five_chart (3*a+1) y 0 ((a : ℤ) + 1 - 6*y) (4*(a : ℤ) + y)
        (10*(a : ℤ) + 4) (by omega) (by omega)
      dsimp only [form]; push_cast; ring
    · obtain ⟨b, hy⟩ : ∃ b : ℕ, y = 2*b ∨ y = 2*b+1 := ⟨y/2, by omega⟩
      rcases hy with rfl | rfl
      · apply five_chart (3*a+2) (2*b) 0 (5*((a : ℤ) + 1 - 2*b)) (10*(a : ℤ) + 6)
          (5*(a : ℤ) + 5*b + 4) (by omega) (by omega)
        dsimp only [form]; push_cast; ring
      · apply five_chart (3*a+2) (2*b+1) 0 (13*(a : ℤ) + 6 - 6*b)
          (6*(a : ℤ) + 8*b + 8) ((a : ℤ) + 3*b + 1) (by omega) (by omega)
        dsimp only [form]; push_cast; ring

theorem OMA.solution : OMA.R_OeisA160324_conjecture1_R1_H2_R1.H1 :=
  fun x y z => ⟨lift_five x y z,Sun37.lift_thirty_seven x y z⟩


#print axioms OMA.R_OeisA160324_conjecture1_R1_H2_R1.main

#print axioms Sun37.lift_thirty_seven
#print axioms OMA.solution

open Sun37

private lemma seven_chart (x y z A B C : ℤ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : form A B C = 49 * form x y z) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form x y z := by
  refine ⟨A.natAbs, B.toNat, C.toNat, ?_⟩
  simpa only [form, Int.natCast_natAbs, Int.toNat_of_nonneg hB,
    Int.toNat_of_nonneg hC, sq_abs] using h

private lemma seven_000 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a) (4*b - 6*c) (3*c) := by
  have cover : (0 ≤ 14*a - 16*b + 22*c + 1 ∧ 0 ≤ -7*a - 14*b + 7*c + 2) ∨
      (0 ≤ 4*b + 18*c - 2 ∧ 0 ≤ 14*a + 8*b - 13*c) ∨
      (0 ≤ -6*a - 26*b + 42*c + 1 ∧ 0 ≤ 9*a - 3*b + 21*c - 1) ∨
      (0 ≤ 10*a - 6*b - 10*c + 2 ∧ 0 ≤ 11*a + 13*b - 11*c - 1) ∨
      (0 ≤ 4*b - 30*c + 2 ∧ 0 ≤ 24*b - 33*c - 1) ∨
      (0 ≤ 22*b - 18*c - 2 ∧ 0 ≤ -14*a - 5*b + 13*c) := by omega
  rcases cover with h | h | h | h | h | h
  · exact seven_chart _ _ _ (7*a + 20*b - 52*c + 1) (14*a - 16*b + 22*c + 1) (-7*a - 14*b + 7*c + 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 32*b + 52*c + 1) (4*b + 18*c - 2) (14*a + 8*b - 13*c) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (15*a - 12*b + 2) (-6*a - 26*b + 42*c + 1) (9*a - 3*b + 21*c - 1) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 28*b + 56*c) (10*a - 6*b - 10*c + 2) (11*a + 13*b - 11*c - 1) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (21*a) (4*b - 30*c + 2) (24*b - 33*c - 1) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 20*b + 52*c - 1) (22*b - 18*c - 2) (-14*a - 5*b + 13*c) h.1 h.2 (by unfold form; ring)

private lemma seven_001 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a) (4*b - 6*c - 2) (3*c + 1) := by
  have cover : (0 ≤ -12*a + 10*b - 30*c - 9 ∧ 0 ≤ 10*a + 15*b - 31*c - 10) ∨
      (0 ≤ 12*a - 20*b + 30*c + 11 ∧ 0 ≤ -21*c - 5) ∨
      (0 ≤ 6*a - 26*b + 42*c + 15 ∧ 0 ≤ 13*a + 9*b - 7*c - 3) ∨
      (0 ≤ 28*b - 42*c - 15 ∧ 0 ≤ 14*a + 7*c + 2) ∨
      (0 ≤ -4*a - 20*b + 46*c + 15 ∧ 0 ≤ 14*a + 7*c + 2) := by omega
  rcases cover with h | h | h | h | h
  · exact seven_chart _ _ _ (5*a - 24*b + 16*c + 8) (-12*a + 10*b - 30*c - 9) (10*a + 15*b - 31*c - 10) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (15*a + 24*b - 36*c - 13) (12*a - 20*b + 30*c + 11) (-21*c - 5) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 28*c - 7) (6*a - 26*b + 42*c + 15) (13*a + 9*b - 7*c - 3) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 28*c - 7) (28*b - 42*c - 15) (14*a + 7*c + 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a - 24*b + 16*c + 8) (-4*a - 20*b + 46*c + 15) (14*a + 7*c + 2) h.1 h.2 (by unfold form; ring)

private lemma seven_002 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a) (4*b - 6*c - 4) (3*c + 2) := by
  have cover : (0 ≤ -12*a - 20*b + 30*c + 21 ∧ 0 ≤ 10*a - 16*b + 31*c + 21) ∨
      (0 ≤ 12*a + 10*b - 30*c - 19 ∧ 0 ≤ -21*b + 21*c + 16) ∨
      (0 ≤ 6*a + 16*b - 42*c - 27 ∧ 0 ≤ 13*a + 2*b + 7*c + 4) ∨
      (0 ≤ -14*b + 42*c + 27 ∧ 0 ≤ 14*a + 7*b - 7*c - 5) ∨
      (0 ≤ -4*a + 26*b - 46*c - 31 ∧ 0 ≤ 14*a + 7*b - 7*c - 5) := by omega
  rcases cover with h | h | h | h | h
  · exact seven_chart _ _ _ (5*a - 8*b - 16*c - 8) (-12*a - 20*b + 30*c + 21) (10*a - 16*b + 31*c + 21) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (15*a - 12*b + 36*c + 23) (12*a + 10*b - 30*c - 19) (-21*b + 21*c + 16) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 28*b + 28*c + 21) (6*a + 16*b - 42*c - 27) (13*a + 2*b + 7*c + 4) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 28*b + 28*c + 21) (-14*b + 42*c + 27) (14*a + 7*b - 7*c - 5) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a - 8*b - 16*c - 8) (-4*a + 26*b - 46*c - 31) (14*a + 7*b - 7*c - 5) h.1 h.2 (by unfold form; ring)

private lemma seven_010 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a) (4*b - 6*c + 1) (3*c) := by
  have cover : (0 ≤ 14*a - 10*b + 4*c - 1 ∧ 0 ≤ -7*a + b - 20*c + 2) ∨
      (0 ≤ 16*a - 10*b + 16*c - 2 ∧ 0 ≤ 2*a + 11*b + 2*c + 1) ∨
      (0 ≤ 6*a + 16*b - 42*c + 5 ∧ 0 ≤ 7*a + 14*b - 7*c + 2) ∨
      (0 ≤ -14*b - 1 ∧ 0 ≤ -21*b + 42*c - 5) ∨
      (0 ≤ 6*a + 16*b - 6*c + 2 ∧ 0 ≤ -13*a - 2*b + 13*c - 1) ∨
      (0 ≤ 12*a - 20*b + 30*c - 4 ∧ 0 ≤ 10*a + 16*b - 17*c + 3) := by omega
  rcases cover with h | h | h | h | h | h
  · exact seven_chart _ _ _ (7*a + 32*b - 52*c + 7) (14*a - 10*b + 4*c - 1) (-7*a + b - 20*c + 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 28*b - 56*c + 7) (16*a - 10*b + 16*c - 2) (2*a + 11*b + 2*c + 1) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (17*a - 20*b + 28*c - 4) (6*a + 16*b - 42*c + 5) (7*a + 14*b - 7*c + 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (21*a) (-14*b - 1) (-21*b + 42*c - 5) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 28*b + 56*c - 7) (6*a + 16*b - 6*c + 2) (-13*a - 2*b + 13*c - 1) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a + 8*b - 40*c + 4) (12*a - 20*b + 30*c - 4) (10*a + 16*b - 17*c + 3) h.1 h.2 (by unfold form; ring)

private lemma seven_011 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a) (4*b - 6*c - 1) (3*c + 1) := by
  have cover : (0 ≤ 28*b - 42*c - 8 ∧ 0 ≤ 14*a + 7*c + 2) ∨
      (0 ≤ 16*a + 4*b - 14*c - 3 ∧ 0 ≤ 2*a - 24*b + 35*c + 7) ∨
      (0 ≤ 16*a + 10*b - 16*c - 3 ∧ 0 ≤ -4*a + 15*b - 38*c - 8) ∨
      (0 ≤ -4*a - 20*b + 46*c + 10 ∧ 0 ≤ 14*a + 7*c + 2) ∨
      (0 ≤ -12*a - 20*b + 30*c + 6 ∧ 0 ≤ -21*c - 5) := by omega
  rcases cover with h | h | h | h | h
  · exact seven_chart _ _ _ (7*a - 28*c - 7) (28*b - 42*c - 8) (14*a + 7*c + 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 28*c + 7) (16*a + 4*b - 14*c - 3) (2*a - 24*b + 35*c + 7) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a - 24*b + 16*c + 2) (16*a + 10*b - 16*c - 3) (-4*a + 15*b - 38*c - 8) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a - 24*b + 16*c + 2) (-4*a - 20*b + 46*c + 10) (14*a + 7*c + 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (15*a - 24*b + 36*c + 7) (-12*a - 20*b + 30*c + 6) (-21*c - 5) h.1 h.2 (by unfold form; ring)

private lemma seven_012 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a) (4*b - 6*c - 3) (3*c + 2) := by
  have cover : (0 ≤ 16*a - 6*b + 16*c + 9 ∧ 0 ≤ 4*a + 23*b - 38*c - 20) ∨
      (0 ≤ -6*a - 26*b + 36*c + 19 ∧ 0 ≤ 9*a - 3*b - 12*c - 7) ∨
      (0 ≤ 4*b + 18*c + 11 ∧ 0 ≤ -24*b + 39*c + 21) ∨
      (0 ≤ 14*a - 14*c - 8 ∧ 0 ≤ -7*a + 14*b - 35*c - 19) ∨
      (0 ≤ 6*a + 16*b - 6*c - 2 ∧ 0 ≤ 7*a + 14*b - 35*c - 19) ∨
      (0 ≤ 12*a + 10*b + 1 ∧ 0 ≤ -21*b + 42*c + 23) := by omega
  rcases cover with h | h | h | h | h | h
  · exact seven_chart _ _ _ (5*a - 8*b - 16*c - 10) (16*a - 6*b + 16*c + 9) (4*a + 23*b - 38*c - 20) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (15*a - 12*b + 36*c + 20) (-6*a - 26*b + 36*c + 19) (9*a - 3*b - 12*c - 7) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (21*a) (4*b + 18*c + 11) (-24*b + 39*c + 21) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 28*b - 28*c - 14) (14*a - 14*c - 8) (-7*a + 14*b - 35*c - 19) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (17*a - 20*b + 32*c + 17) (6*a + 16*b - 6*c - 2) (7*a + 14*b - 35*c - 19) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (15*a - 12*b - 1) (12*a + 10*b + 1) (-21*b + 42*c + 23) h.1 h.2 (by unfold form; ring)

private lemma seven_020 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a) (4*b - 6*c + 2) (3*c) := by
  have cover : (0 ≤ 16*a - 4*b - 2*c - 1 ∧ 0 ≤ 4*a - 8*b + 31*c - 5) ∨
      (0 ≤ -6*a + 16*b - 42*c + 9 ∧ 0 ≤ 9*a + 18*b - 21*c + 8) ∨
      (0 ≤ -26*b + 30*c - 11 ∧ 0 ≤ 9*b - 33*c + 6) ∨
      (0 ≤ 14*a + 14*b - 14*c + 6 ∧ 0 ≤ -7*a + 7*b + 7*c + 2) ∨
      (0 ≤ 6*a - 26*b + 42*c - 12 ∧ 0 ≤ 7*a + 7*b + 7*c + 2) ∨
      (0 ≤ 12*a - 20*b + 30*c - 9 ∧ 0 ≤ -21*c + 2) := by omega
  rcases cover with h | h | h | h | h | h
  · exact seven_chart _ _ _ (5*a + 32*b - 40*c + 14) (16*a - 4*b - 2*c - 1) (4*a - 8*b + 31*c - 5) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (15*a - 12*b - 4) (-6*a + 16*b - 42*c + 9) (9*a + 18*b - 21*c + 8) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (21*a) (-26*b + 30*c - 11) (9*b - 33*c + 6) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 28*b + 56*c - 14) (14*a + 14*b - 14*c + 6) (-7*a + 7*b + 7*c + 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (17*a + 8*b - 28*c + 5) (6*a - 26*b + 42*c - 12) (7*a + 7*b + 7*c + 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (15*a + 24*b - 36*c + 11) (12*a - 20*b + 30*c - 9) (-21*c + 2) h.1 h.2 (by unfold form; ring)

private lemma seven_021 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a) (4*b - 6*c) (3*c + 1) := by
  have cover : (0 ≤ 14*a + 16*b - 26*c - 1 ∧ 0 ≤ -7*a + 18*b - 17*c + 2) ∨
      (0 ≤ 16*a + 4*b - 14*c - 2 ∧ 0 ≤ 2*a - 24*b + 35*c + 1) ∨
      (0 ≤ 6*a + 10*b + 6*c + 5 ∧ 0 ≤ 7*a - 21*b + 35*c + 2) ∨
      (0 ≤ 28*b - 42*c - 1 ∧ 0 ≤ -21*c - 5) ∨
      (0 ≤ 6*a - 26*b + 42*c + 2 ∧ 0 ≤ -13*a - 9*b + 7*c - 1) ∨
      (0 ≤ 12*a + 10*b - 30*c - 4 ∧ 0 ≤ 10*a - 15*b + 31*c + 3) := by omega
  rcases cover with h | h | h | h | h | h
  · exact seven_chart _ _ _ (7*a - 12*b + 44*c + 7) (14*a + 16*b - 26*c - 1) (-7*a + 18*b - 17*c + 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 28*c + 7) (16*a + 4*b - 14*c - 2) (2*a - 24*b + 35*c + 1) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (17*a + 12*b - 32*c - 4) (6*a + 10*b + 6*c + 5) (7*a - 21*b + 35*c + 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (21*a) (28*b - 42*c - 1) (-21*c - 5) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 28*c - 7) (6*a - 26*b + 42*c + 2) (-13*a - 9*b + 7*c - 1) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a + 24*b - 16*c + 4) (12*a + 10*b - 30*c - 4) (10*a - 15*b + 31*c + 3) h.1 h.2 (by unfold form; ring)

private lemma seven_022 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a) (4*b - 6*c - 2) (3*c + 2) := by
  have cover : (0 ≤ -14*b + 42*c + 20 ∧ 0 ≤ 14*a - 7*b + 7*c + 2) ∨
      (0 ≤ 16*a + 6*b - 2*c + 1 ∧ 0 ≤ 2*a + 13*b - 37*c - 17) ∨
      (0 ≤ 16*a - 4*b + 14*c + 7 ∧ 0 ≤ -4*a + 8*b + 7*c + 7) ∨
      (0 ≤ -4*a - 6*b - 14*c - 10 ∧ 0 ≤ 14*a - 7*b + 7*c + 2) ∨
      (0 ≤ -6*a + 16*b - 42*c - 19 ∧ 0 ≤ 9*a + 18*b - 21*c - 6) := by omega
  rcases cover with h | h | h | h | h
  · exact seven_chart _ _ _ (7*a + 28*b - 28*c - 7) (-14*b + 42*c + 20) (14*a - 7*b + 7*c + 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 28*b + 28*c + 7) (16*a + 6*b - 2*c + 1) (2*a + 13*b - 37*c - 17) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a + 32*b - 56*c - 22) (16*a - 4*b + 14*c + 7) (-4*a + 8*b + 7*c + 7) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a + 32*b - 56*c - 22) (-4*a - 6*b - 14*c - 10) (14*a - 7*b + 7*c + 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (15*a - 12*b - 4) (-6*a + 16*b - 42*c - 19) (9*a + 18*b - 21*c - 6) h.1 h.2 (by unfold form; ring)

private lemma seven_030 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a) (4*b - 6*c + 3) (3*c) := by
  have cover : (0 ≤ -14*b - 8 ∧ 0 ≤ 14*a - 7*b + 14*c - 5) ∨
      (0 ≤ 16*a + 6*b - 16*c + 5 ∧ 0 ≤ 2*a + 13*b - 2*c + 8) ∨
      (0 ≤ -14*b - 8 ∧ 0 ≤ 21*b - 42*c + 16) ∨
      (0 ≤ 6*a + 16*b - 6*c + 10 ∧ 0 ≤ -13*a - 2*b + 13*c - 2) ∨
      (0 ≤ 4*a - 6*b + 32*c - 6 ∧ 0 ≤ -14*a - 7*b + 14*c - 5) := by omega
  rcases cover with h | h | h | h | h
  · exact seven_chart _ _ _ (7*a + 28*b - 56*c + 21) (-14*b - 8) (14*a - 7*b + 14*c - 5) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 28*b + 56*c - 21) (16*a + 6*b - 16*c + 5) (2*a + 13*b - 2*c + 8) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (21*a) (-14*b - 8) (21*b - 42*c + 16) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 28*b + 56*c - 21) (6*a + 16*b - 6*c + 10) (-13*a - 2*b + 13*c - 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a - 32*b + 40*c - 22) (4*a - 6*b + 32*c - 6) (-14*a - 7*b + 14*c - 5) h.1 h.2 (by unfold form; ring)

private lemma seven_031 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a) (4*b - 6*c + 1) (3*c + 1) := by
  have cover : (0 ≤ 28*b - 42*c + 6 ∧ 0 ≤ 14*a + 7*c + 2) ∨
      (0 ≤ 16*a + 4*b - 14*c - 1 ∧ 0 ≤ 2*a - 24*b + 35*c - 5) ∨
      (0 ≤ 28*b - 42*c + 6 ∧ 0 ≤ -21*c - 5) ∨
      (0 ≤ 6*a - 26*b + 36*c - 6 ∧ 0 ≤ -13*a - 9*b + 20*c) ∨
      (0 ≤ -4*a - 20*b + 46*c ∧ 0 ≤ 14*a + 7*c + 2) := by omega
  rcases cover with h | h | h | h | h
  · exact seven_chart _ _ _ (7*a - 28*c - 7) (28*b - 42*c + 6) (14*a + 7*c + 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 28*c + 7) (16*a + 4*b - 14*c - 1) (2*a - 24*b + 35*c - 5) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (21*a) (28*b - 42*c + 6) (-21*c - 5) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 28*c + 7) (6*a - 26*b + 36*c - 6) (-13*a - 9*b + 20*c) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a - 24*b + 16*c - 10) (-4*a - 20*b + 46*c) (14*a + 7*c + 2) h.1 h.2 (by unfold form; ring)

private lemma seven_032 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a) (4*b - 6*c - 1) (3*c + 2) := by
  have cover : (0 ≤ 14*a + 6*b + 4*c + 6 ∧ 0 ≤ 7*a + 7*b - 28*c - 12) ∨
      (0 ≤ 16*a - 6*b + 16*c + 6 ∧ 0 ≤ -4*a - 23*b + 38*c + 9) ∨
      (0 ≤ 16*a - 4*b + 14*c + 6 ∧ 0 ≤ -4*a + 8*b + 7*c + 9) ∨
      (0 ≤ -6*a + 16*b - 42*c - 15 ∧ 0 ≤ 13*a - 2*b - 7*c - 5) ∨
      (0 ≤ 12*a + 10*b + 6 ∧ 0 ≤ -10*a + b + 14*c + 9) ∨
      (0 ≤ -12*a - 20*b + 30*c + 6 ∧ 0 ≤ 10*a - 16*b + 31*c + 9) := by omega
  rcases cover with h | h | h | h | h | h
  · exact seven_chart _ _ _ (7*a - 32*b + 44*c + 7) (14*a + 6*b + 4*c + 6) (7*a + 7*b - 28*c - 12) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a - 8*b - 16*c - 14) (16*a - 6*b + 16*c + 6) (-4*a - 23*b + 38*c + 9) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a + 32*b - 56*c - 14) (16*a - 4*b + 14*c + 6) (-4*a + 8*b + 7*c + 9) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 28*b - 28*c) (-6*a + 16*b - 42*c - 15) (13*a - 2*b - 7*c - 5) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a - 32*b + 56*c + 14) (12*a + 10*b + 6) (-10*a + b + 14*c + 9) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a - 8*b - 16*c - 14) (-12*a - 20*b + 30*c + 6) (10*a - 16*b + 31*c + 9) h.1 h.2 (by unfold form; ring)

private lemma seven_100 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a + 1) (4*b - 6*c) (3*c) := by
  have cover : (0 ≤ 14*a - 14*b + 14*c + 6 ∧ 0 ≤ 7*a + 21*b - 35*c + 2) ∨
      (0 ≤ 16*a + 10*b - 14*c + 5 ∧ 0 ≤ -4*a + 15*b - 7*c - 3) ∨
      (0 ≤ 16*a + 4*b - 14*c + 6 ∧ 0 ≤ 2*a - 24*b + 35*c + 2) ∨
      (0 ≤ 12*a + 10*b - 30*c + 5 ∧ 0 ≤ -10*a + 15*b - 31*c - 3) ∨
      (0 ≤ 12*a - 20*b + 30*c + 5 ∧ 0 ≤ -10*a - 16*b + 31*c - 3) := by omega
  rcases cover with h | h | h | h | h
  · exact seven_chart _ _ _ (7*a + 28*c) (14*a - 14*b + 14*c + 6) (7*a + 21*b - 35*c + 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a - 24*b + 56*c + 1) (16*a + 10*b - 14*c + 5) (-4*a + 15*b - 7*c - 3) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 28*c) (16*a + 4*b - 14*c + 6) (2*a - 24*b + 35*c + 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a + 24*b - 16*c - 1) (12*a + 10*b - 30*c + 5) (-10*a + 15*b - 31*c - 3) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a + 8*b + 16*c - 1) (12*a - 20*b + 30*c + 5) (-10*a - 16*b + 31*c - 3) h.1 h.2 (by unfold form; ring)

private lemma seven_101 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a + 1) (4*b - 6*c - 2) (3*c + 1) := by
  have cover : (0 ≤ 4*a - 6*b - 14*c - 1 ∧ 0 ≤ 14*a + 7*b - 7*c + 2) ∨
      (0 ≤ 14*a - 10*b + 26*c + 13 ∧ 0 ≤ -7*a + b + 17*c + 2) ∨
      (0 ≤ -6*a - 26*b + 42*c + 13 ∧ 0 ≤ 7*a - 7*b - 7*c + 2) ∨
      (0 ≤ 4*a + 6*b + 14*c + 4 ∧ 0 ≤ 8*a + 19*b - 35*c - 9) ∨
      (0 ≤ -14*a + 6*b - 22*c - 11 ∧ 0 ≤ 7*a - 7*b - 7*c + 2) := by omega
  rcases cover with h | h | h | h | h
  · exact seven_chart _ _ _ (5*a - 32*b + 56*c + 21) (4*a - 6*b - 14*c - 1) (14*a + 7*b - 7*c + 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 32*b - 44*c - 14) (14*a - 10*b + 26*c + 13) (-7*a + b + 17*c + 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (17*a - 8*b + 28*c + 14) (-6*a - 26*b + 42*c + 13) (7*a - 7*b - 7*c + 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (17*a - 20*b + 28*c + 16) (4*a + 6*b + 14*c + 4) (8*a + 19*b - 35*c - 9) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 32*b - 52*c - 16) (-14*a + 6*b - 22*c - 11) (7*a - 7*b - 7*c + 2) h.1 h.2 (by unfold form; ring)

private lemma seven_102 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a + 1) (4*b - 6*c - 4) (3*c + 2) := by
  have cover : (0 ≤ 4*a - 20*b + 14*c + 13 ∧ 0 ≤ 14*a + 7*c + 9) ∨
      (0 ≤ 14*a + 16*b - 26*c - 13 ∧ 0 ≤ -7*a + 18*b - 17*c - 15) ∨
      (0 ≤ -6*a + 16*b - 42*c - 29 ∧ 0 ≤ 7*a - 14*b + 7*c + 9) ∨
      (0 ≤ 4*a + 20*b - 14*c - 10 ∧ 0 ≤ 8*a - 16*b + 35*c + 26) ∨
      (0 ≤ -14*a - 16*b + 22*c + 11 ∧ 0 ≤ 7*a - 14*b + 7*c + 9) := by omega
  rcases cover with h | h | h | h | h
  · exact seven_chart _ _ _ (5*a + 24*b - 56*c - 35) (4*a - 20*b + 14*c + 13) (14*a + 7*c + 9) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 12*b + 44*c + 30) (14*a + 16*b - 26*c - 13) (-7*a + 18*b - 17*c - 15) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (17*a + 20*b - 28*c - 14) (-6*a + 16*b - 42*c - 29) (7*a - 14*b + 7*c + 9) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (17*a + 8*b - 28*c - 12) (4*a + 20*b - 14*c - 10) (8*a - 16*b + 35*c + 26) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 20*b + 52*c + 36) (-14*a - 16*b + 22*c + 11) (7*a - 14*b + 7*c + 9) h.1 h.2 (by unfold form; ring)

private lemma seven_110 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a + 1) (4*b - 6*c + 1) (3*c) := by
  have cover : (0 ≤ 6*a - 26*b + 36*c - 3 ∧ 0 ≤ 13*a + 9*b - 20*c + 7) ∨
      (0 ≤ 14*a + 10*b - 4*c + 6 ∧ 0 ≤ -7*a + 21*b - 28*c + 2) ∨
      (0 ≤ 12*a - 20*b + 30*c ∧ 0 ≤ -10*a - 16*b + 31*c - 7) ∨
      (0 ≤ 4*b - 30*c + 3 ∧ 0 ≤ 24*b - 33*c + 5) ∨
      (0 ≤ 14*a + 16*b - 22*c + 8 ∧ 0 ≤ 7*a - 18*b + 37*c - 2) ∨
      (0 ≤ -16*a + 10*b - 16*c - 3 ∧ 0 ≤ 4*a + 15*b - 38*c + 6) := by omega
  rcases cover with h | h | h | h | h | h
  · exact seven_chart _ _ _ (7*a + 28*c) (6*a - 26*b + 36*c - 3) (13*a + 9*b - 20*c + 7) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 12*b - 44*c + 7) (14*a + 10*b - 4*c + 6) (-7*a + 21*b - 28*c + 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a + 8*b + 16*c + 1) (12*a - 20*b + 30*c) (-10*a - 16*b + 31*c - 7) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (21*a + 7) (4*b - 30*c + 3) (24*b - 33*c + 5) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 12*b - 8*c + 2) (14*a + 16*b - 22*c + 8) (7*a - 18*b + 37*c - 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a + 24*b - 16*c + 5) (-16*a + 10*b - 16*c - 3) (4*a + 15*b - 38*c + 6) h.1 h.2 (by unfold form; ring)

private lemma seven_111 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a + 1) (4*b - 6*c - 1) (3*c + 1) := by
  have cover : (0 ≤ 4*a - 6*b + 32*c + 9 ∧ 0 ≤ 14*a + 7*b - 14*c + 2) ∨
      (0 ≤ 4*b - 30*c - 7 ∧ 0 ≤ 14*a - 8*b + 11*c + 7) ∨
      (0 ≤ -10*a - 16*b + 38*c + 5 ∧ 0 ≤ 11*a - 2*b + 17*c + 8) ∨
      (0 ≤ -4*a + 26*b - 32*c - 7 ∧ 0 ≤ 14*a + 7*b - 14*c + 2) ∨
      (0 ≤ -10*a - 16*b + 10*c - 2 ∧ 0 ≤ 11*a - 2*b - 11*c + 1) := by omega
  rcases cover with h | h | h | h | h
  · exact seven_chart _ _ _ (5*a - 32*b + 40*c + 9) (4*a - 6*b + 32*c + 9) (14*a + 7*b - 14*c + 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 32*b - 44*c - 6) (4*b - 30*c - 7) (14*a - 8*b + 11*c + 7) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 28*b + 28*c + 7) (-10*a - 16*b + 38*c + 5) (11*a - 2*b + 17*c + 8) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a - 8*b + 40*c + 11) (-4*a + 26*b - 32*c - 7) (14*a + 7*b - 14*c + 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 28*b + 56*c + 14) (-10*a - 16*b + 10*c - 2) (11*a - 2*b - 11*c + 1) h.1 h.2 (by unfold form; ring)

private lemma seven_112 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a + 1) (4*b - 6*c - 3) (3*c + 2) := by
  have cover : (0 ≤ 4*a - 20*b + 14*c + 8 ∧ 0 ≤ 14*a + 7*c + 9) ∨
      (0 ≤ -6*a + 16*b - 6*c - 4 ∧ 0 ≤ 13*a - 2*b + 13*c + 12) ∨
      (0 ≤ 16*a + 10*b - 16*c - 3 ∧ 0 ≤ -4*a + 15*b - 38*c - 22) ∨
      (0 ≤ 12*a - 20*b + 30*c + 20 ∧ 0 ≤ -21*c - 12) ∨
      (0 ≤ 12*a - 20*b + 30*c + 20 ∧ 0 ≤ 10*a + 16*b - 17*c - 5) := by omega
  rcases cover with h | h | h | h | h
  · exact seven_chart _ _ _ (5*a + 24*b - 56*c - 29) (4*a - 20*b + 14*c + 8) (14*a + 7*c + 9) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 28*b - 56*c - 28) (-6*a + 16*b - 6*c - 4) (13*a - 2*b + 13*c + 12) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a - 24*b + 16*c + 9) (16*a + 10*b - 16*c - 3) (-4*a + 15*b - 38*c - 22) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (15*a + 24*b - 36*c - 14) (12*a - 20*b + 30*c + 20) (-21*c - 12) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a + 8*b - 40*c - 21) (12*a - 20*b + 30*c + 20) (10*a + 16*b - 17*c - 5) h.1 h.2 (by unfold form; ring)

private lemma seven_120 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a + 1) (4*b - 6*c + 2) (3*c) := by
  have cover : (0 ≤ 4*a + 26*b - 46*c + 14 ∧ 0 ≤ 14*a - 7*b + 7*c + 2) ∨
      (0 ≤ -6*a - 26*b + 42*c - 14 ∧ 0 ≤ 13*a - 9*b + 7*c + 1) ∨
      (0 ≤ 16*a - 4*b + 14*c + 3 ∧ 0 ≤ -4*a + 8*b + 7*c + 1) ∨
      (0 ≤ 12*a + 10*b - 30*c + 10 ∧ 0 ≤ 21*b - 21*c + 9) ∨
      (0 ≤ 16*a + 10*b - 14*c + 10 ∧ 0 ≤ 4*a - 15*b + 7*c - 4) := by omega
  rcases cover with h | h | h | h | h
  · exact seven_chart _ _ _ (5*a + 8*b + 16*c + 3) (4*a + 26*b - 46*c + 14) (14*a - 7*b + 7*c + 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 28*c) (-6*a - 26*b + 42*c - 14) (13*a - 9*b + 7*c + 1) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a + 32*b - 56*c + 17) (16*a - 4*b + 14*c + 3) (-4*a + 8*b + 7*c + 1) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (15*a - 12*b + 36*c - 2) (12*a + 10*b - 30*c + 10) (21*b - 21*c + 9) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a - 24*b + 56*c - 11) (16*a + 10*b - 14*c + 10) (4*a - 15*b + 7*c - 4) h.1 h.2 (by unfold form; ring)

private lemma seven_121 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a + 1) (4*b - 6*c) (3*c + 1) := by
  have cover : (0 ≤ 6*a + 16*b - 42*c - 3 ∧ 0 ≤ 13*a + 2*b + 7*c + 7) ∨
      (0 ≤ 14*a - 16*b + 26*c + 6 ∧ 0 ≤ -7*a - 14*b + 35*c + 2) ∨
      (0 ≤ 12*a + 10*b - 30*c ∧ 0 ≤ -10*a + b - 17*c - 7) ∨
      (0 ≤ 22*b - 18*c + 3 ∧ 0 ≤ -15*b + 39*c + 5) ∨
      (0 ≤ 14*a - 10*b + 26*c + 8 ∧ 0 ≤ 7*a - b - 17*c - 2) ∨
      (0 ≤ -16*a - 4*b + 14*c - 3 ∧ 0 ≤ 4*a + 8*b + 7*c + 6) := by omega
  rcases cover with h | h | h | h | h | h
  · exact seven_chart _ _ _ (7*a - 28*b + 28*c) (6*a + 16*b - 42*c - 3) (13*a + 2*b + 7*c + 7) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 20*b - 8*c + 7) (14*a - 16*b + 26*c + 6) (-7*a - 14*b + 35*c + 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a - 32*b + 40*c + 1) (12*a + 10*b - 30*c) (-10*a + b - 17*c - 7) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (21*a + 7) (22*b - 18*c + 3) (-15*b + 39*c + 5) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 32*b - 44*c + 2) (14*a - 10*b + 26*c + 8) (7*a - b - 17*c - 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a - 32*b + 56*c + 5) (-16*a - 4*b + 14*c - 3) (4*a + 8*b + 7*c + 6) h.1 h.2 (by unfold form; ring)

private lemma seven_122 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a + 1) (4*b - 6*c - 2) (3*c + 2) := by
  have cover : (0 ≤ 4*a - 20*b + 14*c + 3 ∧ 0 ≤ 14*a + 7*c + 9) ∨
      (0 ≤ 22*b - 18*c - 3 ∧ 0 ≤ 14*a + 5*b - 13*c - 1) ∨
      (0 ≤ -10*a - 6*b - 10*c - 11 ∧ 0 ≤ 11*a - 13*b + 11*c + 6) ∨
      (0 ≤ -4*a - 20*b + 46*c + 19 ∧ 0 ≤ 14*a + 7*c + 9) ∨
      (0 ≤ 14*a + 16*b - 26*c - 5 ∧ 0 ≤ -7*a + 18*b - 17*c - 6) := by omega
  rcases cover with h | h | h | h | h
  · exact seven_chart _ _ _ (5*a + 24*b - 56*c - 23) (4*a - 20*b + 14*c + 3) (14*a + 7*c + 9) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 20*b + 52*c + 26) (22*b - 18*c - 3) (14*a + 5*b - 13*c - 1) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 28*b - 56*c - 21) (-10*a - 6*b - 10*c - 11) (11*a - 13*b + 11*c + 6) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a - 24*b + 16*c + 3) (-4*a - 20*b + 46*c + 19) (14*a + 7*c + 9) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 12*b + 44*c + 24) (14*a + 16*b - 26*c - 5) (-7*a + 18*b - 17*c - 6) h.1 h.2 (by unfold form; ring)

private lemma seven_130 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a + 1) (4*b - 6*c + 3) (3*c) := by
  have cover : (0 ≤ 16*a + 4*b - 14*c + 9 ∧ 0 ≤ 2*a - 24*b + 35*c - 16) ∨
      (0 ≤ 6*a + 16*b - 42*c + 15 ∧ 0 ≤ 9*a - 18*b + 21*c - 9) ∨
      (0 ≤ -10*a + 22*b - 28*c + 12 ∧ 0 ≤ 11*a + 15*b - 28*c + 15) ∨
      (0 ≤ 16*a - 4*b + 14*c + 2 ∧ 0 ≤ -4*a + 8*b + 7*c + 3) ∨
      (0 ≤ 12*a - 20*b + 30*c - 10 ∧ 0 ≤ -10*a - 16*b + 31*c - 15) := by omega
  rcases cover with h | h | h | h | h
  · exact seven_chart _ _ _ (7*a + 28*c) (16*a + 4*b - 14*c + 9) (2*a - 24*b + 35*c - 16) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (15*a + 12*b + 12) (6*a + 16*b - 42*c + 15) (9*a - 18*b + 21*c - 9) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 28*c) (-10*a + 22*b - 28*c + 12) (11*a + 15*b - 28*c + 15) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a + 32*b - 56*c + 25) (16*a - 4*b + 14*c + 2) (-4*a + 8*b + 7*c + 3) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a + 8*b + 16*c + 5) (12*a - 20*b + 30*c - 10) (-10*a - 16*b + 31*c - 15) h.1 h.2 (by unfold form; ring)

private lemma seven_131 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a + 1) (4*b - 6*c + 1) (3*c + 1) := by
  have cover : (0 ≤ 16*a + 6*b - 16*c + 5 ∧ 0 ≤ 2*a + 13*b - 2*c + 8) ∨
      (0 ≤ 6*a + 10*b - 36*c - 1 ∧ 0 ≤ 9*a + 15*b - 12*c + 9) ∨
      (0 ≤ -10*a - 16*b + 10*c - 10 ∧ 0 ≤ 11*a - 2*b - 11*c) ∨
      (0 ≤ 16*a - 6*b + 16*c + 6 ∧ 0 ≤ -4*a - 23*b + 38*c - 5) ∨
      (0 ≤ 12*a + 10*b + 10 ∧ 0 ≤ -10*a + b + 14*c + 1) := by omega
  rcases cover with h | h | h | h | h
  · exact seven_chart _ _ _ (7*a - 28*b + 56*c) (16*a + 6*b - 16*c + 5) (2*a + 13*b - 2*c + 8) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (15*a - 24*b + 36*c) (6*a + 10*b - 36*c - 1) (9*a + 15*b - 12*c + 9) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 28*b + 56*c) (-10*a - 16*b + 10*c - 10) (11*a - 2*b - 11*c) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a - 8*b - 16*c - 7) (16*a - 6*b + 16*c + 6) (-4*a - 23*b + 38*c - 5) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a - 32*b + 56*c - 3) (12*a + 10*b + 10) (-10*a + b + 14*c + 1) h.1 h.2 (by unfold form; ring)

private lemma seven_132 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a + 1) (4*b - 6*c - 1) (3*c + 2) := by
  have cover : (0 ≤ 4*a + 26*b - 32*c - 2 ∧ 0 ≤ 14*a - 7*b + 14*c + 9) ∨
      (0 ≤ -6*a - 26*b + 36*c + 4 ∧ 0 ≤ 13*a - 9*b + 20*c + 11) ∨
      (0 ≤ 10*a + 22*b - 28*c ∧ 0 ≤ -11*a + 15*b - 28*c - 11) ∨
      (0 ≤ 6*a + 16*b - 42*c - 13 ∧ 0 ≤ 9*a - 18*b + 21*c + 5) ∨
      (0 ≤ -4*a - 20*b + 46*c + 14 ∧ 0 ≤ 14*a + 7*c + 9) := by omega
  rcases cover with h | h | h | h | h
  · exact seven_chart _ _ _ (5*a + 8*b - 40*c - 17) (4*a + 26*b - 32*c - 2) (14*a - 7*b + 14*c + 9) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 28*c - 14) (-6*a - 26*b + 36*c + 4) (13*a - 9*b + 20*c + 11) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 28*c - 14) (10*a + 22*b - 28*c) (-11*a + 15*b - 28*c - 11) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (15*a + 12*b + 12) (6*a + 16*b - 42*c - 13) (9*a - 18*b + 21*c + 5) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a - 24*b + 16*c - 3) (-4*a - 20*b + 46*c + 14) (14*a + 7*c + 9) h.1 h.2 (by unfold form; ring)

private lemma seven_200 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a + 2) (4*b - 6*c) (3*c) := by
  have cover : (0 ≤ 4*a - 6*b - 14*c + 5 ∧ 0 ≤ 14*a + 7*b - 7*c + 9) ∨
      (0 ≤ 14*a - 10*b + 26*c + 9 ∧ 0 ≤ -7*a + b + 17*c - 6) ∨
      (0 ≤ -26*b + 30*c + 2 ∧ 0 ≤ 14*a + 3*b - 11*c + 10) ∨
      (0 ≤ 6*a + 16*b - 42*c + 5 ∧ 0 ≤ 13*a + 2*b + 7*c + 8) ∨
      (0 ≤ -4*a - 20*b + 46*c - 3 ∧ 0 ≤ 14*a + 7*c + 9) ∨
      (0 ≤ -12*a - 20*b + 30*c - 7 ∧ 0 ≤ 10*a - 16*b + 31*c + 7) ∨
      (0 ≤ -14*a + 16*b - 22*c - 10 ∧ 0 ≤ 7*a + 18*b - 37*c + 5) := by omega
  rcases cover with h | h | h | h | h | h | h
  · exact seven_chart _ _ _ (5*a - 32*b + 56*c + 4) (4*a - 6*b - 14*c + 5) (14*a + 7*b - 7*c + 9) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 32*b - 44*c + 3) (14*a - 10*b + 26*c + 9) (-7*a + b + 17*c - 6) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 12*b + 44*c + 3) (-26*b + 30*c + 2) (14*a + 3*b - 11*c + 10) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 28*b + 28*c + 7) (6*a + 16*b - 42*c + 5) (13*a + 2*b + 7*c + 8) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a - 24*b + 16*c + 6) (-4*a - 20*b + 46*c - 3) (14*a + 7*c + 9) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a - 8*b - 16*c + 6) (-12*a - 20*b + 30*c - 7) (10*a - 16*b + 31*c + 7) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 12*b + 8*c + 2) (-14*a + 16*b - 22*c - 10) (7*a + 18*b - 37*c + 5) h.1 h.2 (by unfold form; ring)

private lemma seven_201 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a + 2) (4*b - 6*c - 2) (3*c + 1) := by
  have cover : (0 ≤ 16*a - 4*b - 2*c + 11 ∧ 0 ≤ 4*a - 8*b + 31*c + 12) ∨
      (0 ≤ 16*a - 10*b + 14*c + 16 ∧ 0 ≤ 2*a + 11*b - 35*c - 9) ∨
      (0 ≤ 16*a - 4*b + 14*c + 15 ∧ 0 ≤ -4*a + 8*b + 7*c - 2) ∨
      (0 ≤ -6*a + 16*b - 42*c - 17 ∧ 0 ≤ 9*a + 18*b - 21*c - 2) ∨
      (0 ≤ 14*a + 6*b - 22*c + 3 ∧ 0 ≤ -7*a - 7*b - 7*c - 5) ∨
      (0 ≤ 12*a - 20*b + 30*c + 19 ∧ 0 ≤ -10*a - 16*b + 31*c + 4) := by omega
  rcases cover with h | h | h | h | h | h
  · exact seven_chart _ _ _ (5*a + 32*b - 40*c - 12) (16*a - 4*b - 2*c + 11) (4*a - 8*b + 31*c + 12) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 28*b - 28*c - 7) (16*a - 10*b + 14*c + 16) (2*a + 11*b - 35*c - 9) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a + 32*b - 56*c - 16) (16*a - 4*b + 14*c + 15) (-4*a + 8*b + 7*c - 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (15*a - 12*b + 12) (-6*a + 16*b - 42*c - 17) (9*a + 18*b - 21*c - 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 32*b + 52*c + 23) (14*a + 6*b - 22*c + 3) (-7*a - 7*b - 7*c - 5) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a + 8*b + 16*c + 6) (12*a - 20*b + 30*c + 19) (-10*a - 16*b + 31*c + 4) h.1 h.2 (by unfold form; ring)

private lemma seven_202 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a + 2) (4*b - 6*c - 4) (3*c + 2) := by
  have cover : (0 ≤ 16*a - 6*b + 2*c + 13 ∧ 0 ≤ 4*a + 23*b - 31*c - 19) ∨
      (0 ≤ 16*a + 4*b - 14*c + 2 ∧ 0 ≤ 2*a - 24*b + 35*c + 26) ∨
      (0 ≤ 16*a + 10*b - 14*c + 1 ∧ 0 ≤ -4*a + 15*b - 7*c - 9) ∨
      (0 ≤ -6*a - 26*b + 42*c + 25 ∧ 0 ≤ 9*a - 3*b + 21*c + 19) ∨
      (0 ≤ 14*a - 16*b + 22*c + 25 ∧ 0 ≤ -7*a - 14*b + 7*c + 2) ∨
      (0 ≤ 12*a + 10*b - 30*c - 11 ∧ 0 ≤ -10*a + 15*b - 31*c - 27) := by omega
  rcases cover with h | h | h | h | h | h
  · exact seven_chart _ _ _ (5*a - 8*b + 40*c + 28) (16*a - 6*b + 2*c + 13) (4*a + 23*b - 31*c - 19) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 28*c + 21) (16*a + 4*b - 14*c + 2) (2*a - 24*b + 35*c + 26) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a - 24*b + 56*c + 40) (16*a + 10*b - 14*c + 1) (-4*a + 15*b - 7*c - 9) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (15*a - 12*b + 12) (-6*a - 26*b + 42*c + 25) (9*a - 3*b + 21*c + 19) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 20*b - 52*c - 29) (14*a - 16*b + 22*c + 25) (-7*a - 14*b + 7*c + 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a + 24*b - 16*c - 10) (12*a + 10*b - 30*c - 11) (-10*a + 15*b - 31*c - 27) h.1 h.2 (by unfold form; ring)

private lemma seven_210 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a + 2) (4*b - 6*c + 1) (3*c) := by
  have cover : (0 ≤ 4*a - 20*b + 14*c ∧ 0 ≤ 14*a + 7*c + 9) ∨
      (0 ≤ 28*b - 42*c + 6 ∧ 0 ≤ 14*a + 7*c + 9) ∨
      (0 ≤ -14*a - 14*c - 8 ∧ 0 ≤ 7*a + 14*b - 35*c + 9) ∨
      (0 ≤ -4*a - 20*b + 46*c - 8 ∧ 0 ≤ 14*a + 7*c + 9) ∨
      (0 ≤ -12*a - 20*b + 30*c - 12 ∧ 0 ≤ 10*a - 16*b + 31*c + 3) := by omega
  rcases cover with h | h | h | h | h
  · exact seven_chart _ _ _ (5*a + 24*b - 56*c + 10) (4*a - 20*b + 14*c) (14*a + 7*c + 9) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 28*c + 7) (28*b - 42*c + 6) (14*a + 7*c + 9) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 28*b + 28*c) (-14*a - 14*c - 8) (7*a + 14*b - 35*c + 9) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a - 24*b + 16*c) (-4*a - 20*b + 46*c - 8) (14*a + 7*c + 9) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a - 8*b - 16*c + 4) (-12*a - 20*b + 30*c - 12) (10*a - 16*b + 31*c + 3) h.1 h.2 (by unfold form; ring)

private lemma seven_211 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a + 2) (4*b - 6*c - 1) (3*c + 1) := by
  have cover : (0 ≤ 16*a - 4*b - 2*c + 10 ∧ 0 ≤ 4*a - 8*b + 31*c + 10) ∨
      (0 ≤ -6*a + 16*b - 42*c - 13 ∧ 0 ≤ 13*a - 2*b - 7*c + 7) ∨
      (0 ≤ 14*a + 14*c + 13 ∧ 0 ≤ -7*a + 14*b - 7*c - 5) ∨
      (0 ≤ 12*a - 20*b + 30*c + 14 ∧ 0 ≤ -21*c - 5) ∨
      (0 ≤ 12*a - 20*b + 30*c + 14 ∧ 0 ≤ -10*a - 16*b + 31*c) ∨
      (0 ≤ 4*a + 26*b - 32*c - 3 ∧ 0 ≤ -14*a + 7*b - 14*c - 12) := by omega
  rcases cover with h | h | h | h | h | h
  · exact seven_chart _ _ _ (5*a + 32*b - 40*c - 4) (16*a - 4*b - 2*c + 10) (4*a - 8*b + 31*c + 10) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 28*b - 28*c) (-6*a + 16*b - 42*c - 13) (13*a - 2*b - 7*c + 7) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 28*b - 56*c - 7) (14*a + 14*c + 13) (-7*a + 14*b - 7*c - 5) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (15*a + 24*b - 36*c + 3) (12*a - 20*b + 30*c + 14) (-21*c - 5) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a + 8*b + 16*c + 8) (12*a - 20*b + 30*c + 14) (-10*a - 16*b + 31*c) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a + 8*b - 40*c - 6) (4*a + 26*b - 32*c - 3) (-14*a + 7*b - 14*c - 12) h.1 h.2 (by unfold form; ring)

private lemma seven_212 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a + 2) (4*b - 6*c - 3) (3*c + 2) := by
  have cover : (0 ≤ 4*a - 6*b + 32*c + 21 ∧ 0 ≤ 14*a + 7*b - 14*c + 2) ∨
      (0 ≤ 14*a - 10*b + 4*c + 11 ∧ 0 ≤ -7*a + b - 20*c - 16) ∨
      (0 ≤ -26*b + 48*c + 26 ∧ 0 ≤ 14*a + 3*b + 2*c + 11) ∨
      (0 ≤ 6*a + 16*b - 42*c - 19 ∧ 0 ≤ 7*a + 14*b - 7*c + 2) ∨
      (0 ≤ -16*a - 4*b - 2*c - 12 ∧ 0 ≤ -4*a - 8*b + 31*c + 15) ∨
      (0 ≤ 14*a + 16*b - 22*c - 2 ∧ 0 ≤ 7*a - 18*b + 37*c + 25) := by omega
  rcases cover with h | h | h | h | h | h
  · exact seven_chart _ _ _ (5*a - 32*b + 40*c + 24) (4*a - 6*b + 32*c + 21) (14*a + 7*b - 14*c + 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 32*b - 52*c - 23) (14*a - 10*b + 4*c + 11) (-7*a + b - 20*c - 16) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 12*b - 8*c - 1) (-26*b + 48*c + 26) (14*a + 3*b + 2*c + 11) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (17*a - 20*b + 28*c + 26) (6*a + 16*b - 42*c - 19) (7*a + 14*b - 7*c + 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a - 32*b + 40*c + 24) (-16*a - 4*b - 2*c - 12) (-4*a - 8*b + 31*c + 15) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 12*b - 8*c - 1) (14*a + 16*b - 22*c - 2) (7*a - 18*b + 37*c + 25) h.1 h.2 (by unfold form; ring)

private lemma seven_220 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a + 2) (4*b - 6*c + 2) (3*c) := by
  have cover : (0 ≤ 4*a - 20*b + 14*c - 5 ∧ 0 ≤ 14*a + 7*c + 9) ∨
      (0 ≤ 14*a + 16*b - 26*c + 17 ∧ 0 ≤ -7*a + 18*b - 17*c + 3) ∨
      (0 ≤ 4*b - 30*c + 4 ∧ 0 ≤ 14*a - 8*b + 11*c + 6) ∨
      (0 ≤ 6*a + 10*b + 6*c + 7 ∧ 0 ≤ 7*a - 21*b + 35*c - 5) ∨
      (0 ≤ -16*a + 10*b - 14*c - 6 ∧ 0 ≤ -4*a - 15*b + 7*c - 8) ∨
      (0 ≤ 14*a - 10*b + 26*c + 4 ∧ 0 ≤ 7*a - b - 17*c + 6) := by omega
  rcases cover with h | h | h | h | h | h
  · exact seven_chart _ _ _ (5*a + 24*b - 56*c + 16) (4*a - 20*b + 14*c - 5) (14*a + 7*c + 9) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 12*b + 44*c - 3) (14*a + 16*b - 26*c + 17) (-7*a + 18*b - 17*c + 3) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 32*b - 44*c + 19) (4*b - 30*c + 4) (14*a - 8*b + 11*c + 6) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (17*a + 12*b - 32*c + 18) (6*a + 10*b + 6*c + 7) (7*a - 21*b + 35*c - 5) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a + 24*b - 56*c + 16) (-16*a + 10*b - 14*c - 6) (-4*a - 15*b + 7*c - 8) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 32*b - 44*c + 19) (14*a - 10*b + 26*c + 4) (7*a - b - 17*c + 6) h.1 h.2 (by unfold form; ring)

private lemma seven_221 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a + 2) (4*b - 6*c) (3*c + 1) := by
  have cover : (0 ≤ 4*a + 26*b - 46*c ∧ 0 ≤ 14*a - 7*b + 7*c + 9) ∨
      (0 ≤ -14*b + 42*c + 6 ∧ 0 ≤ 14*a - 7*b + 7*c + 9) ∨
      (0 ≤ -14*a + 14*b - 14*c - 8 ∧ 0 ≤ 7*a + 7*b + 7*c + 9) ∨
      (0 ≤ -4*a - 6*b - 14*c - 8 ∧ 0 ≤ 14*a - 7*b + 7*c + 9) ∨
      (0 ≤ -12*a + 10*b - 30*c - 12 ∧ 0 ≤ 10*a + b - 17*c + 3) := by omega
  rcases cover with h | h | h | h | h
  · exact seven_chart _ _ _ (5*a + 8*b + 16*c + 10) (4*a + 26*b - 46*c) (14*a - 7*b + 7*c + 9) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 28*b - 28*c + 7) (-14*b + 42*c + 6) (14*a - 7*b + 7*c + 9) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 28*b - 56*c) (-14*a + 14*b - 14*c - 8) (7*a + 7*b + 7*c + 9) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a + 32*b - 56*c) (-4*a - 6*b - 14*c - 8) (14*a - 7*b + 7*c + 9) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a + 32*b - 40*c + 4) (-12*a + 10*b - 30*c - 12) (10*a + b - 17*c + 3) h.1 h.2 (by unfold form; ring)

private lemma seven_222 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a + 2) (4*b - 6*c - 2) (3*c + 2) := by
  have cover : (0 ≤ 16*a + 10*b - 14*c + 6 ∧ 0 ≤ 4*a - 15*b + 7*c + 2) ∨
      (0 ≤ -6*a + 10*b + 6*c + 3 ∧ 0 ≤ 13*a + 11*b - 13*c + 5) ∨
      (0 ≤ 14*a - 14*b + 14*c + 13 ∧ 0 ≤ -7*a - 21*b + 35*c + 9) ∨
      (0 ≤ 12*a + 10*b - 30*c - 6 ∧ 0 ≤ 21*b - 21*c - 5) ∨
      (0 ≤ 12*a + 10*b - 30*c - 6 ∧ 0 ≤ -10*a + b - 17*c - 16) ∨
      (0 ≤ 4*a - 20*b + 46*c + 23 ∧ 0 ≤ -14*a + 7*c - 5) := by omega
  rcases cover with h | h | h | h | h | h
  · exact seven_chart _ _ _ (5*a - 24*b + 56*c + 28) (16*a + 10*b - 14*c + 6) (4*a - 15*b + 7*c + 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 28*b + 56*c + 28) (-6*a + 10*b + 6*c + 3) (13*a + 11*b - 13*c + 5) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 28*c + 21) (14*a - 14*b + 14*c + 13) (-7*a - 21*b + 35*c + 9) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (15*a - 12*b + 36*c + 27) (12*a + 10*b - 30*c - 6) (21*b - 21*c - 5) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a - 32*b + 40*c + 16) (12*a + 10*b - 30*c - 6) (-10*a + b - 17*c - 16) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a + 24*b - 16*c + 2) (4*a - 20*b + 46*c + 23) (-14*a + 7*c - 5) h.1 h.2 (by unfold form; ring)

private lemma seven_230 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a + 2) (4*b - 6*c + 3) (3*c) := by
  have cover : (0 ≤ 4*a - 20*b + 14*c - 10 ∧ 0 ≤ 14*a + 7*c + 9) ∨
      (0 ≤ 28*b - 42*c + 20 ∧ 0 ≤ 14*a + 7*c + 9) ∨
      (0 ≤ 16*a - 6*b + 16*c + 6 ∧ 0 ≤ -4*a - 23*b + 38*c - 19) ∨
      (0 ≤ -14*a - 14*c - 8 ∧ 0 ≤ 7*a + 14*b - 35*c + 16) ∨
      (0 ≤ -26*b + 48*c - 19 ∧ 0 ≤ 14*a - 3*b - 2*c + 8) := by omega
  rcases cover with h | h | h | h | h
  · exact seven_chart _ _ _ (5*a + 24*b - 56*c + 22) (4*a - 20*b + 14*c - 10) (14*a + 7*c + 9) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 28*c + 7) (28*b - 42*c + 20) (14*a + 7*c + 9) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a - 8*b - 16*c) (16*a - 6*b + 16*c + 6) (-4*a - 23*b + 38*c - 19) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 28*b + 28*c - 14) (-14*a - 14*c - 8) (7*a + 14*b - 35*c + 16) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 12*b + 8*c + 11) (-26*b + 48*c - 19) (14*a - 3*b - 2*c + 8) h.1 h.2 (by unfold form; ring)

private lemma seven_231 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a + 2) (4*b - 6*c + 1) (3*c + 1) := by
  have cover : (0 ≤ 4*a + 26*b - 32*c + 10 ∧ 0 ≤ 14*a - 7*b + 14*c + 9) ∨
      (0 ≤ -14*b - 8 ∧ 0 ≤ 14*a - 7*b + 14*c + 9) ∨
      (0 ≤ 16*a - 4*b + 14*c + 12 ∧ 0 ≤ -4*a + 8*b + 7*c + 4) ∨
      (0 ≤ -14*a + 14*b - 28*c - 8 ∧ 0 ≤ 7*a + 7*b - 28*c + 2) ∨
      (0 ≤ 4*b + 18*c + 7 ∧ 0 ≤ 14*a + 8*b - 13*c + 11) := by omega
  rcases cover with h | h | h | h | h
  · exact seven_chart _ _ _ (5*a + 8*b - 40*c - 2) (4*a + 26*b - 32*c + 10) (14*a - 7*b + 14*c + 9) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 28*b - 56*c + 7) (-14*b - 8) (14*a - 7*b + 14*c + 9) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a + 32*b - 56*c + 8) (16*a - 4*b + 14*c + 12) (-4*a + 8*b + 7*c + 4) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 28*b - 28*c + 14) (-14*a + 14*b - 28*c - 8) (7*a + 7*b - 28*c + 2) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 32*b + 52*c - 1) (4*b + 18*c + 7) (14*a + 8*b - 13*c + 11) h.1 h.2 (by unfold form; ring)

private lemma seven_232 (a b c : ℤ) (ha : 0 ≤ a) :
    ∃ X Y Z : ℕ, form X Y Z = 49 * form (3*a + 2) (4*b - 6*c - 1) (3*c + 2) := by
  have cover : (0 ≤ 16*a + 6*b - 16*c + 5 ∧ 0 ≤ 2*a + 13*b - 2*c + 8) ∨
      (0 ≤ 6*a - 26*b + 36*c + 10 ∧ 0 ≤ 9*a + 3*b + 12*c + 15) ∨
      (0 ≤ -10*a + 22*b - 28*c - 10 ∧ 0 ≤ 11*a + 15*b - 28*c) ∨
      (0 ≤ -10*a - 16*b + 10*c - 10 ∧ 0 ≤ 11*a - 2*b - 11*c) ∨
      (0 ≤ 4*a - 20*b + 46*c + 18 ∧ 0 ≤ -14*a + 7*c - 5) ∨
      (0 ≤ 6*a + 10*b - 36*c - 11 ∧ 0 ≤ 9*a + 15*b - 12*c + 8) := by omega
  rcases cover with h | h | h | h | h | h
  · exact seven_chart _ _ _ (7*a - 28*b + 56*c + 21) (16*a + 6*b - 16*c + 5) (2*a + 13*b - 2*c + 8) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (15*a + 12*b - 36*c - 4) (6*a - 26*b + 36*c + 10) (9*a + 3*b + 12*c + 15) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a + 28*c + 21) (-10*a + 22*b - 28*c - 10) (11*a + 15*b - 28*c) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (7*a - 28*b + 56*c + 21) (-10*a - 16*b + 10*c - 10) (11*a - 2*b - 11*c) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (5*a + 24*b - 16*c + 8) (4*a - 20*b + 46*c + 18) (-14*a + 7*c - 5) h.1 h.2 (by unfold form; ring)
  · exact seven_chart _ _ _ (15*a - 24*b + 36*c + 17) (6*a + 10*b - 36*c - 11) (9*a + 15*b - 12*c + 8) h.1 h.2 (by unfold form; ring)

/-- Every signed square, pentagonal and hexagonal representation lifts by dilation seven. -/
theorem seven_signed_form (x y z : ℤ) : ∃ X Y Z : ℕ, form X Y Z = 49 * form x y z := by
  suffices h : ∀ u : ℤ, 0 ≤ u → ∃ X Y Z : ℕ, form X Y Z = 49 * form u y z by
    simpa only [form, sq_abs] using h |x| (abs_nonneg x)
  intro u hu
  let a := u/3
  let b := (y+2*z)/4
  let c := z/3
  have ha : 0 ≤ a := by dsimp [a]; omega
  have hi : u = 3*a ∨ u = 3*a+1 ∨ u = 3*a+2 := by dsimp [a]; omega
  have he : y+2*z = 4*b ∨ y+2*z = 4*b+1 ∨ y+2*z = 4*b+2 ∨ y+2*z = 4*b+3 := by dsimp [b]; omega
  have hf : z = 3*c ∨ z = 3*c+1 ∨ z = 3*c+2 := by dsimp [c]; omega
  rcases hi with hi | hi | hi <;> rcases he with he | he | he | he <;> rcases hf with hf | hf | hf
  · have yu : y = 4*b - 6*c := by omega
    rw [hi, yu, hf]; exact seven_000 a b c ha
  · have yu : y = 4*b - 6*c - 2 := by omega
    rw [hi, yu, hf]; exact seven_001 a b c ha
  · have yu : y = 4*b - 6*c - 4 := by omega
    rw [hi, yu, hf]; exact seven_002 a b c ha
  · have yu : y = 4*b - 6*c + 1 := by omega
    rw [hi, yu, hf]; exact seven_010 a b c ha
  · have yu : y = 4*b - 6*c - 1 := by omega
    rw [hi, yu, hf]; exact seven_011 a b c ha
  · have yu : y = 4*b - 6*c - 3 := by omega
    rw [hi, yu, hf]; exact seven_012 a b c ha
  · have yu : y = 4*b - 6*c + 2 := by omega
    rw [hi, yu, hf]; exact seven_020 a b c ha
  · have yu : y = 4*b - 6*c := by omega
    rw [hi, yu, hf]; exact seven_021 a b c ha
  · have yu : y = 4*b - 6*c - 2 := by omega
    rw [hi, yu, hf]; exact seven_022 a b c ha
  · have yu : y = 4*b - 6*c + 3 := by omega
    rw [hi, yu, hf]; exact seven_030 a b c ha
  · have yu : y = 4*b - 6*c + 1 := by omega
    rw [hi, yu, hf]; exact seven_031 a b c ha
  · have yu : y = 4*b - 6*c - 1 := by omega
    rw [hi, yu, hf]; exact seven_032 a b c ha
  · have yu : y = 4*b - 6*c := by omega
    rw [hi, yu, hf]; exact seven_100 a b c ha
  · have yu : y = 4*b - 6*c - 2 := by omega
    rw [hi, yu, hf]; exact seven_101 a b c ha
  · have yu : y = 4*b - 6*c - 4 := by omega
    rw [hi, yu, hf]; exact seven_102 a b c ha
  · have yu : y = 4*b - 6*c + 1 := by omega
    rw [hi, yu, hf]; exact seven_110 a b c ha
  · have yu : y = 4*b - 6*c - 1 := by omega
    rw [hi, yu, hf]; exact seven_111 a b c ha
  · have yu : y = 4*b - 6*c - 3 := by omega
    rw [hi, yu, hf]; exact seven_112 a b c ha
  · have yu : y = 4*b - 6*c + 2 := by omega
    rw [hi, yu, hf]; exact seven_120 a b c ha
  · have yu : y = 4*b - 6*c := by omega
    rw [hi, yu, hf]; exact seven_121 a b c ha
  · have yu : y = 4*b - 6*c - 2 := by omega
    rw [hi, yu, hf]; exact seven_122 a b c ha
  · have yu : y = 4*b - 6*c + 3 := by omega
    rw [hi, yu, hf]; exact seven_130 a b c ha
  · have yu : y = 4*b - 6*c + 1 := by omega
    rw [hi, yu, hf]; exact seven_131 a b c ha
  · have yu : y = 4*b - 6*c - 1 := by omega
    rw [hi, yu, hf]; exact seven_132 a b c ha
  · have yu : y = 4*b - 6*c := by omega
    rw [hi, yu, hf]; exact seven_200 a b c ha
  · have yu : y = 4*b - 6*c - 2 := by omega
    rw [hi, yu, hf]; exact seven_201 a b c ha
  · have yu : y = 4*b - 6*c - 4 := by omega
    rw [hi, yu, hf]; exact seven_202 a b c ha
  · have yu : y = 4*b - 6*c + 1 := by omega
    rw [hi, yu, hf]; exact seven_210 a b c ha
  · have yu : y = 4*b - 6*c - 1 := by omega
    rw [hi, yu, hf]; exact seven_211 a b c ha
  · have yu : y = 4*b - 6*c - 3 := by omega
    rw [hi, yu, hf]; exact seven_212 a b c ha
  · have yu : y = 4*b - 6*c + 2 := by omega
    rw [hi, yu, hf]; exact seven_220 a b c ha
  · have yu : y = 4*b - 6*c := by omega
    rw [hi, yu, hf]; exact seven_221 a b c ha
  · have yu : y = 4*b - 6*c - 2 := by omega
    rw [hi, yu, hf]; exact seven_222 a b c ha
  · have yu : y = 4*b - 6*c + 3 := by omega
    rw [hi, yu, hf]; exact seven_230 a b c ha
  · have yu : y = 4*b - 6*c + 1 := by omega
    rw [hi, yu, hf]; exact seven_231 a b c ha
  · have yu : y = 4*b - 6*c - 1 := by omega
    rw [hi, yu, hf]; exact seven_232 a b c ha

#print axioms seven_signed_form
