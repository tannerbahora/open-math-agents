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
