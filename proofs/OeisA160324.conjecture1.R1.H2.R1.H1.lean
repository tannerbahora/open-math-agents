import OMAReductions.R_OeisA160324_conjecture1_R1_H2_R1
import Mathlib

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
