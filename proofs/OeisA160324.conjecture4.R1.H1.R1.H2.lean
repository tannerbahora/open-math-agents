import OMAReductions.R_OeisA160324_conjecture4_R1_H1_R1
import Mathlib

/-! Multiplication of the norm by 49 sends every signed triple into the
natural polygonal quadrant. The 36 residue cases use x modulo three,
y+2z modulo four, and z modulo three. Each affine formula preserves
the scaled quadratic form and its linear inequalities cover the case. -/
namespace Sun37
def form (x y z : ℤ) := 24*x^2+(6*y-1)^2+3*(4*z-1)^2
end Sun37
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

theorem OMA.solution : OMA.R_OeisA160324_conjecture4_R1_H1_R1.H2 := seven_signed_form
