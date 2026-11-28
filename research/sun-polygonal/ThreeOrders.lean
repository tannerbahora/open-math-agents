import Diagonal

namespace SunThree

open OeisA160324 (polygonalNumber)
abbrev Triple (R : Type*) := R × R × R
abbrev ordinary (n : ℕ) : Prop := ∃ x y z : ℕ, x^2+polygonalNumber 5 y+polygonalNumber 6 z=n
abbrev positiveFace (v : Triple ℤ) : Prop := 0 ≤ v.1-v.2.1 ∧ 0 ≤ v.1+v.2.1-2*v.2.2
abbrev admitted (v : Triple (ZMod 12)) : Prop :=
  2*(v.1+v.2.1+v.2.2)=0 ∧ 2*(v.1-v.2.1+1)=0 ∧ v.1+v.2.1-2*v.2.2+3=0
def residues (v : Triple ℤ) : Triple (ZMod 12) :=
  ((v.1:ZMod 12), (v.2.1:ZMod 12), (v.2.2:ZMod 12))

abbrev MapsIntoCone (scale : ℕ) : Prop :=
  ∀ a b c : ℤ, 0≤c → c≤b → b≤a → (a:ZMod 12)^2+(b:ZMod 12)^2+(c:ZMod 12)^2=2 →
    ∃ v : Triple ℤ, positiveFace v ∧ admitted (residues v) ∧
      v.1^2+v.2.1^2+v.2.2^2=(scale:ℤ)^2*(a^2+b^2+c^2)

/-- Invert the signed square map in the cone where the two polygonal indices are nonnegative. -/
lemma ordinary_of_vector (n : ℕ) (v : Triple ℤ) (face : positiveFace v)
    (h : admitted (residues v)) (hv : v.1^2+v.2.1^2+v.2.2^2=12*(n:ℤ)+2) : ordinary n := by
  have dw : (12:ℤ) ∣ 2*(v.1+v.2.1+v.2.2) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp (by push_cast; exact h.1)
  have dy : (12:ℤ) ∣ 2*(v.1-v.2.1+1) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp (by push_cast; exact h.2.1)
  have dz : (12:ℤ) ∣ v.1+v.2.1-2*v.2.2+3 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp (by push_cast; exact h.2.2)
  obtain ⟨w,hw⟩ := dw
  obtain ⟨y,hy⟩ := dy
  obtain ⟨z,hz⟩ := dz
  obtain ⟨hfy,hfz⟩ := face
  have y0 : 0≤y := by omega
  have z0 : 0≤z := by omega
  lift y to ℕ using y0 with y
  lift z to ℕ using z0 with z
  have h1 : v.1=3*(y:ℤ)+2*(z:ℤ)-1+2*w := by omega
  have h2 : v.2.1= -3*(y:ℤ)+2*(z:ℤ)+2*w := by omega
  have h3 : v.2.2= -4*(z:ℤ)+1+2*w := by omega
  rw [h1,h2,h3] at hv
  have p5 : 2*(polygonalNumber 5 y:ℤ)+3*(y:ℤ)=3*(y:ℤ)^2+2*(y:ℤ) := by
    exact_mod_cast SunPolygonal.twice_polygon 3 y
  have p6 : 2*(polygonalNumber 6 z:ℤ)+4*(z:ℤ)=4*(z:ℤ)^2+2*(z:ℤ) := by
    exact_mod_cast SunPolygonal.twice_polygon 4 z
  have absw : (w.natAbs:ℤ)^2=w^2 := by simp [sq_abs]
  refine ⟨w.natAbs,y,z,?_⟩
  exact_mod_cast (show (w.natAbs:ℤ)^2+(polygonalNumber 5 y:ℤ)+(polygonalNumber 6 z:ℤ)
      =(n:ℤ) by nlinarith only [hv,p5,p6,absw])

lemma from_maps (D C : ℕ) (scale : D^2=6*C+1) (maps : MapsIntoCone D) (t : ℕ) :
    ordinary (D^2*t+C) := by
  have allowed : ¬ ∃ d k : ℕ, 12*t+2=4^d*(8*k+7) := by
    rintro ⟨d,k,h⟩
    cases d with
    | zero => simp at h; omega
    | succ d =>
      have h' : 12*t+2=4*(4^d*(8*k+7)) := by rw [h,pow_succ]; ring
      omega
  obtain ⟨a,b,c,hs⟩ := Nat.exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven
    (12*t+2) allowed
  have finish (a b c : ℕ) (hba : b≤a) (hcb : c≤b) (hh : a^2+b^2+c^2=12*t+2) :
      ordinary (D^2*t+C) := by
    have hnorm : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2=12*(t:ℤ)+2 := by exact_mod_cast hh
    have e := congrArg (fun l : ℤ => (l : ZMod 12)) hnorm
    push_cast at e
    have hm : ((a:ℤ):ZMod 12)^2+((b:ℤ):ZMod 12)^2+((c:ℤ):ZMod 12)^2=2 := by
      push_cast
      simpa only [show (12:ZMod 12)=0 by decide, zero_mul, zero_add] using e
    obtain ⟨v,face,admitv,hv⟩ := maps (a:ℤ) (b:ℤ) (c:ℤ) (by positivity)
      (by exact_mod_cast hcb) (by exact_mod_cast hba) hm
    apply ordinary_of_vector _ v face admitv
    have eqD : (D:ℤ)^2=6*(C:ℤ)+1 := by exact_mod_cast scale
    push_cast
    rw [hv, hnorm, eqD]
    ring
  by_cases h1 : a≤b <;> by_cases h2 : b≤c <;> by_cases h3 : a≤c <;>
    first
    | exact finish a b c (by omega) (by omega) (by omega)
    | exact finish a c b (by omega) (by omega) (by omega)
    | exact finish b a c (by omega) (by omega) (by omega)
    | exact finish b c a (by omega) (by omega) (by omega)
    | exact finish c a b (by omega) (by omega) (by omega)
    | exact finish c b a (by omega) (by omega) (by omega)

namespace Scale7

/-- Integer similarities of the three-square form, applied in the indicated ring. -/
def rotate {R : Type*} [Ring R] (i : Fin 24) (a b c : R) : Triple R :=
  match i.val with
  | 0 => (-2*a+3*b+6*c, -3*a-6*b+2*c, -6*a+2*b-3*c)
  | 1 => (-2*a+6*b+3*c, -3*a+2*b-6*c, -6*a-3*b+2*c)
  | 2 => (3*a-2*b+6*c, 2*a-6*b-3*c, -6*a-3*b+2*c)
  | 3 => (7*c, -7*b, -7*a)
  | 4 => (7*b, -7*c, -7*a)
  | 5 => (3*a+6*b-2*c, 2*a-3*b-6*c, -6*a+2*b-3*c)
  | 6 => (6*a-3*b-2*c, -2*a-6*b+3*c, -3*a-2*b-6*c)
  | 7 => (6*a-2*b-3*c, -2*a+3*b-6*c, -3*a-6*b-2*c)
  | 8 => (2*a-3*b+6*c, -6*a+2*b+3*c, -3*a-6*b-2*c)
  | 9 => (2*a+6*b-3*c, -6*a+3*b+2*c, -3*a-2*b-6*c)
  | 10 => (2*a+6*b+3*c, -6*a+3*b-2*c, -3*a-2*b+6*c)
  | 11 => (6*a+2*b-3*c, 3*a-6*b+2*c, -2*a-3*b-6*c)
  | 12 => (7*a, 7*c, -7*b)
  | 13 => (3*a+2*b+6*c, -2*a-6*b+3*c, -6*a+3*b+2*c)
  | 14 => (7*a, 7*b, 7*c)
  | 15 => (6*a+3*b-2*c, 3*a-2*b+6*c, -2*a+6*b+3*c)
  | 16 => (7*b, 7*c, -7*a)
  | 17 => (2*a+6*b+3*c, -3*a-2*b+6*c, -6*a+3*b-2*c)
  | 18 => (3*a+2*b-6*c, -6*a+3*b-2*c, -2*a-6*b-3*c)
  | 19 => (3*a+6*b+2*c, 2*a-3*b+6*c, -6*a+2*b+3*c)
  | 20 => (7*a, 7*b, -7*c)
  | 21 => (-2*a-6*b+3*c, -3*a-2*b-6*c, -6*a+3*b+2*c)
  | 22 => (6*a+3*b-2*c, -3*a+2*b-6*c, 2*a-6*b-3*c)
  | _ => (-2*a-6*b-3*c, -3*a-2*b+6*c, -6*a+3*b-2*c)

def family (g : Fin 23) : List (Fin 24) :=
  match g.val with
  | 0 => [0]
  | 1 => [1]
  | 2 => [2]
  | 3 => [3]
  | 4 => [4]
  | 5 => [5]
  | 6 => [6]
  | 7 => [7]
  | 8 => [8]
  | 9 => [9]
  | 10 => [10]
  | 11 => [11]
  | 12 => [12]
  | 13 => [13]
  | 14 => [14]
  | 15 => [15]
  | 16 => [16]
  | 17 => [17]
  | 18 => [18]
  | 19 => [19]
  | 20 => [20]
  | 21 => [21, 22]
  | _ => [23, 22]

set_option maxHeartbeats 3000000 in
lemma norm (j : Fin 24) (a b c : ℤ) :
    let v := rotate j a b c
    v.1^2+v.2.1^2+v.2.2^2=7^2*(a^2+b^2+c^2) := by
  fin_cases j
  · change (-2*a+3*b+6*c)^2+(-3*a-6*b+2*c)^2+(-6*a+2*b-3*c)^2=7^2*(a^2+b^2+c^2)
    ring
  · change (-2*a+6*b+3*c)^2+(-3*a+2*b-6*c)^2+(-6*a-3*b+2*c)^2=7^2*(a^2+b^2+c^2)
    ring
  · change (3*a-2*b+6*c)^2+(2*a-6*b-3*c)^2+(-6*a-3*b+2*c)^2=7^2*(a^2+b^2+c^2)
    ring
  · change (7*c)^2+(-7*b)^2+(-7*a)^2=7^2*(a^2+b^2+c^2)
    ring
  · change (7*b)^2+(-7*c)^2+(-7*a)^2=7^2*(a^2+b^2+c^2)
    ring
  · change (3*a+6*b-2*c)^2+(2*a-3*b-6*c)^2+(-6*a+2*b-3*c)^2=7^2*(a^2+b^2+c^2)
    ring
  · change (6*a-3*b-2*c)^2+(-2*a-6*b+3*c)^2+(-3*a-2*b-6*c)^2=7^2*(a^2+b^2+c^2)
    ring
  · change (6*a-2*b-3*c)^2+(-2*a+3*b-6*c)^2+(-3*a-6*b-2*c)^2=7^2*(a^2+b^2+c^2)
    ring
  · change (2*a-3*b+6*c)^2+(-6*a+2*b+3*c)^2+(-3*a-6*b-2*c)^2=7^2*(a^2+b^2+c^2)
    ring
  · change (2*a+6*b-3*c)^2+(-6*a+3*b+2*c)^2+(-3*a-2*b-6*c)^2=7^2*(a^2+b^2+c^2)
    ring
  · change (2*a+6*b+3*c)^2+(-6*a+3*b-2*c)^2+(-3*a-2*b+6*c)^2=7^2*(a^2+b^2+c^2)
    ring
  · change (6*a+2*b-3*c)^2+(3*a-6*b+2*c)^2+(-2*a-3*b-6*c)^2=7^2*(a^2+b^2+c^2)
    ring
  · change (7*a)^2+(7*c)^2+(-7*b)^2=7^2*(a^2+b^2+c^2)
    ring
  · change (3*a+2*b+6*c)^2+(-2*a-6*b+3*c)^2+(-6*a+3*b+2*c)^2=7^2*(a^2+b^2+c^2)
    ring
  · change (7*a)^2+(7*b)^2+(7*c)^2=7^2*(a^2+b^2+c^2)
    ring
  · change (6*a+3*b-2*c)^2+(3*a-2*b+6*c)^2+(-2*a+6*b+3*c)^2=7^2*(a^2+b^2+c^2)
    ring
  · change (7*b)^2+(7*c)^2+(-7*a)^2=7^2*(a^2+b^2+c^2)
    ring
  · change (2*a+6*b+3*c)^2+(-3*a-2*b+6*c)^2+(-6*a+3*b-2*c)^2=7^2*(a^2+b^2+c^2)
    ring
  · change (3*a+2*b-6*c)^2+(-6*a+3*b-2*c)^2+(-2*a-6*b-3*c)^2=7^2*(a^2+b^2+c^2)
    ring
  · change (3*a+6*b+2*c)^2+(2*a-3*b+6*c)^2+(-6*a+2*b+3*c)^2=7^2*(a^2+b^2+c^2)
    ring
  · change (7*a)^2+(7*b)^2+(-7*c)^2=7^2*(a^2+b^2+c^2)
    ring
  · change (-2*a-6*b+3*c)^2+(-3*a-2*b-6*c)^2+(-6*a+3*b+2*c)^2=7^2*(a^2+b^2+c^2)
    ring
  · change (6*a+3*b-2*c)^2+(-3*a+2*b-6*c)^2+(2*a-6*b-3*c)^2=7^2*(a^2+b^2+c^2)
    ring
  · change (-2*a-6*b-3*c)^2+(-3*a-2*b+6*c)^2+(-6*a+3*b-2*c)^2=7^2*(a^2+b^2+c^2)
    ring

set_option maxHeartbeats 3000000 in
lemma cast_rotate (j : Fin 24) (a b c : ℤ) :
    rotate j (a : ZMod 12) (b : ZMod 12) (c : ZMod 12)=residues (rotate j a b c) := by
  fin_cases j
  · change (-2*(a:ZMod 12)+3*(b:ZMod 12)+6*(c:ZMod 12),-3*(a:ZMod 12)-6*(b:ZMod 12)+2*(c:ZMod 12),-6*(a:ZMod 12)+2*(b:ZMod 12)-3*(c:ZMod 12)) =
        (((-2*a+3*b+6*c:ℤ):ZMod 12),((-3*a-6*b+2*c:ℤ):ZMod 12),((-6*a+2*b-3*c:ℤ):ZMod 12))
    push_cast
    rfl
  · change (-2*(a:ZMod 12)+6*(b:ZMod 12)+3*(c:ZMod 12),-3*(a:ZMod 12)+2*(b:ZMod 12)-6*(c:ZMod 12),-6*(a:ZMod 12)-3*(b:ZMod 12)+2*(c:ZMod 12)) =
        (((-2*a+6*b+3*c:ℤ):ZMod 12),((-3*a+2*b-6*c:ℤ):ZMod 12),((-6*a-3*b+2*c:ℤ):ZMod 12))
    push_cast
    rfl
  · change (3*(a:ZMod 12)-2*(b:ZMod 12)+6*(c:ZMod 12),2*(a:ZMod 12)-6*(b:ZMod 12)-3*(c:ZMod 12),-6*(a:ZMod 12)-3*(b:ZMod 12)+2*(c:ZMod 12)) =
        (((3*a-2*b+6*c:ℤ):ZMod 12),((2*a-6*b-3*c:ℤ):ZMod 12),((-6*a-3*b+2*c:ℤ):ZMod 12))
    push_cast
    rfl
  · change (7*(c:ZMod 12),-7*(b:ZMod 12),-7*(a:ZMod 12)) =
        (((7*c:ℤ):ZMod 12),((-7*b:ℤ):ZMod 12),((-7*a:ℤ):ZMod 12))
    push_cast
    rfl
  · change (7*(b:ZMod 12),-7*(c:ZMod 12),-7*(a:ZMod 12)) =
        (((7*b:ℤ):ZMod 12),((-7*c:ℤ):ZMod 12),((-7*a:ℤ):ZMod 12))
    push_cast
    rfl
  · change (3*(a:ZMod 12)+6*(b:ZMod 12)-2*(c:ZMod 12),2*(a:ZMod 12)-3*(b:ZMod 12)-6*(c:ZMod 12),-6*(a:ZMod 12)+2*(b:ZMod 12)-3*(c:ZMod 12)) =
        (((3*a+6*b-2*c:ℤ):ZMod 12),((2*a-3*b-6*c:ℤ):ZMod 12),((-6*a+2*b-3*c:ℤ):ZMod 12))
    push_cast
    rfl
  · change (6*(a:ZMod 12)-3*(b:ZMod 12)-2*(c:ZMod 12),-2*(a:ZMod 12)-6*(b:ZMod 12)+3*(c:ZMod 12),-3*(a:ZMod 12)-2*(b:ZMod 12)-6*(c:ZMod 12)) =
        (((6*a-3*b-2*c:ℤ):ZMod 12),((-2*a-6*b+3*c:ℤ):ZMod 12),((-3*a-2*b-6*c:ℤ):ZMod 12))
    push_cast
    rfl
  · change (6*(a:ZMod 12)-2*(b:ZMod 12)-3*(c:ZMod 12),-2*(a:ZMod 12)+3*(b:ZMod 12)-6*(c:ZMod 12),-3*(a:ZMod 12)-6*(b:ZMod 12)-2*(c:ZMod 12)) =
        (((6*a-2*b-3*c:ℤ):ZMod 12),((-2*a+3*b-6*c:ℤ):ZMod 12),((-3*a-6*b-2*c:ℤ):ZMod 12))
    push_cast
    rfl
  · change (2*(a:ZMod 12)-3*(b:ZMod 12)+6*(c:ZMod 12),-6*(a:ZMod 12)+2*(b:ZMod 12)+3*(c:ZMod 12),-3*(a:ZMod 12)-6*(b:ZMod 12)-2*(c:ZMod 12)) =
        (((2*a-3*b+6*c:ℤ):ZMod 12),((-6*a+2*b+3*c:ℤ):ZMod 12),((-3*a-6*b-2*c:ℤ):ZMod 12))
    push_cast
    rfl
  · change (2*(a:ZMod 12)+6*(b:ZMod 12)-3*(c:ZMod 12),-6*(a:ZMod 12)+3*(b:ZMod 12)+2*(c:ZMod 12),-3*(a:ZMod 12)-2*(b:ZMod 12)-6*(c:ZMod 12)) =
        (((2*a+6*b-3*c:ℤ):ZMod 12),((-6*a+3*b+2*c:ℤ):ZMod 12),((-3*a-2*b-6*c:ℤ):ZMod 12))
    push_cast
    rfl
  · change (2*(a:ZMod 12)+6*(b:ZMod 12)+3*(c:ZMod 12),-6*(a:ZMod 12)+3*(b:ZMod 12)-2*(c:ZMod 12),-3*(a:ZMod 12)-2*(b:ZMod 12)+6*(c:ZMod 12)) =
        (((2*a+6*b+3*c:ℤ):ZMod 12),((-6*a+3*b-2*c:ℤ):ZMod 12),((-3*a-2*b+6*c:ℤ):ZMod 12))
    push_cast
    rfl
  · change (6*(a:ZMod 12)+2*(b:ZMod 12)-3*(c:ZMod 12),3*(a:ZMod 12)-6*(b:ZMod 12)+2*(c:ZMod 12),-2*(a:ZMod 12)-3*(b:ZMod 12)-6*(c:ZMod 12)) =
        (((6*a+2*b-3*c:ℤ):ZMod 12),((3*a-6*b+2*c:ℤ):ZMod 12),((-2*a-3*b-6*c:ℤ):ZMod 12))
    push_cast
    rfl
  · change (7*(a:ZMod 12),7*(c:ZMod 12),-7*(b:ZMod 12)) =
        (((7*a:ℤ):ZMod 12),((7*c:ℤ):ZMod 12),((-7*b:ℤ):ZMod 12))
    push_cast
    rfl
  · change (3*(a:ZMod 12)+2*(b:ZMod 12)+6*(c:ZMod 12),-2*(a:ZMod 12)-6*(b:ZMod 12)+3*(c:ZMod 12),-6*(a:ZMod 12)+3*(b:ZMod 12)+2*(c:ZMod 12)) =
        (((3*a+2*b+6*c:ℤ):ZMod 12),((-2*a-6*b+3*c:ℤ):ZMod 12),((-6*a+3*b+2*c:ℤ):ZMod 12))
    push_cast
    rfl
  · change (7*(a:ZMod 12),7*(b:ZMod 12),7*(c:ZMod 12)) =
        (((7*a:ℤ):ZMod 12),((7*b:ℤ):ZMod 12),((7*c:ℤ):ZMod 12))
    push_cast
    rfl
  · change (6*(a:ZMod 12)+3*(b:ZMod 12)-2*(c:ZMod 12),3*(a:ZMod 12)-2*(b:ZMod 12)+6*(c:ZMod 12),-2*(a:ZMod 12)+6*(b:ZMod 12)+3*(c:ZMod 12)) =
        (((6*a+3*b-2*c:ℤ):ZMod 12),((3*a-2*b+6*c:ℤ):ZMod 12),((-2*a+6*b+3*c:ℤ):ZMod 12))
    push_cast
    rfl
  · change (7*(b:ZMod 12),7*(c:ZMod 12),-7*(a:ZMod 12)) =
        (((7*b:ℤ):ZMod 12),((7*c:ℤ):ZMod 12),((-7*a:ℤ):ZMod 12))
    push_cast
    rfl
  · change (2*(a:ZMod 12)+6*(b:ZMod 12)+3*(c:ZMod 12),-3*(a:ZMod 12)-2*(b:ZMod 12)+6*(c:ZMod 12),-6*(a:ZMod 12)+3*(b:ZMod 12)-2*(c:ZMod 12)) =
        (((2*a+6*b+3*c:ℤ):ZMod 12),((-3*a-2*b+6*c:ℤ):ZMod 12),((-6*a+3*b-2*c:ℤ):ZMod 12))
    push_cast
    rfl
  · change (3*(a:ZMod 12)+2*(b:ZMod 12)-6*(c:ZMod 12),-6*(a:ZMod 12)+3*(b:ZMod 12)-2*(c:ZMod 12),-2*(a:ZMod 12)-6*(b:ZMod 12)-3*(c:ZMod 12)) =
        (((3*a+2*b-6*c:ℤ):ZMod 12),((-6*a+3*b-2*c:ℤ):ZMod 12),((-2*a-6*b-3*c:ℤ):ZMod 12))
    push_cast
    rfl
  · change (3*(a:ZMod 12)+6*(b:ZMod 12)+2*(c:ZMod 12),2*(a:ZMod 12)-3*(b:ZMod 12)+6*(c:ZMod 12),-6*(a:ZMod 12)+2*(b:ZMod 12)+3*(c:ZMod 12)) =
        (((3*a+6*b+2*c:ℤ):ZMod 12),((2*a-3*b+6*c:ℤ):ZMod 12),((-6*a+2*b+3*c:ℤ):ZMod 12))
    push_cast
    rfl
  · change (7*(a:ZMod 12),7*(b:ZMod 12),-7*(c:ZMod 12)) =
        (((7*a:ℤ):ZMod 12),((7*b:ℤ):ZMod 12),((-7*c:ℤ):ZMod 12))
    push_cast
    rfl
  · change (-2*(a:ZMod 12)-6*(b:ZMod 12)+3*(c:ZMod 12),-3*(a:ZMod 12)-2*(b:ZMod 12)-6*(c:ZMod 12),-6*(a:ZMod 12)+3*(b:ZMod 12)+2*(c:ZMod 12)) =
        (((-2*a-6*b+3*c:ℤ):ZMod 12),((-3*a-2*b-6*c:ℤ):ZMod 12),((-6*a+3*b+2*c:ℤ):ZMod 12))
    push_cast
    rfl
  · change (6*(a:ZMod 12)+3*(b:ZMod 12)-2*(c:ZMod 12),-3*(a:ZMod 12)+2*(b:ZMod 12)-6*(c:ZMod 12),2*(a:ZMod 12)-6*(b:ZMod 12)-3*(c:ZMod 12)) =
        (((6*a+3*b-2*c:ℤ):ZMod 12),((-3*a+2*b-6*c:ℤ):ZMod 12),((2*a-6*b-3*c:ℤ):ZMod 12))
    push_cast
    rfl
  · change (-2*(a:ZMod 12)-6*(b:ZMod 12)-3*(c:ZMod 12),-3*(a:ZMod 12)-2*(b:ZMod 12)+6*(c:ZMod 12),-6*(a:ZMod 12)+3*(b:ZMod 12)-2*(c:ZMod 12)) =
        (((-2*a-6*b-3*c:ℤ):ZMod 12),((-3*a-2*b+6*c:ℤ):ZMod 12),((-6*a+3*b-2*c:ℤ):ZMod 12))
    push_cast
    rfl

def fits (g : Fin 23) (a b c : ZMod 12) : Bool :=
  (family g).all fun j => decide (admitted (rotate j a b c))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma residue_certificate : ∀ a b c : ZMod 12, a^2+b^2+c^2=2 → ∃ g : Fin 23, fits g a b c=true := by
  decide +kernel

set_option maxHeartbeats 3000000 in
lemma enters_cone (g : Fin 23) (a b c : ℤ) (hc : 0≤c) (hcb : c≤b) (hba : b≤a) :
    ∃ j ∈ family g, positiveFace (rotate j a b c) := by
  fin_cases g
  · refine ⟨0, by decide, ?_⟩
    change (0≤(-2*a+3*b+6*c)-(-3*a-6*b+2*c) ∧ 0≤(-2*a+3*b+6*c)+(-3*a-6*b+2*c)-2*(-6*a+2*b-3*c))
    constructor <;> omega
  · refine ⟨1, by decide, ?_⟩
    change (0≤(-2*a+6*b+3*c)-(-3*a+2*b-6*c) ∧ 0≤(-2*a+6*b+3*c)+(-3*a+2*b-6*c)-2*(-6*a-3*b+2*c))
    constructor <;> omega
  · refine ⟨2, by decide, ?_⟩
    change (0≤(3*a-2*b+6*c)-(2*a-6*b-3*c) ∧ 0≤(3*a-2*b+6*c)+(2*a-6*b-3*c)-2*(-6*a-3*b+2*c))
    constructor <;> omega
  · refine ⟨3, by decide, ?_⟩
    change (0≤(7*c)-(-7*b) ∧ 0≤(7*c)+(-7*b)-2*(-7*a))
    constructor <;> omega
  · refine ⟨4, by decide, ?_⟩
    change (0≤(7*b)-(-7*c) ∧ 0≤(7*b)+(-7*c)-2*(-7*a))
    constructor <;> omega
  · refine ⟨5, by decide, ?_⟩
    change (0≤(3*a+6*b-2*c)-(2*a-3*b-6*c) ∧ 0≤(3*a+6*b-2*c)+(2*a-3*b-6*c)-2*(-6*a+2*b-3*c))
    constructor <;> omega
  · refine ⟨6, by decide, ?_⟩
    change (0≤(6*a-3*b-2*c)-(-2*a-6*b+3*c) ∧ 0≤(6*a-3*b-2*c)+(-2*a-6*b+3*c)-2*(-3*a-2*b-6*c))
    constructor <;> omega
  · refine ⟨7, by decide, ?_⟩
    change (0≤(6*a-2*b-3*c)-(-2*a+3*b-6*c) ∧ 0≤(6*a-2*b-3*c)+(-2*a+3*b-6*c)-2*(-3*a-6*b-2*c))
    constructor <;> omega
  · refine ⟨8, by decide, ?_⟩
    change (0≤(2*a-3*b+6*c)-(-6*a+2*b+3*c) ∧ 0≤(2*a-3*b+6*c)+(-6*a+2*b+3*c)-2*(-3*a-6*b-2*c))
    constructor <;> omega
  · refine ⟨9, by decide, ?_⟩
    change (0≤(2*a+6*b-3*c)-(-6*a+3*b+2*c) ∧ 0≤(2*a+6*b-3*c)+(-6*a+3*b+2*c)-2*(-3*a-2*b-6*c))
    constructor <;> omega
  · refine ⟨10, by decide, ?_⟩
    change (0≤(2*a+6*b+3*c)-(-6*a+3*b-2*c) ∧ 0≤(2*a+6*b+3*c)+(-6*a+3*b-2*c)-2*(-3*a-2*b+6*c))
    constructor <;> omega
  · refine ⟨11, by decide, ?_⟩
    change (0≤(6*a+2*b-3*c)-(3*a-6*b+2*c) ∧ 0≤(6*a+2*b-3*c)+(3*a-6*b+2*c)-2*(-2*a-3*b-6*c))
    constructor <;> omega
  · refine ⟨12, by decide, ?_⟩
    change (0≤(7*a)-(7*c) ∧ 0≤(7*a)+(7*c)-2*(-7*b))
    constructor <;> omega
  · refine ⟨13, by decide, ?_⟩
    change (0≤(3*a+2*b+6*c)-(-2*a-6*b+3*c) ∧ 0≤(3*a+2*b+6*c)+(-2*a-6*b+3*c)-2*(-6*a+3*b+2*c))
    constructor <;> omega
  · refine ⟨14, by decide, ?_⟩
    change (0≤(7*a)-(7*b) ∧ 0≤(7*a)+(7*b)-2*(7*c))
    constructor <;> omega
  · refine ⟨15, by decide, ?_⟩
    change (0≤(6*a+3*b-2*c)-(3*a-2*b+6*c) ∧ 0≤(6*a+3*b-2*c)+(3*a-2*b+6*c)-2*(-2*a+6*b+3*c))
    constructor <;> omega
  · refine ⟨16, by decide, ?_⟩
    change (0≤(7*b)-(7*c) ∧ 0≤(7*b)+(7*c)-2*(-7*a))
    constructor <;> omega
  · refine ⟨17, by decide, ?_⟩
    change (0≤(2*a+6*b+3*c)-(-3*a-2*b+6*c) ∧ 0≤(2*a+6*b+3*c)+(-3*a-2*b+6*c)-2*(-6*a+3*b-2*c))
    constructor <;> omega
  · refine ⟨18, by decide, ?_⟩
    change (0≤(3*a+2*b-6*c)-(-6*a+3*b-2*c) ∧ 0≤(3*a+2*b-6*c)+(-6*a+3*b-2*c)-2*(-2*a-6*b-3*c))
    constructor <;> omega
  · refine ⟨19, by decide, ?_⟩
    change (0≤(3*a+6*b+2*c)-(2*a-3*b+6*c) ∧ 0≤(3*a+6*b+2*c)+(2*a-3*b+6*c)-2*(-6*a+2*b+3*c))
    constructor <;> omega
  · refine ⟨20, by decide, ?_⟩
    change (0≤(7*a)-(7*b) ∧ 0≤(7*a)+(7*b)-2*(-7*c))
    constructor <;> omega
  · have h : positiveFace (rotate 21 a b c) ∨ positiveFace (rotate 22 a b c) := by
      change (0≤(-2*a-6*b+3*c)-(-3*a-2*b-6*c) ∧ 0≤(-2*a-6*b+3*c)+(-3*a-2*b-6*c)-2*(-6*a+3*b+2*c)) ∨ (0≤(6*a+3*b-2*c)-(-3*a+2*b-6*c) ∧ 0≤(6*a+3*b-2*c)+(-3*a+2*b-6*c)-2*(2*a-6*b-3*c))
      omega
    rcases h with h | h
    · exact ⟨21, by decide, h⟩
    · exact ⟨22, by decide, h⟩
  · have h : positiveFace (rotate 23 a b c) ∨ positiveFace (rotate 22 a b c) := by
      change (0≤(-2*a-6*b-3*c)-(-3*a-2*b+6*c) ∧ 0≤(-2*a-6*b-3*c)+(-3*a-2*b+6*c)-2*(-6*a+3*b-2*c)) ∨ (0≤(6*a+3*b-2*c)-(-3*a+2*b-6*c) ∧ 0≤(6*a+3*b-2*c)+(-3*a+2*b-6*c)-2*(2*a-6*b-3*c))
      omega
    rcases h with h | h
    · exact ⟨23, by decide, h⟩
    · exact ⟨22, by decide, h⟩

lemma certificate : MapsIntoCone 7 := by
  intro a b c hc hcb hba eqn
  obtain ⟨g,ok⟩ := residue_certificate _ _ _ eqn
  obtain ⟨j,mem,face⟩ := enters_cone g a b c hc hcb hba
  have hj := (List.all_eq_true.mp ok) j mem
  have hr : admitted (rotate j (a:ZMod 12) (b:ZMod 12) (c:ZMod 12)) := of_decide_eq_true hj
  rw [cast_rotate] at hr
  exact ⟨rotate j a b c,face,hr,norm j a b c⟩

end Scale7

namespace Scale13

/-- Integer similarities of the three-square form, applied in the indicated ring. -/
def rotate {R : Type*} [Ring R] (i : Fin 19) (a b c : R) : Triple R :=
  match i.val with
  | 0 => (-3*a+4*b+12*c, -4*a-12*b+3*c, -12*a+3*b-4*c)
  | 1 => (-5*b+12*c, -12*b-5*c, -13*a)
  | 2 => (13*c, -13*b, -13*a)
  | 3 => (5*b+12*c, -12*b+5*c, -13*a)
  | 4 => (13*b, 13*c, -13*a)
  | 5 => (4*a+12*b-3*c, 3*a-4*b-12*c, -12*a+3*b-4*c)
  | 6 => (12*a+4*b+3*c, -3*a+12*b-4*c, 4*a-3*b-12*c)
  | 7 => (13*a, 12*b-5*c, -5*b-12*c)
  | 8 => (12*b+5*c, -5*b+12*c, -13*a)
  | 9 => (12*a+4*b-3*c, 3*a-12*b-4*c, -4*a+3*b-12*c)
  | 10 => (-3*a+12*b+4*c, -4*a+3*b-12*c, -12*a-4*b+3*c)
  | 11 => (12*b-5*c, -5*b-12*c, -13*a)
  | 12 => (13*b, -5*a-12*c, -12*a+5*c)
  | 13 => (12*a-4*b+3*c, -4*a-3*b+12*c, -3*a-12*b-4*c)
  | 14 => (12*a+4*b-3*c, -3*a+12*b+4*c, 4*a-3*b+12*c)
  | 15 => (13*b, -13*c, -13*a)
  | 16 => (13*a, -13*c, -13*b)
  | 17 => (5*b-12*c, -12*b-5*c, -13*a)
  | _ => (12*a+3*b-4*c, -4*a+12*b-3*c, -3*a-4*b-12*c)

def family (g : Fin 19) : List (Fin 19) :=
  match g.val with
  | 0 => [0]
  | 1 => [1]
  | 2 => [2]
  | 3 => [3]
  | 4 => [4]
  | 5 => [5]
  | 6 => [6]
  | 7 => [7]
  | 8 => [8]
  | 9 => [9]
  | 10 => [10]
  | 11 => [11]
  | 12 => [12]
  | 13 => [13]
  | 14 => [14]
  | 15 => [15]
  | 16 => [16]
  | 17 => [17]
  | _ => [18]

set_option maxHeartbeats 3000000 in
lemma norm (j : Fin 19) (a b c : ℤ) :
    let v := rotate j a b c
    v.1^2+v.2.1^2+v.2.2^2=13^2*(a^2+b^2+c^2) := by
  fin_cases j
  · change (-3*a+4*b+12*c)^2+(-4*a-12*b+3*c)^2+(-12*a+3*b-4*c)^2=13^2*(a^2+b^2+c^2)
    ring
  · change (-5*b+12*c)^2+(-12*b-5*c)^2+(-13*a)^2=13^2*(a^2+b^2+c^2)
    ring
  · change (13*c)^2+(-13*b)^2+(-13*a)^2=13^2*(a^2+b^2+c^2)
    ring
  · change (5*b+12*c)^2+(-12*b+5*c)^2+(-13*a)^2=13^2*(a^2+b^2+c^2)
    ring
  · change (13*b)^2+(13*c)^2+(-13*a)^2=13^2*(a^2+b^2+c^2)
    ring
  · change (4*a+12*b-3*c)^2+(3*a-4*b-12*c)^2+(-12*a+3*b-4*c)^2=13^2*(a^2+b^2+c^2)
    ring
  · change (12*a+4*b+3*c)^2+(-3*a+12*b-4*c)^2+(4*a-3*b-12*c)^2=13^2*(a^2+b^2+c^2)
    ring
  · change (13*a)^2+(12*b-5*c)^2+(-5*b-12*c)^2=13^2*(a^2+b^2+c^2)
    ring
  · change (12*b+5*c)^2+(-5*b+12*c)^2+(-13*a)^2=13^2*(a^2+b^2+c^2)
    ring
  · change (12*a+4*b-3*c)^2+(3*a-12*b-4*c)^2+(-4*a+3*b-12*c)^2=13^2*(a^2+b^2+c^2)
    ring
  · change (-3*a+12*b+4*c)^2+(-4*a+3*b-12*c)^2+(-12*a-4*b+3*c)^2=13^2*(a^2+b^2+c^2)
    ring
  · change (12*b-5*c)^2+(-5*b-12*c)^2+(-13*a)^2=13^2*(a^2+b^2+c^2)
    ring
  · change (13*b)^2+(-5*a-12*c)^2+(-12*a+5*c)^2=13^2*(a^2+b^2+c^2)
    ring
  · change (12*a-4*b+3*c)^2+(-4*a-3*b+12*c)^2+(-3*a-12*b-4*c)^2=13^2*(a^2+b^2+c^2)
    ring
  · change (12*a+4*b-3*c)^2+(-3*a+12*b+4*c)^2+(4*a-3*b+12*c)^2=13^2*(a^2+b^2+c^2)
    ring
  · change (13*b)^2+(-13*c)^2+(-13*a)^2=13^2*(a^2+b^2+c^2)
    ring
  · change (13*a)^2+(-13*c)^2+(-13*b)^2=13^2*(a^2+b^2+c^2)
    ring
  · change (5*b-12*c)^2+(-12*b-5*c)^2+(-13*a)^2=13^2*(a^2+b^2+c^2)
    ring
  · change (12*a+3*b-4*c)^2+(-4*a+12*b-3*c)^2+(-3*a-4*b-12*c)^2=13^2*(a^2+b^2+c^2)
    ring

set_option maxHeartbeats 3000000 in
lemma cast_rotate (j : Fin 19) (a b c : ℤ) :
    rotate j (a : ZMod 12) (b : ZMod 12) (c : ZMod 12)=residues (rotate j a b c) := by
  fin_cases j
  · change (-3*(a:ZMod 12)+4*(b:ZMod 12)+12*(c:ZMod 12),-4*(a:ZMod 12)-12*(b:ZMod 12)+3*(c:ZMod 12),-12*(a:ZMod 12)+3*(b:ZMod 12)-4*(c:ZMod 12)) =
        (((-3*a+4*b+12*c:ℤ):ZMod 12),((-4*a-12*b+3*c:ℤ):ZMod 12),((-12*a+3*b-4*c:ℤ):ZMod 12))
    push_cast
    rfl
  · change (-5*(b:ZMod 12)+12*(c:ZMod 12),-12*(b:ZMod 12)-5*(c:ZMod 12),-13*(a:ZMod 12)) =
        (((-5*b+12*c:ℤ):ZMod 12),((-12*b-5*c:ℤ):ZMod 12),((-13*a:ℤ):ZMod 12))
    push_cast
    rfl
  · change (13*(c:ZMod 12),-13*(b:ZMod 12),-13*(a:ZMod 12)) =
        (((13*c:ℤ):ZMod 12),((-13*b:ℤ):ZMod 12),((-13*a:ℤ):ZMod 12))
    push_cast
    rfl
  · change (5*(b:ZMod 12)+12*(c:ZMod 12),-12*(b:ZMod 12)+5*(c:ZMod 12),-13*(a:ZMod 12)) =
        (((5*b+12*c:ℤ):ZMod 12),((-12*b+5*c:ℤ):ZMod 12),((-13*a:ℤ):ZMod 12))
    push_cast
    rfl
  · change (13*(b:ZMod 12),13*(c:ZMod 12),-13*(a:ZMod 12)) =
        (((13*b:ℤ):ZMod 12),((13*c:ℤ):ZMod 12),((-13*a:ℤ):ZMod 12))
    push_cast
    rfl
  · change (4*(a:ZMod 12)+12*(b:ZMod 12)-3*(c:ZMod 12),3*(a:ZMod 12)-4*(b:ZMod 12)-12*(c:ZMod 12),-12*(a:ZMod 12)+3*(b:ZMod 12)-4*(c:ZMod 12)) =
        (((4*a+12*b-3*c:ℤ):ZMod 12),((3*a-4*b-12*c:ℤ):ZMod 12),((-12*a+3*b-4*c:ℤ):ZMod 12))
    push_cast
    rfl
  · change (12*(a:ZMod 12)+4*(b:ZMod 12)+3*(c:ZMod 12),-3*(a:ZMod 12)+12*(b:ZMod 12)-4*(c:ZMod 12),4*(a:ZMod 12)-3*(b:ZMod 12)-12*(c:ZMod 12)) =
        (((12*a+4*b+3*c:ℤ):ZMod 12),((-3*a+12*b-4*c:ℤ):ZMod 12),((4*a-3*b-12*c:ℤ):ZMod 12))
    push_cast
    rfl
  · change (13*(a:ZMod 12),12*(b:ZMod 12)-5*(c:ZMod 12),-5*(b:ZMod 12)-12*(c:ZMod 12)) =
        (((13*a:ℤ):ZMod 12),((12*b-5*c:ℤ):ZMod 12),((-5*b-12*c:ℤ):ZMod 12))
    push_cast
    rfl
  · change (12*(b:ZMod 12)+5*(c:ZMod 12),-5*(b:ZMod 12)+12*(c:ZMod 12),-13*(a:ZMod 12)) =
        (((12*b+5*c:ℤ):ZMod 12),((-5*b+12*c:ℤ):ZMod 12),((-13*a:ℤ):ZMod 12))
    push_cast
    rfl
  · change (12*(a:ZMod 12)+4*(b:ZMod 12)-3*(c:ZMod 12),3*(a:ZMod 12)-12*(b:ZMod 12)-4*(c:ZMod 12),-4*(a:ZMod 12)+3*(b:ZMod 12)-12*(c:ZMod 12)) =
        (((12*a+4*b-3*c:ℤ):ZMod 12),((3*a-12*b-4*c:ℤ):ZMod 12),((-4*a+3*b-12*c:ℤ):ZMod 12))
    push_cast
    rfl
  · change (-3*(a:ZMod 12)+12*(b:ZMod 12)+4*(c:ZMod 12),-4*(a:ZMod 12)+3*(b:ZMod 12)-12*(c:ZMod 12),-12*(a:ZMod 12)-4*(b:ZMod 12)+3*(c:ZMod 12)) =
        (((-3*a+12*b+4*c:ℤ):ZMod 12),((-4*a+3*b-12*c:ℤ):ZMod 12),((-12*a-4*b+3*c:ℤ):ZMod 12))
    push_cast
    rfl
  · change (12*(b:ZMod 12)-5*(c:ZMod 12),-5*(b:ZMod 12)-12*(c:ZMod 12),-13*(a:ZMod 12)) =
        (((12*b-5*c:ℤ):ZMod 12),((-5*b-12*c:ℤ):ZMod 12),((-13*a:ℤ):ZMod 12))
    push_cast
    rfl
  · change (13*(b:ZMod 12),-5*(a:ZMod 12)-12*(c:ZMod 12),-12*(a:ZMod 12)+5*(c:ZMod 12)) =
        (((13*b:ℤ):ZMod 12),((-5*a-12*c:ℤ):ZMod 12),((-12*a+5*c:ℤ):ZMod 12))
    push_cast
    rfl
  · change (12*(a:ZMod 12)-4*(b:ZMod 12)+3*(c:ZMod 12),-4*(a:ZMod 12)-3*(b:ZMod 12)+12*(c:ZMod 12),-3*(a:ZMod 12)-12*(b:ZMod 12)-4*(c:ZMod 12)) =
        (((12*a-4*b+3*c:ℤ):ZMod 12),((-4*a-3*b+12*c:ℤ):ZMod 12),((-3*a-12*b-4*c:ℤ):ZMod 12))
    push_cast
    rfl
  · change (12*(a:ZMod 12)+4*(b:ZMod 12)-3*(c:ZMod 12),-3*(a:ZMod 12)+12*(b:ZMod 12)+4*(c:ZMod 12),4*(a:ZMod 12)-3*(b:ZMod 12)+12*(c:ZMod 12)) =
        (((12*a+4*b-3*c:ℤ):ZMod 12),((-3*a+12*b+4*c:ℤ):ZMod 12),((4*a-3*b+12*c:ℤ):ZMod 12))
    push_cast
    rfl
  · change (13*(b:ZMod 12),-13*(c:ZMod 12),-13*(a:ZMod 12)) =
        (((13*b:ℤ):ZMod 12),((-13*c:ℤ):ZMod 12),((-13*a:ℤ):ZMod 12))
    push_cast
    rfl
  · change (13*(a:ZMod 12),-13*(c:ZMod 12),-13*(b:ZMod 12)) =
        (((13*a:ℤ):ZMod 12),((-13*c:ℤ):ZMod 12),((-13*b:ℤ):ZMod 12))
    push_cast
    rfl
  · change (5*(b:ZMod 12)-12*(c:ZMod 12),-12*(b:ZMod 12)-5*(c:ZMod 12),-13*(a:ZMod 12)) =
        (((5*b-12*c:ℤ):ZMod 12),((-12*b-5*c:ℤ):ZMod 12),((-13*a:ℤ):ZMod 12))
    push_cast
    rfl
  · change (12*(a:ZMod 12)+3*(b:ZMod 12)-4*(c:ZMod 12),-4*(a:ZMod 12)+12*(b:ZMod 12)-3*(c:ZMod 12),-3*(a:ZMod 12)-4*(b:ZMod 12)-12*(c:ZMod 12)) =
        (((12*a+3*b-4*c:ℤ):ZMod 12),((-4*a+12*b-3*c:ℤ):ZMod 12),((-3*a-4*b-12*c:ℤ):ZMod 12))
    push_cast
    rfl

def fits (g : Fin 19) (a b c : ZMod 12) : Bool :=
  (family g).all fun j => decide (admitted (rotate j a b c))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma residue_certificate : ∀ a b c : ZMod 12, a^2+b^2+c^2=2 → ∃ g : Fin 19, fits g a b c=true := by
  decide +kernel

set_option maxHeartbeats 3000000 in
lemma enters_cone (g : Fin 19) (a b c : ℤ) (hc : 0≤c) (hcb : c≤b) (hba : b≤a) :
    ∃ j ∈ family g, positiveFace (rotate j a b c) := by
  fin_cases g
  · refine ⟨0, by decide, ?_⟩
    change (0≤(-3*a+4*b+12*c)-(-4*a-12*b+3*c) ∧ 0≤(-3*a+4*b+12*c)+(-4*a-12*b+3*c)-2*(-12*a+3*b-4*c))
    constructor <;> omega
  · refine ⟨1, by decide, ?_⟩
    change (0≤(-5*b+12*c)-(-12*b-5*c) ∧ 0≤(-5*b+12*c)+(-12*b-5*c)-2*(-13*a))
    constructor <;> omega
  · refine ⟨2, by decide, ?_⟩
    change (0≤(13*c)-(-13*b) ∧ 0≤(13*c)+(-13*b)-2*(-13*a))
    constructor <;> omega
  · refine ⟨3, by decide, ?_⟩
    change (0≤(5*b+12*c)-(-12*b+5*c) ∧ 0≤(5*b+12*c)+(-12*b+5*c)-2*(-13*a))
    constructor <;> omega
  · refine ⟨4, by decide, ?_⟩
    change (0≤(13*b)-(13*c) ∧ 0≤(13*b)+(13*c)-2*(-13*a))
    constructor <;> omega
  · refine ⟨5, by decide, ?_⟩
    change (0≤(4*a+12*b-3*c)-(3*a-4*b-12*c) ∧ 0≤(4*a+12*b-3*c)+(3*a-4*b-12*c)-2*(-12*a+3*b-4*c))
    constructor <;> omega
  · refine ⟨6, by decide, ?_⟩
    change (0≤(12*a+4*b+3*c)-(-3*a+12*b-4*c) ∧ 0≤(12*a+4*b+3*c)+(-3*a+12*b-4*c)-2*(4*a-3*b-12*c))
    constructor <;> omega
  · refine ⟨7, by decide, ?_⟩
    change (0≤(13*a)-(12*b-5*c) ∧ 0≤(13*a)+(12*b-5*c)-2*(-5*b-12*c))
    constructor <;> omega
  · refine ⟨8, by decide, ?_⟩
    change (0≤(12*b+5*c)-(-5*b+12*c) ∧ 0≤(12*b+5*c)+(-5*b+12*c)-2*(-13*a))
    constructor <;> omega
  · refine ⟨9, by decide, ?_⟩
    change (0≤(12*a+4*b-3*c)-(3*a-12*b-4*c) ∧ 0≤(12*a+4*b-3*c)+(3*a-12*b-4*c)-2*(-4*a+3*b-12*c))
    constructor <;> omega
  · refine ⟨10, by decide, ?_⟩
    change (0≤(-3*a+12*b+4*c)-(-4*a+3*b-12*c) ∧ 0≤(-3*a+12*b+4*c)+(-4*a+3*b-12*c)-2*(-12*a-4*b+3*c))
    constructor <;> omega
  · refine ⟨11, by decide, ?_⟩
    change (0≤(12*b-5*c)-(-5*b-12*c) ∧ 0≤(12*b-5*c)+(-5*b-12*c)-2*(-13*a))
    constructor <;> omega
  · refine ⟨12, by decide, ?_⟩
    change (0≤(13*b)-(-5*a-12*c) ∧ 0≤(13*b)+(-5*a-12*c)-2*(-12*a+5*c))
    constructor <;> omega
  · refine ⟨13, by decide, ?_⟩
    change (0≤(12*a-4*b+3*c)-(-4*a-3*b+12*c) ∧ 0≤(12*a-4*b+3*c)+(-4*a-3*b+12*c)-2*(-3*a-12*b-4*c))
    constructor <;> omega
  · refine ⟨14, by decide, ?_⟩
    change (0≤(12*a+4*b-3*c)-(-3*a+12*b+4*c) ∧ 0≤(12*a+4*b-3*c)+(-3*a+12*b+4*c)-2*(4*a-3*b+12*c))
    constructor <;> omega
  · refine ⟨15, by decide, ?_⟩
    change (0≤(13*b)-(-13*c) ∧ 0≤(13*b)+(-13*c)-2*(-13*a))
    constructor <;> omega
  · refine ⟨16, by decide, ?_⟩
    change (0≤(13*a)-(-13*c) ∧ 0≤(13*a)+(-13*c)-2*(-13*b))
    constructor <;> omega
  · refine ⟨17, by decide, ?_⟩
    change (0≤(5*b-12*c)-(-12*b-5*c) ∧ 0≤(5*b-12*c)+(-12*b-5*c)-2*(-13*a))
    constructor <;> omega
  · refine ⟨18, by decide, ?_⟩
    change (0≤(12*a+3*b-4*c)-(-4*a+12*b-3*c) ∧ 0≤(12*a+3*b-4*c)+(-4*a+12*b-3*c)-2*(-3*a-4*b-12*c))
    constructor <;> omega

lemma certificate : MapsIntoCone 13 := by
  intro a b c hc hcb hba eqn
  obtain ⟨g,ok⟩ := residue_certificate _ _ _ eqn
  obtain ⟨j,mem,face⟩ := enters_cone g a b c hc hcb hba
  have hj := (List.all_eq_true.mp ok) j mem
  have hr : admitted (rotate j (a:ZMod 12) (b:ZMod 12) (c:ZMod 12)) := of_decide_eq_true hj
  rw [cast_rotate] at hr
  exact ⟨rotate j a b c,face,hr,norm j a b c⟩

end Scale13

/-- Both infinite progressions use ordinary nonnegative polygonal indices. -/
theorem two_progressions (t : ℕ) : ordinary (49*t+8) ∧ ordinary (169*t+28) :=
  ⟨from_maps 7 8 (by decide) Scale7.certificate t,
   from_maps 13 28 (by decide) Scale13.certificate t⟩

end SunThree

#print axioms SunThree.two_progressions
