import Mathlib

/- Integer indices and ordered, signed sums of three squares.
The last lemma computes the signed-permutation count on every residue triple. -/
namespace SunSquarePentagonalHexagonal

abbrev Triple := ℤ × ℤ × ℤ

def squaredNorm (t : Triple) : ℤ :=
  t.1^2 + t.2.1^2 + t.2.2^2

/-- Twice the original polynomial, for integer indices (w,y,z). -/
def twicePolygonal (t : Triple) : ℤ :=
  2*t.1^2 + 3*t.2.1^2 - t.2.1 + 4*t.2.2^2 - 2*t.2.2

def forward (p : Triple) : Triple :=
  let (w,y,z) := p
  (3*y+2*z-1+2*w, -3*y+2*z+2*w, -4*z+1+2*w)

def back (p : Triple) : Triple :=
  let (u,v,s) := p
  ((u+v+s)/6, (u-v+1)/6, (u+v-2*s+3)/12)

def admitted (p : Triple) : Bool :=
  let (u,v,s) := p
  decide ((u+v+s)%6=0 ∧ (u-v+1)%6=0 ∧ (u+v-2*s+3)%12=0)

theorem forward_norm (p : Triple) :
    squaredNorm (forward p) = 6 * twicePolygonal p + 2 := by
  rcases p with ⟨w,y,z⟩
  dsimp [squaredNorm, forward, twicePolygonal]
  ring

theorem forward_admitted (p : Triple) : admitted (forward p) = true := by
  rcases p with ⟨w,y,z⟩
  dsimp only [admitted, forward]
  apply decide_eq_true
  omega

theorem back_forward (p : Triple) : back (forward p) = p := by
  rcases p with ⟨w,y,z⟩
  dsimp [back, forward]
  apply Prod.ext <;> simp only [Prod.mk.injEq] <;> omega

theorem forward_back (p : Triple) (hp : admitted p = true) : forward (back p) = p := by
  rcases p with ⟨u,v,s⟩
  simp only [admitted, decide_eq_true_eq] at hp
  dsimp [back, forward]
  apply Prod.ext <;> simp only [Prod.mk.injEq] <;> omega

def signedVersions (p : Triple) : List Triple :=
  let (a,b,c) := p
  [(a,b,c),(a,b,-c),(a,-b,c),(a,-b,-c),(-a,b,c),(-a,b,-c),(-a,-b,c),(-a,-b,-c)]

def permutations (u v s : ℤ) : List Triple :=
  [(u,v,s),(u,s,v),(v,u,s),(v,s,u),(s,u,v),(s,v,u)]

def countAdmitted (u v s : ℤ) : ℕ :=
  ((permutations u v s).flatMap signedVersions).countP admitted

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- All 1,728 residues are checked, including triples having repeated coordinates. -/
theorem residue_count : ∀ u v s : Fin 12,
    ((u:ℤ)^2+(v:ℤ)^2+(s:ℤ)^2)%12=2 →
    countAdmitted u v s = 4 := by decide +kernel

end SunSquarePentagonalHexagonal
