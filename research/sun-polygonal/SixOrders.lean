import Diagonal

/- Explicit arithmetic progressions for Sun's remaining six-dimensional case. -/

namespace SunSix

open SunPolygonal
open SunMiddle (LegendreThreeSquares)
open OeisA160324 (polygonalNumber)

lemma odd_pair_squares (u v : ℕ) (hp : u%2 ≠ v%2) :
    ∃ i j : ℕ, (2*i+1)^2+(2*j+1)^2=2*(u^2+v^2) := by
  have ordered (s t : ℕ) (hst : t ≤ s) (ho : s%2 ≠ t%2) :
      ∃ i j : ℕ, (2*i+1)^2+(2*j+1)^2=2*(s^2+t^2) := by
    let i := (s+t)/2
    let j := (s-t)/2
    have hi : 2*i+1=s+t := by dsimp [i]; omega
    have hj : 2*j+1+t=s := by dsimp [j]; omega
    refine ⟨i,j,?_⟩
    rw [hi, ← hj]
    ring
  by_cases h : v≤u
  · exact ordered u v h hp
  obtain ⟨i,j,hij⟩ := ordered v u (by omega) (Ne.symm hp)
  exact ⟨i,j,by simpa [Nat.add_comm] using hij⟩

abbrev evenPair (a b c : ℕ) : Prop :=
  a%2=1 ∧ b%2=0 ∧ c%2=0 ∧ b%4≠c%4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma residues_five : ∀ a b c : Fin 8,
    (a.val : ZMod 8)^2+(b.val : ZMod 8)^2+(c.val : ZMod 8)^2=5 →
    evenPair a.val b.val c.val ∨ evenPair b.val a.val c.val ∨
      evenPair c.val a.val b.val := by decide +kernel

/-- The triangular form with weights 1,2,2 is universal. -/
lemma triangular_one_two_two (L : LegendreThreeSquares) (n : ℕ) :
    ∃ x y z : ℕ, x*(x+1)+2*y*(y+1)+2*z*(z+1)=2*n := by
  have allowed : ¬ ∃ d k : ℕ, 8*n+5=4^d*(8*k+7) := by
    rintro ⟨d,k,h⟩
    cases d with
    | zero => simp at h; omega
    | succ d =>
      have h' : 8*n+5=4*(4^d*(8*k+7)) := by rw [h, pow_succ]; ring
      omega
  obtain ⟨a,b,c,hs⟩ := L (8*n+5) allowed
  let A : Fin 8 := ⟨a%8, Nat.mod_lt _ (by decide)⟩
  let B : Fin 8 := ⟨b%8, Nat.mod_lt _ (by decide)⟩
  let C : Fin 8 := ⟨c%8, Nat.mod_lt _ (by decide)⟩
  have e := congrArg (fun v : ℕ => (v : ZMod 8)) hs
  push_cast at e
  have ht : (A.val : ZMod 8)^2+(B.val : ZMod 8)^2+(C.val : ZMod 8)^2=5 := by
    simpa [A, B, C, show (8 : ZMod 8)=0 by decide] using e
  have choices := residues_five A B C ht
  simp only [A, B, C, evenPair, Nat.mod_mod_of_dvd _ (show 2 ∣ 8 by decide),
    Nat.mod_mod_of_dvd _ (show 4 ∣ 8 by decide)] at choices
  have finish (a b c : ℕ) (ha : a%2=1) (hb : b%2=0) (hc : c%2=0) (hd : b%4≠c%4)
      (hn : a^2+b^2+c^2=8*n+5) :
      ∃ x y z : ℕ, x*(x+1)+2*y*(y+1)+2*z*(z+1)=2*n := by
    let x := a/2
    let u := b/2
    let v := c/2
    have ae : a=2*x+1 := by dsimp [x]; omega
    have be : b=2*u := by dsimp [u]; omega
    have ce : c=2*v := by dsimp [v]; omega
    have hop : u%2≠v%2 := by dsimp [u,v]; omega
    obtain ⟨y,z,eqn⟩ := odd_pair_squares u v hop
    rw [ae,be,ce] at hn
    exact ⟨x,y,z,by nlinarith only [eqn,hn]⟩
  rcases choices with ⟨ha,hb,hc,hd⟩ | ⟨hb,ha,hc,hd⟩ | ⟨hc,ha,hb,hd⟩
  · exact finish a b c ha hb hc hd hs
  · exact finish b a c hb ha hc hd (by omega)
  · exact finish c a b hc ha hb hd (by omega)

set_option maxHeartbeats 1000000 in
lemma block_92_70 (t : ℕ) : represents 7 6 (714+92*t) := by
  obtain ⟨x,y,z,form⟩ := triangular_one_two_two
    Nat.exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven t
  refine ⟨[2*x+1, 2*y+6, 5*z, 3*x+2, z+12, 4*y+1], rfl, ?_⟩
  dsimp only [value]
  nlinarith only [form, twice_polygon 5 (2*x+1), twice_polygon 6 (2*y+6), twice_polygon 7 (5*z),
    twice_polygon 8 (3*x+2), twice_polygon 9 (z+12), twice_polygon 10 (4*y+1)]

set_option maxHeartbeats 1000000 in
lemma block_367_153 (t : ℕ) : represents 7 6 (19971+367*t) := by
  obtain ⟨x,y,z,form⟩ := triangular_one_two_two
    Nat.exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven t
  refine ⟨[y+80, 11*z+4, x+30, z+16, 9*y, 6*x], rfl, ?_⟩
  dsimp only [value]
  nlinarith only [form, twice_polygon 5 (y+80), twice_polygon 6 (11*z+4), twice_polygon 7 (x+30),
    twice_polygon 8 (z+16), twice_polygon 9 (9*y), twice_polygon 10 (6*x)]

set_option maxHeartbeats 1000000 in
lemma block_369_9 (t : ℕ) : represents 7 6 (747+369*t) := by
  obtain ⟨x,y,z,form⟩ := triangular_one_two_two
    Nat.exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven t
  refine ⟨[3*x+14, 9*y+2, 6*y+7, 9*z+4, 6*x, 3*z+4], rfl, ?_⟩
  dsimp only [value]
  nlinarith only [form, twice_polygon 5 (3*x+14), twice_polygon 6 (9*y+2), twice_polygon 7 (6*y+7),
    twice_polygon 8 (9*z+4), twice_polygon 9 (6*x), twice_polygon 10 (3*z+4)]

set_option maxHeartbeats 1000000 in
lemma block_828_185 (t : ℕ) : represents 7 6 (1841+828*t) := by
  obtain ⟨x,y,z,form⟩ := triangular_one_two_two
    Nat.exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven t
  refine ⟨[6*x+3, 6*y+18, 15*z+5, 9*x+5, 3*z+13, 12*y+2], rfl, ?_⟩
  dsimp only [value]
  nlinarith only [form, twice_polygon 5 (6*x+3), twice_polygon 6 (6*y+18), twice_polygon 7 (15*z+5),
    twice_polygon 8 (9*x+5), twice_polygon 9 (3*z+13), twice_polygon 10 (12*y+2)]

set_option maxHeartbeats 1000000 in
lemma block_828_783 (t : ℕ) : represents 7 6 (1611+828*t) := by
  obtain ⟨x,y,z,form⟩ := triangular_one_two_two
    Nat.exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven t
  refine ⟨[6*x+15, 6*y+8, 15*z+5, 9*x, 3*z+13, 12*y+5], rfl, ?_⟩
  dsimp only [value]
  nlinarith only [form, twice_polygon 5 (6*x+15), twice_polygon 6 (6*y+8), twice_polygon 7 (15*z+5),
    twice_polygon 8 (9*x), twice_polygon 9 (3*z+13), twice_polygon 10 (12*y+5)]

set_option maxHeartbeats 1000000 in
lemma block_1025_132 (t : ℕ) : represents 7 6 (1157+1025*t) := by
  obtain ⟨x,y,z,form⟩ := triangular_one_two_two
    Nat.exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven t
  refine ⟨[5*x+15, 15*y+5, 10*y+9, 15*z+7, 10*x+2, 5*z+5], rfl, ?_⟩
  dsimp only [value]
  nlinarith only [form, twice_polygon 5 (5*x+15), twice_polygon 6 (15*y+5), twice_polygon 7 (10*y+9),
    twice_polygon 8 (15*z+7), twice_polygon 9 (10*x+2), twice_polygon 10 (5*z+5)]

set_option maxHeartbeats 1000000 in
lemma block_1025_214 (t : ℕ) : represents 7 6 (1239+1025*t) := by
  obtain ⟨x,y,z,form⟩ := triangular_one_two_two
    Nat.exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven t
  refine ⟨[5*x+15, 15*y+12, 10*y, 15*z+7, 10*x+2, 5*z+5], rfl, ?_⟩
  dsimp only [value]
  nlinarith only [form, twice_polygon 5 (5*x+15), twice_polygon 6 (15*y+12), twice_polygon 7 (10*y),
    twice_polygon 8 (15*z+7), twice_polygon 9 (10*x+2), twice_polygon 10 (5*z+5)]

set_option maxHeartbeats 1000000 in
lemma block_1025_296 (t : ℕ) : represents 7 6 (2346+1025*t) := by
  obtain ⟨x,y,z,form⟩ := triangular_one_two_two
    Nat.exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven t
  refine ⟨[5*x+15, 15*y+12, 10*y, 15*z+2, 10*x+2, 5*z+17], rfl, ?_⟩
  dsimp only [value]
  nlinarith only [form, twice_polygon 5 (5*x+15), twice_polygon 6 (15*y+12), twice_polygon 7 (10*y),
    twice_polygon 8 (15*z+2), twice_polygon 9 (10*x+2), twice_polygon 10 (5*z+17)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma small_certificate : reachableWith 20000 48 7 6 = 2^20000-1 := by decide +kernel

abbrev covered (n : ℕ) : Prop :=
  n%92=70 ∨ n%367=153 ∨ n%369=9 ∨ n%828=185 ∨ n%828=783 ∨ n%1025=132 ∨ n%1025=214 ∨ n%1025=296

/-- Eight explicit progressions, including their smallest targets, in dimension six. -/
theorem six_progressions (n : ℕ) (hn : covered n) :
    ∃ x : Fin 6 → ℕ, n = ∑ i : Fin 6, polygonalNumber (6+(i:ℕ)+1) (x i) := by
  apply to_catalog
  by_cases small : n<20000
  · apply reachableWith_sound 20000 48
    rw [small_certificate, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true small
  have useBlock (b k : ℕ) (hb : b≤n) (hr : b%k=n%k)
      (block : ∀ t, represents 7 6 (b+k*t)) : represents 7 6 n := by
    obtain ⟨t,ht⟩ := fill_progression b n k hb hr
    rw [← ht]; exact block t
  rcases hn with h | h | h | h | h | h | h | h
  · exact useBlock 714 92 (by omega) (by omega) block_92_70
  · exact useBlock 19971 367 (by omega) (by omega) block_367_153
  · exact useBlock 747 369 (by omega) (by omega) block_369_9
  · exact useBlock 1841 828 (by omega) (by omega) block_828_185
  · exact useBlock 1611 828 (by omega) (by omega) block_828_783
  · exact useBlock 1157 1025 (by omega) (by omega) block_1025_132
  · exact useBlock 1239 1025 (by omega) (by omega) block_1025_214
  · exact useBlock 2346 1025 (by omega) (by omega) block_1025_296

end SunSix

#print axioms SunSix.six_progressions
