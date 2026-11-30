import OMAReductions.R_OeisA236998_conjecture_1_R2_H2_R1
import Mathlib

/-! The table gives either a proper factor of a composite index, or the
smaller summand for each of the three coefficients at a prime index.
The Lean kernel checks the factor bounds and Euler products in every row. -/

namespace TotientSplitCertificate

private def fastPhi (v : ℕ) : ℕ :=
  (v / ∏ q ∈ v.primeFactors, q) * ∏ q ∈ v.primeFactors, (q - 1)

private theorem fastPhi_eq (v : ℕ) : fastPhi v = v.totient :=
  (Nat.totient_eq_div_primeFactors_mul v).symm

private def smooth (p v : ℕ) : Bool := v.primeFactorsList.all (fun q => decide (q ≤ p))

private theorem smooth_sound {p v : ℕ} (h : smooth p v = true) {q : ℕ}
    (hq : q ∈ v.primeFactors) : q ≤ p := by
  have hq' : q ∈ v.primeFactorsList := List.mem_toFinset.mp hq
  exact of_decide_eq_true (List.all_eq_true.mp h q hq')

private def valid (p c x : ℕ) : Bool :=
  let y := c*p-x
  let u := fastPhi x * fastPhi y
  decide (0 < x ∧ x < y ∧ x+y = c*p ∧ u.sqrt*u.sqrt = u) && smooth p x && smooth p y

private def SplitAt (p c : ℕ) : Prop := ∃ x y : ℕ, 0 < x ∧ x < y ∧ x+y = c*p ∧
  IsSquare (x.totient*y.totient) ∧ ∀ q ∈ (x*y).primeFactors, q ≤ p

private theorem valid_sound {p c x : ℕ} (h : valid p c x = true) : SplitAt p c := by
  let y := c*p-x
  let u := fastPhi x * fastPhi y
  change (decide (0 < x ∧ x < y ∧ x+y = c*p ∧ u.sqrt*u.sqrt = u) && smooth p x && smooth p y) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hx,hxy,hsum,hs⟩,hsx⟩,hsy⟩ := h
  refine ⟨x,y,hx,hxy,hsum,⟨u.sqrt,?_⟩,?_⟩
  · calc
      x.totient*y.totient = u := by simp [u, fastPhi_eq]
      _ = u.sqrt*u.sqrt := hs.symm
  · intro q hq
    rw [Nat.primeFactors_mul hx.ne' (by omega), Finset.mem_union] at hq
    exact hq.elim (smooth_sound hsx) (smooth_sound hsy)

private def good (p c x : ℕ) : Bool :=
  decide ((c,p) = (2,19) ∨ (c,p) = (5,11)) || valid p c x

private theorem good_sound {p c x : ℕ} (h : good p c x = true)
    (h38 : (c,p) ≠ (2,19)) (h55 : (c,p) ≠ (5,11)) : SplitAt p c := by
  apply valid_sound (x := x)
  simpa [good, h38, h55] using h

private def Row := ℕ × ℕ × ℕ

private def goodRow (p : ℕ) (r : Row) : Bool :=
  if r.1 = 0 then decide (1 < r.2.1 ∧ r.2.1 < p ∧ r.2.1*r.2.2 = p)
  else good p 1 r.1 && good p 2 r.2.1 && good p 5 r.2.2

private def Covered (p : ℕ) : Prop := p.Prime → ∀ c : ℕ, (c=1 ∨ c=2 ∨ c=5) →
  (c,p) ≠ (2,19) → (c,p) ≠ (5,11) → SplitAt p c

private theorem row_sound {p : ℕ} {r : Row} (h : goodRow p r = true) : Covered p := by
  intro hp c hc h38 h55
  unfold goodRow at h
  split at h
  · simp only [decide_eq_true_eq] at h
    obtain ⟨hlo,hhi,he⟩ := h
    have hd : r.2.1 ∣ p := ⟨r.2.2,he.symm⟩
    rcases (Nat.dvd_prime hp).mp hd with hh | hh <;> omega
  · simp only [Bool.and_eq_true] at h
    rcases hc with rfl | rfl | rfl
    · exact good_sound h.1.1 h38 h55
    · exact good_sound h.1.2 h38 h55
    · exact good_sound h.2 h38 h55

private def Covers (lo hi : ℕ) : Prop := ∀ p, lo ≤ p → p < hi → Covered p

private def checkFrom (p : ℕ) : List Row → Bool
  | [] => true
  | r :: rs => goodRow p r && checkFrom (p+1) rs

private theorem block {lo : ℕ} (rs : List Row) (h : checkFrom lo rs = true) :
    Covers lo (lo + rs.length) := by
  induction rs generalizing lo with
  | nil => intro p hl hh; simp at hh; omega
  | cons r rs ih =>
    simp only [checkFrom, Bool.and_eq_true] at h
    simp only [List.length_cons]
    intro p hl hh
    by_cases he : p = lo
    · subst p; exact row_sound h.1
    · exact ih h.2 p (by omega) (by omega)

private theorem join {a b c : ℕ} (left : Covers a b) (right : Covers b c) : Covers a c := by
  intro p hl hh
  by_cases he : p < b
  · exact left p hl he
  · exact right p (by omega) hh


set_option maxRecDepth 8192 in
private theorem indices_11_34 : Covers 11 35 :=
  block (lo := 11) [
    (1, 6, 0), (0, 2, 6), (1, 6, 2), (0, 2, 7),
    (0, 3, 5), (0, 2, 8), (5, 2, 7), (0, 2, 9),
    (2, 0, 4), (0, 2, 10), (0, 3, 7), (0, 2, 11),
    (3, 7, 1), (0, 2, 12), (0, 5, 5), (0, 2, 13),
    (0, 3, 9), (0, 2, 14), (12, 1, 17), (0, 2, 15),
    (4, 2, 3), (0, 2, 16), (0, 3, 11), (0, 2, 17)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_35_58 : Covers 35 59 :=
  block (lo := 35) [
    (0, 5, 7), (0, 2, 18), (5, 6, 3), (0, 2, 19),
    (0, 3, 13), (0, 2, 20), (1, 8, 1), (0, 2, 21),
    (16, 1, 7), (0, 2, 22), (0, 3, 15), (0, 2, 23),
    (10, 3, 19), (0, 2, 24), (0, 7, 7), (0, 2, 25),
    (0, 3, 17), (0, 2, 26), (5, 4, 18), (0, 2, 27),
    (0, 5, 11), (0, 2, 28), (0, 3, 19), (0, 2, 29)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_59_82 : Covers 59 83 :=
  block (lo := 59) [
    (2, 10, 7), (0, 2, 30), (1, 8, 1), (0, 2, 31),
    (0, 3, 21), (0, 2, 32), (0, 5, 13), (0, 2, 33),
    (3, 8, 15), (0, 2, 34), (0, 3, 23), (0, 2, 35),
    (3, 17, 13), (0, 2, 36), (10, 10, 1), (0, 2, 37),
    (0, 3, 25), (0, 2, 38), (0, 7, 11), (0, 2, 39),
    (5, 6, 20), (0, 2, 40), (0, 3, 27), (0, 2, 41)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_83_106 : Covers 83 107 :=
  block (lo := 83) [
    (3, 20, 41), (0, 2, 42), (0, 5, 17), (0, 2, 43),
    (0, 3, 29), (0, 2, 44), (16, 8, 1), (0, 2, 45),
    (0, 7, 13), (0, 2, 46), (0, 3, 31), (0, 2, 47),
    (0, 5, 19), (0, 2, 48), (6, 2, 17), (0, 2, 49),
    (0, 3, 33), (0, 2, 50), (6, 7, 1), (0, 2, 51),
    (2, 2, 2), (0, 2, 52), (0, 3, 35), (0, 2, 53)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_107_130 : Covers 107 131 :=
  block (lo := 107) [
    (16, 10, 80), (0, 2, 54), (1, 48, 1), (0, 2, 55),
    (0, 3, 37), (0, 2, 56), (5, 4, 15), (0, 2, 57),
    (0, 5, 23), (0, 2, 58), (0, 3, 39), (0, 2, 59),
    (0, 7, 17), (0, 2, 60), (0, 11, 11), (0, 2, 61),
    (0, 3, 41), (0, 2, 62), (0, 5, 25), (0, 2, 63),
    (1, 7, 5), (0, 2, 64), (0, 3, 43), (0, 2, 65)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_131_154 : Covers 131 155 :=
  block (lo := 131) [
    (5, 6, 7), (0, 2, 66), (0, 7, 19), (0, 2, 67),
    (0, 3, 45), (0, 2, 68), (1, 1, 5), (0, 2, 69),
    (4, 3, 9), (0, 2, 70), (0, 3, 47), (0, 2, 71),
    (0, 11, 13), (0, 2, 72), (0, 5, 29), (0, 2, 73),
    (0, 3, 49), (0, 2, 74), (3, 2, 15), (0, 2, 75),
    (3, 10, 15), (0, 2, 76), (0, 3, 51), (0, 2, 77)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_155_178 : Covers 155 179 :=
  block (lo := 155) [
    (0, 5, 31), (0, 2, 78), (13, 10, 9), (0, 2, 79),
    (0, 3, 53), (0, 2, 80), (0, 7, 23), (0, 2, 81),
    (15, 3, 39), (0, 2, 82), (0, 3, 55), (0, 2, 83),
    (4, 7, 10), (0, 2, 84), (0, 13, 13), (0, 2, 85),
    (0, 3, 57), (0, 2, 86), (27, 6, 11), (0, 2, 87),
    (0, 5, 35), (0, 2, 88), (0, 3, 59), (0, 2, 89)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_179_202 : Covers 179 203 :=
  block (lo := 179) [
    (16, 7, 19), (0, 2, 90), (13, 21, 9), (0, 2, 91),
    (0, 3, 61), (0, 2, 92), (0, 5, 37), (0, 2, 93),
    (0, 11, 17), (0, 2, 94), (0, 3, 63), (0, 2, 95),
    (41, 2, 19), (0, 2, 96), (1, 35, 5), (0, 2, 97),
    (0, 3, 65), (0, 2, 98), (5, 19, 4), (0, 2, 99),
    (2, 34, 10), (0, 2, 100), (0, 3, 67), (0, 2, 101)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_203_226 : Covers 203 227 :=
  block (lo := 203) [
    (0, 7, 29), (0, 2, 102), (0, 5, 41), (0, 2, 103),
    (0, 3, 69), (0, 2, 104), (0, 11, 19), (0, 2, 105),
    (85, 22, 26), (0, 2, 106), (0, 3, 71), (0, 2, 107),
    (0, 5, 43), (0, 2, 108), (0, 7, 31), (0, 2, 109),
    (0, 3, 73), (0, 2, 110), (0, 13, 17), (0, 2, 111),
    (13, 2, 27), (0, 2, 112), (0, 3, 75), (0, 2, 113)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_227_250 : Covers 227 251 :=
  block (lo := 227) [
    (8, 10, 1), (0, 2, 114), (10, 2, 74), (0, 2, 115),
    (0, 3, 77), (0, 2, 116), (9, 10, 7), (0, 2, 117),
    (0, 5, 47), (0, 2, 118), (0, 3, 79), (0, 2, 119),
    (21, 10, 70), (0, 2, 120), (1, 27, 37), (0, 2, 121),
    (0, 3, 81), (0, 2, 122), (0, 5, 49), (0, 2, 123),
    (0, 13, 19), (0, 2, 124), (0, 3, 83), (0, 2, 125)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_251_274 : Covers 251 275 :=
  block (lo := 251) [
    (1, 16, 7), (0, 2, 126), (0, 11, 23), (0, 2, 127),
    (0, 3, 85), (0, 2, 128), (17, 1, 24), (0, 2, 129),
    (0, 7, 37), (0, 2, 130), (0, 3, 87), (0, 2, 131),
    (20, 12, 54), (0, 2, 132), (0, 5, 53), (0, 2, 133),
    (0, 3, 89), (0, 2, 134), (9, 34, 13), (0, 2, 135),
    (15, 2, 4), (0, 2, 136), (0, 3, 91), (0, 2, 137)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_275_298 : Covers 275 299 :=
  block (lo := 275) [
    (0, 5, 55), (0, 2, 138), (18, 4, 13), (0, 2, 139),
    (0, 3, 93), (0, 2, 140), (6, 42, 11), (0, 2, 141),
    (10, 16, 57), (0, 2, 142), (0, 3, 95), (0, 2, 143),
    (0, 7, 41), (0, 2, 144), (0, 17, 17), (0, 2, 145),
    (0, 3, 97), (0, 2, 146), (1, 7, 5), (0, 2, 147),
    (0, 5, 59), (0, 2, 148), (0, 3, 99), (0, 2, 149)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_299_322 : Covers 299 323 :=
  block (lo := 299) [
    (0, 13, 23), (0, 2, 150), (0, 7, 43), (0, 2, 151),
    (0, 3, 101), (0, 2, 152), (0, 5, 61), (0, 2, 153),
    (4, 6, 20), (0, 2, 154), (0, 3, 103), (0, 2, 155),
    (9, 16, 19), (0, 2, 156), (7, 20, 13), (0, 2, 157),
    (0, 3, 105), (0, 2, 158), (2, 5, 35), (0, 2, 159),
    (0, 11, 29), (0, 2, 160), (0, 3, 107), (0, 2, 161)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_323_346 : Covers 323 347 :=
  block (lo := 323) [
    (0, 17, 19), (0, 2, 162), (0, 5, 65), (0, 2, 163),
    (0, 3, 109), (0, 2, 164), (0, 7, 47), (0, 2, 165),
    (65, 10, 5), (0, 2, 166), (0, 3, 111), (0, 2, 167),
    (0, 5, 67), (0, 2, 168), (13, 34, 21), (0, 2, 169),
    (0, 3, 113), (0, 2, 170), (0, 11, 31), (0, 2, 171),
    (0, 7, 49), (0, 2, 172), (0, 3, 115), (0, 2, 173)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_347_370 : Covers 347 371 :=
  block (lo := 347) [
    (14, 102, 58), (0, 2, 174), (34, 14, 17), (0, 2, 175),
    (0, 3, 117), (0, 2, 176), (27, 3, 23), (0, 2, 177),
    (0, 5, 71), (0, 2, 178), (0, 3, 119), (0, 2, 179),
    (19, 15, 45), (0, 2, 180), (0, 19, 19), (0, 2, 181),
    (0, 3, 121), (0, 2, 182), (0, 5, 73), (0, 2, 183),
    (7, 4, 25), (0, 2, 184), (0, 3, 123), (0, 2, 185)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_371_394 : Covers 371 395 :=
  block (lo := 371) [
    (0, 7, 53), (0, 2, 186), (117, 6, 136), (0, 2, 187),
    (0, 3, 125), (0, 2, 188), (0, 13, 29), (0, 2, 189),
    (4, 30, 4), (0, 2, 190), (0, 3, 127), (0, 2, 191),
    (26, 3, 24), (0, 2, 192), (0, 5, 77), (0, 2, 193),
    (0, 3, 129), (0, 2, 194), (24, 10, 54), (0, 2, 195),
    (0, 17, 23), (0, 2, 196), (0, 3, 131), (0, 2, 197)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_395_418 : Covers 395 419 :=
  block (lo := 395) [
    (0, 5, 79), (0, 2, 198), (7, 6, 9), (0, 2, 199),
    (0, 3, 133), (0, 2, 200), (13, 34, 16), (0, 2, 201),
    (0, 13, 31), (0, 2, 202), (0, 3, 135), (0, 2, 203),
    (0, 11, 37), (0, 2, 204), (8, 2, 40), (0, 2, 205),
    (0, 3, 137), (0, 2, 206), (0, 7, 59), (0, 2, 207),
    (0, 5, 83), (0, 2, 208), (0, 3, 139), (0, 2, 209)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_419_442 : Covers 419 443 :=
  block (lo := 419) [
    (14, 135, 48), (0, 2, 210), (11, 17, 57), (0, 2, 211),
    (0, 3, 141), (0, 2, 212), (0, 5, 85), (0, 2, 213),
    (0, 7, 61), (0, 2, 214), (0, 3, 143), (0, 2, 215),
    (27, 37, 48), (0, 2, 216), (1, 26, 5), (0, 2, 217),
    (0, 3, 145), (0, 2, 218), (0, 19, 23), (0, 2, 219),
    (1, 5, 5), (0, 2, 220), (0, 3, 147), (0, 2, 221)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_443_466 : Covers 443 467 :=
  block (lo := 443) [
    (5, 66, 15), (0, 2, 222), (0, 5, 89), (0, 2, 223),
    (0, 3, 149), (0, 2, 224), (5, 14, 85), (0, 2, 225),
    (0, 11, 41), (0, 2, 226), (0, 3, 151), (0, 2, 227),
    (0, 5, 91), (0, 2, 228), (1, 4, 5), (0, 2, 229),
    (0, 3, 153), (0, 2, 230), (5, 4, 43), (0, 2, 231),
    (4, 16, 20), (0, 2, 232), (0, 3, 155), (0, 2, 233)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_467_490 : Covers 467 491 :=
  block (lo := 467) [
    (33, 16, 135), (0, 2, 234), (0, 7, 67), (0, 2, 235),
    (0, 3, 157), (0, 2, 236), (0, 11, 43), (0, 2, 237),
    (0, 5, 95), (0, 2, 238), (0, 3, 159), (0, 2, 239),
    (20, 9, 20), (0, 2, 240), (0, 13, 37), (0, 2, 241),
    (0, 3, 161), (0, 2, 242), (0, 5, 97), (0, 2, 243),
    (89, 2, 3), (0, 2, 244), (0, 3, 163), (0, 2, 245)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_491_514 : Covers 491 515 :=
  block (lo := 491) [
    (2, 10, 10), (0, 2, 246), (0, 17, 29), (0, 2, 247),
    (0, 3, 165), (0, 2, 248), (0, 7, 71), (0, 2, 249),
    (10, 36, 92), (0, 2, 250), (0, 3, 167), (0, 2, 251),
    (3, 31, 14), (0, 2, 252), (0, 5, 101), (0, 2, 253),
    (0, 3, 169), (0, 2, 254), (5, 8, 140), (0, 2, 255),
    (0, 7, 73), (0, 2, 256), (0, 3, 171), (0, 2, 257)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_515_538 : Covers 515 539 :=
  block (lo := 515) [
    (0, 5, 103), (0, 2, 258), (0, 11, 47), (0, 2, 259),
    (0, 3, 173), (0, 2, 260), (8, 13, 7), (0, 2, 261),
    (10, 38, 140), (0, 2, 262), (0, 3, 175), (0, 2, 263),
    (0, 17, 31), (0, 2, 264), (0, 23, 23), (0, 2, 265),
    (0, 3, 177), (0, 2, 266), (0, 13, 41), (0, 2, 267),
    (0, 5, 107), (0, 2, 268), (0, 3, 179), (0, 2, 269)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_539_562 : Covers 539 563 :=
  block (lo := 539) [
    (0, 7, 77), (0, 2, 270), (1, 54, 3), (0, 2, 271),
    (0, 3, 181), (0, 2, 272), (0, 5, 109), (0, 2, 273),
    (1, 6, 5), (0, 2, 274), (0, 3, 183), (0, 2, 275),
    (0, 19, 29), (0, 2, 276), (0, 7, 79), (0, 2, 277),
    (0, 3, 185), (0, 2, 278), (17, 4, 133), (0, 2, 279),
    (0, 13, 43), (0, 2, 280), (0, 3, 187), (0, 2, 281)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_563_586 : Covers 563 587 :=
  block (lo := 563) [
    (17, 16, 7), (0, 2, 282), (0, 5, 113), (0, 2, 283),
    (0, 3, 189), (0, 2, 284), (2, 18, 10), (0, 2, 285),
    (1, 8, 50), (0, 2, 286), (0, 3, 191), (0, 2, 287),
    (0, 5, 115), (0, 2, 288), (10, 13, 78), (0, 2, 289),
    (0, 3, 193), (0, 2, 290), (0, 7, 83), (0, 2, 291),
    (0, 11, 53), (0, 2, 292), (0, 3, 195), (0, 2, 293)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_587_610 : Covers 587 611 :=
  block (lo := 587) [
    (3, 4, 13), (0, 2, 294), (0, 19, 31), (0, 2, 295),
    (0, 3, 197), (0, 2, 296), (14, 2, 70), (0, 2, 297),
    (0, 5, 119), (0, 2, 298), (0, 3, 199), (0, 2, 299),
    (15, 16, 25), (0, 2, 300), (16, 20, 77), (0, 2, 301),
    (0, 3, 201), (0, 2, 302), (0, 5, 121), (0, 2, 303),
    (15, 2, 4), (0, 2, 304), (0, 3, 203), (0, 2, 305)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_611_634 : Covers 611 635 :=
  block (lo := 611) [
    (0, 13, 47), (0, 2, 306), (18, 10, 218), (0, 2, 307),
    (0, 3, 205), (0, 2, 308), (13, 19, 1), (0, 2, 309),
    (18, 14, 7), (0, 2, 310), (0, 3, 207), (0, 2, 311),
    (0, 7, 89), (0, 2, 312), (0, 5, 125), (0, 2, 313),
    (0, 3, 209), (0, 2, 314), (0, 17, 37), (0, 2, 315),
    (1, 14, 3), (0, 2, 316), (0, 3, 211), (0, 2, 317)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_635_658 : Covers 635 659 :=
  block (lo := 635) [
    (0, 5, 127), (0, 2, 318), (0, 7, 91), (0, 2, 319),
    (0, 3, 213), (0, 2, 320), (1, 35, 60), (0, 2, 321),
    (51, 1, 56), (0, 2, 322), (0, 3, 215), (0, 2, 323),
    (17, 2, 11), (0, 2, 324), (0, 11, 59), (0, 2, 325),
    (0, 3, 217), (0, 2, 326), (1, 7, 1), (0, 2, 327),
    (0, 5, 131), (0, 2, 328), (0, 3, 219), (0, 2, 329)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_659_682 : Covers 659 683 :=
  block (lo := 659) [
    (44, 38, 63), (0, 2, 330), (7, 26, 7), (0, 2, 331),
    (0, 3, 221), (0, 2, 332), (0, 5, 133), (0, 2, 333),
    (0, 23, 29), (0, 2, 334), (0, 3, 223), (0, 2, 335),
    (0, 11, 61), (0, 2, 336), (7, 192, 35), (0, 2, 337),
    (0, 3, 225), (0, 2, 338), (14, 3, 11), (0, 2, 339),
    (0, 7, 97), (0, 2, 340), (0, 3, 227), (0, 2, 341)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_683_706 : Covers 683 707 :=
  block (lo := 683) [
    (26, 1, 13), (0, 2, 342), (0, 5, 137), (0, 2, 343),
    (0, 3, 229), (0, 2, 344), (0, 13, 53), (0, 2, 345),
    (7, 17, 35), (0, 2, 346), (0, 3, 231), (0, 2, 347),
    (0, 5, 139), (0, 2, 348), (0, 17, 41), (0, 2, 349),
    (0, 3, 233), (0, 2, 350), (35, 37, 61), (0, 2, 351),
    (0, 19, 37), (0, 2, 352), (0, 3, 235), (0, 2, 353)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_707_730 : Covers 707 731 :=
  block (lo := 707) [
    (0, 7, 101), (0, 2, 354), (6, 1, 9), (0, 2, 355),
    (0, 3, 237), (0, 2, 356), (0, 23, 31), (0, 2, 357),
    (0, 5, 143), (0, 2, 358), (0, 3, 239), (0, 2, 359),
    (16, 88, 31), (0, 2, 360), (0, 7, 103), (0, 2, 361),
    (0, 3, 241), (0, 2, 362), (0, 5, 145), (0, 2, 363),
    (13, 14, 65), (0, 2, 364), (0, 3, 243), (0, 2, 365)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_731_754 : Covers 731 755 :=
  block (lo := 731) [
    (0, 17, 43), (0, 2, 366), (3, 10, 56), (0, 2, 367),
    (0, 3, 245), (0, 2, 368), (0, 11, 67), (0, 2, 369),
    (60, 35, 75), (0, 2, 370), (0, 3, 247), (0, 2, 371),
    (3, 72, 70), (0, 2, 372), (0, 5, 149), (0, 2, 373),
    (0, 3, 249), (0, 2, 374), (0, 7, 107), (0, 2, 375),
    (74, 2, 32), (0, 2, 376), (0, 3, 251), (0, 2, 377)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_755_778 : Covers 755 779 :=
  block (lo := 755) [
    (0, 5, 151), (0, 2, 378), (27, 34, 2), (0, 2, 379),
    (0, 3, 253), (0, 2, 380), (61, 2, 55), (0, 2, 381),
    (0, 7, 109), (0, 2, 382), (0, 3, 255), (0, 2, 383),
    (0, 13, 59), (0, 2, 384), (1, 13, 5), (0, 2, 385),
    (0, 3, 257), (0, 2, 386), (5, 4, 27), (0, 2, 387),
    (0, 5, 155), (0, 2, 388), (0, 3, 259), (0, 2, 389)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_779_802 : Covers 779 803 :=
  block (lo := 779) [
    (0, 19, 41), (0, 2, 390), (0, 11, 71), (0, 2, 391),
    (0, 3, 261), (0, 2, 392), (0, 5, 157), (0, 2, 393),
    (16, 14, 31), (0, 2, 394), (0, 3, 263), (0, 2, 395),
    (0, 7, 113), (0, 2, 396), (0, 13, 61), (0, 2, 397),
    (0, 3, 265), (0, 2, 398), (28, 42, 3), (0, 2, 399),
    (0, 17, 47), (0, 2, 400), (0, 3, 267), (0, 2, 401)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_803_826 : Covers 803 827 :=
  block (lo := 803) [
    (0, 11, 73), (0, 2, 402), (0, 5, 161), (0, 2, 403),
    (0, 3, 269), (0, 2, 404), (1, 3, 5), (0, 2, 405),
    (35, 6, 2), (0, 2, 406), (0, 3, 271), (0, 2, 407),
    (0, 5, 163), (0, 2, 408), (0, 19, 43), (0, 2, 409),
    (0, 3, 273), (0, 2, 410), (5, 7, 1), (0, 2, 411),
    (44, 16, 3), (0, 2, 412), (0, 3, 275), (0, 2, 413)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_827_850 : Covers 827 851 :=
  block (lo := 827) [
    (2, 24, 4), (0, 2, 414), (50, 8, 22), (0, 2, 415),
    (0, 3, 277), (0, 2, 416), (0, 7, 119), (0, 2, 417),
    (0, 5, 167), (0, 2, 418), (0, 3, 279), (0, 2, 419),
    (7, 31, 35), (0, 2, 420), (0, 29, 29), (0, 2, 421),
    (0, 3, 281), (0, 2, 422), (0, 5, 169), (0, 2, 423),
    (0, 7, 121), (0, 2, 424), (0, 3, 283), (0, 2, 425)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_851_874 : Covers 851 875 :=
  block (lo := 851) [
    (0, 23, 37), (0, 2, 426), (13, 29, 78), (0, 2, 427),
    (0, 3, 285), (0, 2, 428), (32, 13, 185), (0, 2, 429),
    (34, 1, 23), (0, 2, 430), (0, 3, 287), (0, 2, 431),
    (69, 21, 64), (0, 2, 432), (0, 5, 173), (0, 2, 433),
    (0, 3, 289), (0, 2, 434), (0, 11, 79), (0, 2, 435),
    (0, 13, 67), (0, 2, 436), (0, 3, 291), (0, 2, 437)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_875_898 : Covers 875 899 :=
  block (lo := 875) [
    (0, 5, 175), (0, 2, 438), (41, 2, 2), (0, 2, 439),
    (0, 3, 293), (0, 2, 440), (8, 7, 5), (0, 2, 441),
    (10, 37, 21), (0, 2, 442), (0, 3, 295), (0, 2, 443),
    (4, 57, 2), (0, 2, 444), (0, 7, 127), (0, 2, 445),
    (0, 3, 297), (0, 2, 446), (0, 19, 47), (0, 2, 447),
    (0, 5, 179), (0, 2, 448), (0, 3, 299), (0, 2, 449)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_899_922 : Covers 899 923 :=
  block (lo := 899) [
    (0, 29, 31), (0, 2, 450), (0, 17, 53), (0, 2, 451),
    (0, 3, 301), (0, 2, 452), (0, 5, 181), (0, 2, 453),
    (5, 70, 10), (0, 2, 454), (0, 3, 303), (0, 2, 455),
    (29, 2, 96), (0, 2, 456), (0, 11, 83), (0, 2, 457),
    (0, 3, 305), (0, 2, 458), (0, 7, 131), (0, 2, 459),
    (13, 2, 17), (0, 2, 460), (0, 3, 307), (0, 2, 461)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_923_946 : Covers 923 947 :=
  block (lo := 923) [
    (0, 13, 71), (0, 2, 462), (0, 5, 185), (0, 2, 463),
    (0, 3, 309), (0, 2, 464), (19, 34, 70), (0, 2, 465),
    (0, 7, 133), (0, 2, 466), (0, 3, 311), (0, 2, 467),
    (0, 5, 187), (0, 2, 468), (19, 2, 11), (0, 2, 469),
    (0, 3, 313), (0, 2, 470), (45, 10, 8), (0, 2, 471),
    (0, 23, 41), (0, 2, 472), (0, 3, 315), (0, 2, 473)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_947_970 : Covers 947 971 :=
  block (lo := 947) [
    (64, 3, 63), (0, 2, 474), (0, 13, 73), (0, 2, 475),
    (0, 3, 317), (0, 2, 476), (78, 15, 15), (0, 2, 477),
    (0, 5, 191), (0, 2, 478), (0, 3, 319), (0, 2, 479),
    (0, 7, 137), (0, 2, 480), (0, 31, 31), (0, 2, 481),
    (0, 3, 321), (0, 2, 482), (0, 5, 193), (0, 2, 483),
    (18, 15, 66), (0, 2, 484), (0, 3, 323), (0, 2, 485)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_971_994 : Covers 971 995 :=
  block (lo := 971) [
    (2, 18, 10), (0, 2, 486), (0, 7, 139), (0, 2, 487),
    (0, 3, 325), (0, 2, 488), (5, 56, 37), (0, 2, 489),
    (0, 11, 89), (0, 2, 490), (0, 3, 327), (0, 2, 491),
    (5, 3, 1), (0, 2, 492), (0, 5, 197), (0, 2, 493),
    (0, 3, 329), (0, 2, 494), (0, 23, 43), (0, 2, 495),
    (26, 12, 195), (0, 2, 496), (0, 3, 331), (0, 2, 497)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem indices_995_997 : Covers 995 998 :=
  block (lo := 995) [
    (0, 5, 199), (0, 2, 498), (12, 3, 75)] (by decide +kernel)

theorem finite_splits : OMA.R_OeisA236998_conjecture_1_R2_H2_R1.H1 := by
  have h : Covers 11 998 :=
    (join (join (join (join (join indices_11_34 indices_35_58) (join indices_59_82 (join indices_83_106 indices_107_130))) (join (join indices_131_154 indices_155_178) (join indices_179_202 (join indices_203_226 indices_227_250)))) (join (join (join indices_251_274 indices_275_298) (join indices_299_322 (join indices_323_346 indices_347_370))) (join (join indices_371_394 (join indices_395_418 indices_419_442)) (join indices_443_466 (join indices_467_490 indices_491_514))))) (join (join (join (join indices_515_538 indices_539_562) (join indices_563_586 (join indices_587_610 indices_611_634))) (join (join indices_635_658 indices_659_682) (join indices_683_706 (join indices_707_730 indices_731_754)))) (join (join (join indices_755_778 indices_779_802) (join indices_803_826 (join indices_827_850 indices_851_874))) (join (join indices_875_898 (join indices_899_922 indices_923_946)) (join indices_947_970 (join indices_971_994 indices_995_997))))))
  intro p c hp hlo hhi hc h38 h55
  exact h p hlo (by omega) hp c hc h38 h55

end TotientSplitCertificate

theorem OMA.solution : OMA.R_OeisA236998_conjecture_1_R2_H2_R1.H1 :=
  TotientSplitCertificate.finite_splits
