import Mathlib

/-! Sun’s diagonal polygonal-number conjecture for every m ≥ 12.
The catalogue uses ordinary polygonal numbers, with all indices nonnegative.
The large-order argument is shared with the submitted reduction's third step.
For 12 ≤ m ≤ 65, the kernel checks finite prefix and residue certificates. -/

namespace OeisA160324
def polygonalNumber (k x : ℕ) : ℕ := (k - 2) * (x * (x - 1) / 2) + x
end OeisA160324

namespace SunPolygonal

open OeisA160324 (polygonalNumber)

def value (s : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => polygonalNumber s x + value (s + 1) xs

def represents (s d n : ℕ) : Prop :=
  ∃ xs : List ℕ, xs.length = d ∧ value s xs = n

lemma value_append (s : ℕ) (xs ys : List ℕ) :
    value s (xs ++ ys) = value s xs + value (s + xs.length) ys := by
  induction xs generalizing s with
  | nil => simp [value]
  | cons x xs ih => simp [value, ih, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

lemma join {s d e n v : ℕ} (left : represents s d n) (right : represents (s+d) e v) :
    represents s (d+e) (n+v) := by
  obtain ⟨xs, hx, hnx⟩ := left
  obtain ⟨ys, hy, hvy⟩ := right
  exact ⟨xs ++ ys, by simp [hx, hy], by simp [value_append, hx, hnx, hvy]⟩

lemma zero_one (s d r : ℕ) (hr : r ≤ d) : represents s d r := by
  induction d generalizing s r with
  | zero =>
    have : r = 0 := by omega
    subst r
    exact ⟨[], rfl, rfl⟩
  | succ d ih =>
    cases r with
    | zero =>
      obtain ⟨xs, h, e⟩ := ih (s+1) 0 (by omega)
      exact ⟨0::xs, by simp [h], by simp [value, polygonalNumber, e]⟩
    | succ r =>
      obtain ⟨xs, h, e⟩ := ih (s+1) r (by omega)
      exact ⟨1::xs, by simp [h], by simp [value, polygonalNumber, e, Nat.add_comm]⟩

/-- Surround a block by any requested number of ones among the other positions. -/
lemma surround {s t i r c v : ℕ} (hi : i ≤ t) (hr : r ≤ t)
    (block : represents (s+i) c v) : represents s (t+c) (v+r) := by
  let u := min r i
  have hu : u ≤ i := Nat.min_le_right _ _
  have ur : u ≤ r := Nat.min_le_left _ _
  have rem : r-u ≤ t-i := by dsimp [u]; omega
  have left := zero_one s i u hu
  have right := zero_one (s+(i+c)) (t-i) (r-u) rem
  have h := join left (join block (by simpa [Nat.add_assoc] using right))
  convert h using 1 <;> omega

lemma at_two (s : ℕ) (hs : 2 ≤ s) : polygonalNumber s 2 = s := by
  simp [polygonalNumber]
  omega

lemma one_large (s t i r : ℕ) (hs : 2 ≤ s) (hi : i ≤ t) (hr : r ≤ t) :
    represents s (t+1) (s+i+r) := by
  apply surround hi hr
  exact ⟨[2], rfl, by simp [value, at_two, show 2 ≤ s+i by omega]⟩

lemma two_large (s t i r : ℕ) (hs : 2 ≤ s) (hi : i ≤ t) (hr : r ≤ t) :
    represents s (t+2) ((s+i+(s+i+1))+r) := by
  apply surround hi hr
  exact ⟨[2,2], rfl, by simp [value, at_two, show 2 ≤ s+i by omega, show 2 ≤ s+i+1 by omega]⟩

lemma twice_half (u : ℕ) : 2 * (((u+1)*u)/2) = (u+1)*u := by
  have h : 2 ∣ (u+1)*u := by
    rcases (show 2 ∣ u ∨ 2 ∣ u+1 by omega) with he | he
    · exact dvd_mul_of_dvd_right he _
    · exact dvd_mul_of_dvd_left he _
  omega

/-- Consecutive polygonal indices at orders four apart produce a square. -/
lemma pair_square (a x : ℕ) :
    polygonalNumber (a+2) (x+1) + polygonalNumber (a+6) x = (a+2)*x^2+1 := by
  cases x with
  | zero => simp [polygonalNumber]
  | succ u =>
    have h := twice_half u
    have h' := twice_half (u+1)
    simp only [polygonalNumber, Nat.add_sub_cancel, show a+6-2 = a+4 by omega]
    nlinarith only [h, h', congrArg (fun z : ℕ => a*z) h, congrArg (fun z : ℕ => a*z) h']

lemma square_block (a t : ℕ) : represents (a+2) 16 (8+(2*a+15)*t) := by
  obtain ⟨w,x,y,z, ht⟩ := Nat.sum_four_squares t
  refine ⟨[w+1,x+1,y+1,z+1,w,x,y,z,z+1,y+1,x+1,w+1,z,y,x,w], rfl, ?_⟩
  rw [← ht]
  dsimp only [value]
  nlinarith only [pair_square a w, pair_square (a+1) x, pair_square (a+2) y,
    pair_square (a+3) z, pair_square (a+8) z, pair_square (a+9) y,
    pair_square (a+10) x, pair_square (a+11) w]

lemma large_order (m n : ℕ) (hm : 66 ≤ m) : represents (m+1) m n := by
  by_cases hsmall : n ≤ m
  · exact zero_one (m+1) m n hsmall
  by_cases hmid : n < 2*m+43
  · let i := min (n-(m+1)) (m-1)
    have hi : i ≤ m-1 := Nat.min_le_right _ _
    have hr : n-(m+1+i) ≤ m-1 := by dsimp [i]; omega
    have h := one_large (m+1) (m-1) i (n-(m+1+i)) (by omega) hi hr
    convert h using 1 <;> (try dsimp [i]) <;> omega
  let k := 2*m+13
  let d := n-(2*m+43)
  let b := d % k
  let t := m-18
  let i := min (b/2) t
  have hb : b < k := Nat.mod_lt _ (by dsimp [k]; omega)
  have hi : i ≤ t := Nat.min_le_right _ _
  have hr : b-2*i ≤ t := by dsimp [i, t, k] at *; omega
  have hsum : 2*i+(b-2*i)=b := by dsimp [i]; omega
  have sq := square_block (m-1) (d/k)
  rw [show m-1+2=m+1 by omega, show 2*(m-1)+15=k by dsimp [k]; omega] at sq
  have tail := two_large (m+1+16) t i (b-2*i) (by omega) hi hr
  have both := join sq tail
  have eqn : b + k*(d/k) = d := Nat.mod_add_div d k
  convert both using 1 <;> dsimp [t, d] at * <;> omega

lemma value_fin (s : ℕ) (xs : List ℕ) :
    value s xs = ∑ i : Fin xs.length, polygonalNumber (s+(i:ℕ)) (xs.get i) := by
  induction xs generalizing s with
  | nil => simp [value]
  | cons x xs ih =>
    change value s (x::xs) = ∑ i : Fin (xs.length+1), polygonalNumber (s+(i:ℕ)) ((x::xs).get i)
    rw [Fin.sum_univ_succ]
    simpa [value, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      congrArg (polygonalNumber s x + ·) (ih (s+1))

lemma to_catalog {m n : ℕ} (h : represents (m+1) m n) :
    ∃ x : Fin m → ℕ, n = ∑ i : Fin m, polygonalNumber (m+(i:ℕ)+1) (x i) := by
  obtain ⟨xs, hlen, hval⟩ := h
  subst m
  refine ⟨xs.get, ?_⟩
  rw [← hval]
  simpa only [Nat.add_right_comm] using (value_fin (xs.length+1) xs)



/-- Bits from one extra polygonal position whose index is less than `choices`. -/
def addChoices (s bits : ℕ) : (choices : ℕ) → ℕ
  | 0 => 0
  | j+1 => addChoices s bits j ||| (bits <<< polygonalNumber s j)

lemma addChoices_sound (s bits choices n : ℕ)
    (hn : (addChoices s bits choices).testBit n = true) :
    ∃ x, polygonalNumber s x ≤ n ∧ bits.testBit (n - polygonalNumber s x) = true := by
  induction choices with
  | zero => simp [addChoices] at hn
  | succ j ih =>
    simp only [addChoices, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hn
    rcases hn with h | h
    · exact ih h
    · exact ⟨j, h⟩

/-- Bit n certifies a representation by d positions starting at order s.
Keep the lowest cap bits and allow each index from zero up to choices − 1. -/
def reachableWith (cap choices s : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => addChoices s (reachableWith cap choices (s+1) d) choices % 2^cap

lemma reachableWith_sound (cap choices s d n : ℕ)
    (hn : (reachableWith cap choices s d).testBit n = true) : represents s d n := by
  induction d generalizing s n with
  | zero =>
    have hz : n = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hn
    subst n
    exact ⟨[], rfl, rfl⟩
  | succ d ih =>
    simp only [reachableWith, Nat.testBit_mod_two_pow, Bool.and_eq_true] at hn
    obtain ⟨x, hle, hbit⟩ := addChoices_sound _ _ _ _ hn.2
    obtain ⟨xs, hlen, he⟩ := ih _ _ hbit
    exact ⟨x::xs, by simp [hlen], by simp only [value, he]; omega⟩

abbrev reachable := reachableWith 520 6

lemma reachable_sound (s d n : ℕ) (hn : (reachable s d).testBit n = true) :
    represents s d n := reachableWith_sound _ _ _ _ _ hn

/-- Fold a finite number of consecutive blocks of k bits onto their residues. -/
def foldResidues (k bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => foldResidues k bits j ||| (bits >>> (k*j))

lemma foldResidues_sound (k bits count r : ℕ)
    (hr : (foldResidues k bits count).testBit r = true) :
    ∃ j, bits.testBit (k*j+r) = true := by
  induction count with
  | zero => simp [foldResidues] at hr
  | succ j ih =>
    simp only [foldResidues, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true] at hr
    rcases hr with h | h
    · exact ih h
    · exact ⟨j, h⟩

def certified (m : ℕ) : Bool :=
  let k := 2*m+13
  let full := reachable (m+1) m
  let tail := reachable (m+17) (m-16) % 2^512
  (full == 2^520-1) && (foldResidues k tail 11 % 2^k == 2^k-1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem checked_rows : ((List.range 47).all (fun i => certified (i+19))) = true := by
  decide +kernel

lemma medium_order (m n : ℕ) (hlo : 19 ≤ m) (hhi : m < 66) : represents (m+1) m n := by
  have hrow : certified m = true := by
    have hi : m-19 ∈ List.range 47 := List.mem_range.mpr (by omega)
    simpa [Nat.sub_add_cancel hlo] using (List.all_eq_true.mp checked_rows) (m-19) hi
  let k := 2*m+13
  have hk : 0 < k := by dsimp [k]; omega
  change (_ && _) = true at hrow
  simp only [Bool.and_eq_true] at hrow
  obtain ⟨hfull, hres⟩ := hrow
  have full : reachable (m+1) m = 2^520-1 := beq_iff_eq.mp hfull
  have res : foldResidues k (reachable (m+17) (m-16) % 2^512) 11 % 2^k = 2^k-1 :=
    beq_iff_eq.mp hres
  by_cases small : n < 520
  · apply reachable_sound
    rw [full, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true small
  let r := (n-8) % k
  let t := (n-8) / k
  have hr : r < k := Nat.mod_lt _ hk
  have decomp : r + k*t = n-8 := Nat.mod_add_div _ _
  have bit := congrArg (fun bits : ℕ => bits.testBit r) res
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hr, decide_true,
    Bool.true_and] at bit
  obtain ⟨j, hj⟩ := foldResidues_sound _ _ _ _ bit
  simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hj
  have hjt : j ≤ t := by
    by_contra! h
    have hh := Nat.mul_le_mul_left k (show t+1 ≤ j by omega)
    rw [Nat.mul_succ] at hh
    omega
  have split : k*(t-j) + k*j = k*t := by rw [← Nat.mul_add, Nat.sub_add_cancel hjt]
  have sq := square_block (m-1) (t-j)
  rw [show m-1+2 = m+1 by omega, show 2*(m-1)+15 = k by dsimp [k]; omega] at sq
  have tail := reachable_sound (m+17) (m-16) (k*j+r) hj.2
  have both := join sq tail
  convert both using 1 <;> omega


/-- Four pairs of pairs, reflected around the one free central order. -/
lemma centered_block (a t h : ℕ) :
    represents (a+2) 17 (8+(2*a+16)*t+polygonalNumber (a+10) h) := by
  obtain ⟨w,x,y,z, ht⟩ := Nat.sum_four_squares t
  refine ⟨[w+1,x+1,y+1,z+1,w,x,y,z,h,z+1,y+1,x+1,w+1,z,y,x,w], rfl, ?_⟩
  rw [← ht]
  dsimp only [value]
  nlinarith only [pair_square a w, pair_square (a+1) x, pair_square (a+2) y,
    pair_square (a+3) z, pair_square (a+9) z, pair_square (a+10) y,
    pair_square (a+11) x, pair_square (a+12) w]

/-- The central order alone gives every residue in dimensions 17 and 18. -/
def centerCertificate (m : ℕ) : Bool :=
  let k := 2*m+14
  (reachableWith 66000 21 (m+1) m == 2^66000-1) &&
    (List.range k).all (fun r => (List.range 74).any (fun x =>
      let b := polygonalNumber (m+9) x
      decide (8+b ≤ 66000 ∧ b % k = r)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem checked_centers : ((List.range 2).all (fun i => centerCertificate (i+17))) = true := by
  decide +kernel

lemma center_order (m n : ℕ) (hlo : 17 ≤ m) (hhi : m < 19) : represents (m+1) m n := by
  have hrow : centerCertificate m = true := by
    have hi : m-17 ∈ List.range 2 := List.mem_range.mpr (by omega)
    simpa [Nat.sub_add_cancel hlo] using (List.all_eq_true.mp checked_centers) (m-17) hi
  let k := 2*m+14
  have hk : 0 < k := by dsimp [k]; omega
  change (_ && _) = true at hrow
  simp only [Bool.and_eq_true] at hrow
  obtain ⟨hfull, hres⟩ := hrow
  have full : reachableWith 66000 21 (m+1) m = 2^66000-1 := beq_iff_eq.mp hfull
  by_cases small : n < 66000
  · apply reachableWith_sound 66000 21
    rw [full, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true small
  let r := (n-8) % k
  let t := (n-8) / k
  have hr : r < k := Nat.mod_lt _ hk
  have decomp : r + k*t = n-8 := Nat.mod_add_div _ _
  have covered := (List.all_eq_true.mp hres) r (List.mem_range.mpr hr)
  obtain ⟨x, _, hx⟩ := List.any_eq_true.mp covered
  simp only [decide_eq_true_eq] at hx
  let b := polygonalNumber (m+9) x
  have bound : 8+b ≤ 66000 := hx.1
  have residue : b % k = r := hx.2
  have db := Nat.mod_add_div b k
  rw [residue] at db
  have hjt : b/k ≤ t := by
    by_contra! h
    have hh := Nat.mul_le_mul_left k (show t+1 ≤ b/k by omega)
    rw [Nat.mul_succ] at hh
    omega
  have split : k*(t-b/k) + k*(b/k) = k*t := by rw [← Nat.mul_add, Nat.sub_add_cancel hjt]
  have sq := centered_block (m-1) (t-b/k) x
  rw [show m-1+2 = m+1 by omega, show 2*(m-1)+16 = k by dsimp [k]; omega,
    show m-1+10 = m+9 by omega] at sq
  change represents (m+1) 17 (8+k*(t-b/k)+b) at sq
  have both := join sq (zero_one (m+1+17) (m-17) 0 (Nat.zero_le _))
  convert both using 1 <;> omega


lemma twice_polygon (a x : ℕ) :
    2*polygonalNumber (a+2) x + a*x = a*x^2 + 2*x := by
  cases x with
  | zero => simp [polygonalNumber]
  | succ u =>
    have h := congrArg (fun z : ℕ => a*z) (twice_half u)
    simp only [polygonalNumber, Nat.add_sub_cancel, Nat.succ_sub_one]
    nlinarith only [h]

lemma equal_parity_pair (a b : ℕ) (h : a%2 = b%2) :
    ∃ u v : ℕ, a^2+b^2 = 2*u^2+2*v^2 := by
  have ordered (x y : ℕ) (hy : y ≤ x) (hp : x%2 = y%2) :
      ∃ u v : ℕ, x^2+y^2 = 2*u^2+2*v^2 := by
    let u := (x+y)/2
    let v := (x-y)/2
    have hu : u = y+v := by dsimp [u,v]; omega
    have hx : x = y+2*v := by dsimp [v]; omega
    refine ⟨u, v, ?_⟩
    have su := congrArg (fun z : ℕ => z^2) hu
    have sx := congrArg (fun z : ℕ => z^2) hx
    nlinarith only [su, sx]
  by_cases hy : b ≤ a
  · exact ordered a b hy h
  obtain ⟨u,v, huv⟩ := ordered b a (by omega) h.symm
  exact ⟨u,v,by omega⟩

/-- Pair two of the four squares whose roots have the same parity. -/
lemma weighted_four_squares (t : ℕ) :
    ∃ w x y z : ℕ, w^2+x^2+2*y^2+2*z^2 = t := by
  obtain ⟨a,b,c,d,ht⟩ := Nat.sum_four_squares t
  by_cases h : a%2 = b%2
  · obtain ⟨y,z,e⟩ := equal_parity_pair a b h
    exact ⟨c,d,y,z,by omega⟩
  by_cases h' : a%2 = c%2
  · obtain ⟨y,z,e⟩ := equal_parity_pair a c h'
    exact ⟨b,d,y,z,by omega⟩
  obtain ⟨y,z,e⟩ := equal_parity_pair b c (by omega)
  exact ⟨a,d,y,z,by omega⟩

/-- A bounded prefix and two free polygonal orders suffice for these five rows. -/
def twoFreeCertificate (m k c s u : ℕ) : Bool :=
  (reachableWith 20000 16 (m+1) m == 2^20000-1) &&
    (List.range k).all (fun r => (List.range 31).any (fun x => (List.range 31).any (fun y =>
      let b := c + polygonalNumber s x + polygonalNumber u y
      decide (b ≤ 20000 ∧ b % k = r))))

lemma fill_progression (b n k : ℕ) (hb : b ≤ n) (hr : b % k = n % k) :
    ∃ q : ℕ, b+k*q = n := by
  have hn := Nat.mod_add_div n k
  have hd := Nat.mod_add_div b k
  rw [hr] at hd
  have hle : b/k ≤ n/k := Nat.div_le_div_right hb
  have split : k*(n/k-b/k)+k*(b/k) = k*(n/k) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  exact ⟨n/k-b/k, by omega⟩

lemma two_free_order (m k c s u : ℕ) (hk : 0 < k)
    (block : ∀ t x y, represents (m+1) m
      (c+k*t+polygonalNumber s x+polygonalNumber u y))
    (cert : twoFreeCertificate m k c s u = true) (n : ℕ) : represents (m+1) m n := by
  change (_ && _) = true at cert
  simp only [Bool.and_eq_true] at cert
  obtain ⟨hfull, hcover⟩ := cert
  by_cases small : n < 20000
  · apply reachableWith_sound 20000 16
    have hh : reachableWith 20000 16 (m+1) m = 2^20000-1 := beq_iff_eq.mp hfull
    rw [hh, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true small
  have h := (List.all_eq_true.mp hcover) (n%k) (List.mem_range.mpr (Nat.mod_lt _ hk))
  obtain ⟨x, _, hx⟩ := List.any_eq_true.mp h
  obtain ⟨y, _, hy⟩ := List.any_eq_true.mp hx
  simp only [decide_eq_true_eq] at hy
  obtain ⟨q,hq⟩ := fill_progression _ n k (by omega) hy.2
  have hblock := block q x y
  convert hblock using 1
  omega

lemma block12 (t h i : ℕ) :
    represents 13 12 (24+60*t+polygonalNumber 16 h+polygonalNumber 17 i) := by
  obtain ⟨w,x,y,z, ht⟩ := weighted_four_squares t
  refine ⟨[4*y, 2*z+1, 2*w+1, h, i, 2*y+1, 2*w, x+2, 3*z, 2*x, z+1, x], rfl, ?_⟩
  rw [← ht]
  dsimp only [value]
  nlinarith only [twice_polygon 13 (2*w+1), twice_polygon 17 (2*w), twice_polygon 18 (x+2),
    twice_polygon 20 (2*x), twice_polygon 22 (x), twice_polygon 11 (4*y),
    twice_polygon 16 (2*y+1), twice_polygon 12 (2*z+1), twice_polygon 19 (3*z),
    twice_polygon 21 (z+1)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma certificate12 : twoFreeCertificate 12 60 24 16 17 = true := by decide +kernel

lemma block13 (t h i : ℕ) :
    represents 14 13 (5+72*t+polygonalNumber 24 h+polygonalNumber 25 i) := by
  obtain ⟨w,x,y,z, ht⟩ := weighted_four_squares t
  refine ⟨[2*w+1, w+1, 3*y+1, w, 2*x+1, 2*w, 3*y, 3*z+1, 2*x, z, h, i, 2*z], rfl, ?_⟩
  rw [← ht]
  dsimp only [value]
  nlinarith only [twice_polygon 12 (2*w+1), twice_polygon 13 (w+1), twice_polygon 15 (w),
    twice_polygon 17 (2*w), twice_polygon 16 (2*x+1), twice_polygon 20 (2*x),
    twice_polygon 14 (3*y+1), twice_polygon 18 (3*y), twice_polygon 19 (3*z+1),
    twice_polygon 21 (z), twice_polygon 24 (2*z)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma certificate13 : twoFreeCertificate 13 72 5 24 25 = true := by decide +kernel

lemma block14 (t h i : ℕ) :
    represents 15 14 (4+96*t+polygonalNumber 19 h+polygonalNumber 27 i) := by
  obtain ⟨w,x,y,z, ht⟩ := Nat.sum_four_squares t
  refine ⟨[2*w, 2*w, 3*x+1, x, h, x, 2*y, y, 2*w+1, 2*z+1, x, 2*y+1, i, 2*z], rfl, ?_⟩
  rw [← ht]
  dsimp only [value]
  nlinarith only [twice_polygon 13 (2*w), twice_polygon 14 (2*w), twice_polygon 21 (2*w+1),
    twice_polygon 15 (3*x+1), twice_polygon 16 (x), twice_polygon 18 (x),
    twice_polygon 23 (x), twice_polygon 19 (2*y), twice_polygon 20 (y),
    twice_polygon 24 (2*y+1), twice_polygon 22 (2*z+1), twice_polygon 26 (2*z)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma certificate14 : twoFreeCertificate 14 96 4 19 27 = true := by decide +kernel

lemma block15 (t h i : ℕ) :
    represents 16 15 (7+68*t+polygonalNumber 23 h+polygonalNumber 25 i) := by
  obtain ⟨w,x,y,z, ht⟩ := Nat.sum_four_squares t
  refine ⟨[x+1, 2*w+1, 2*y, 2*z, z+1, 2*w, y+1, h, z, i, 2*x, y, x+1, y+1, z+1], rfl, ?_⟩
  rw [← ht]
  dsimp only [value]
  nlinarith only [twice_polygon 15 (2*w+1), twice_polygon 19 (2*w), twice_polygon 14 (x+1),
    twice_polygon 24 (2*x), twice_polygon 26 (x+1), twice_polygon 16 (2*y),
    twice_polygon 20 (y+1), twice_polygon 25 (y), twice_polygon 27 (y+1),
    twice_polygon 17 (2*z), twice_polygon 18 (z+1), twice_polygon 22 (z),
    twice_polygon 28 (z+1)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma certificate15 : twoFreeCertificate 15 68 7 23 25 = true := by decide +kernel

lemma block16 (t h i : ℕ) :
    represents 17 16 (7+74*t+polygonalNumber 26 h+polygonalNumber 31 i) := by
  obtain ⟨w,x,y,z, ht⟩ := Nat.sum_four_squares t
  refine ⟨[2*w, w, 2*y, 2*w+1, 2*z, z+1, x+1, z, x+1, h, y+1, 2*x, y+1, y, i, z+1], rfl, ?_⟩
  rw [← ht]
  dsimp only [value]
  nlinarith only [twice_polygon 15 (2*w), twice_polygon 16 (w), twice_polygon 18 (2*w+1),
    twice_polygon 21 (x+1), twice_polygon 23 (x+1), twice_polygon 26 (2*x),
    twice_polygon 17 (2*y), twice_polygon 25 (y+1), twice_polygon 27 (y+1),
    twice_polygon 28 (y), twice_polygon 19 (2*z), twice_polygon 20 (z+1),
    twice_polygon 22 (z), twice_polygon 30 (z+1)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma certificate16 : twoFreeCertificate 16 74 7 26 31 = true := by decide +kernel

/-- Universality with ordinary nonnegative indices for every dimension from 12 onward. -/
theorem universal_from_twelve (m : ℕ) (hm : 12 ≤ m) (n : ℕ) :
    ∃ x : Fin m → ℕ, n = ∑ i : Fin m, polygonalNumber (m+(i:ℕ)+1) (x i) := by
  apply to_catalog
  by_cases hlow : m < 17
  · have options : m=12 ∨ m=13 ∨ m=14 ∨ m=15 ∨ m=16 := by omega
    rcases options with rfl | rfl | rfl | rfl | rfl
    · exact two_free_order 12 60 _ _ _ (by decide) block12 certificate12 n
    · exact two_free_order 13 72 _ _ _ (by decide) block13 certificate13 n
    · exact two_free_order 14 96 _ _ _ (by decide) block14 certificate14 n
    · exact two_free_order 15 68 _ _ _ (by decide) block15 certificate15 n
    · exact two_free_order 16 74 _ _ _ (by decide) block16 certificate16 n
  by_cases hsmall : m < 19
  · exact center_order m n (by omega) hsmall
  by_cases h : m < 66
  · exact medium_order m n (by omega) h
  · exact large_order m n (by omega)

end SunPolygonal

#print axioms SunPolygonal.universal_from_twelve
