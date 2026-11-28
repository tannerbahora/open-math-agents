import Mathlib

/-! Sun’s diagonal polygonal-number conjecture for every m ≥ 11.
The catalogue uses ordinary polygonal numbers, with all indices nonnegative.
The large-order argument is shared with the submitted reduction's third step.
For 11 ≤ m ≤ 65, the kernel checks finite prefix and residue certificates. -/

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

/- Ten orders give 108 + 648 times a universal quaternary form.
Order 14 is free to set the residue of the target. -/
set_option maxHeartbeats 1200000 in
lemma block11 (t h : ℕ) : represents 12 11 (108+polygonalNumber 14 h+648*t) := by
  obtain ⟨a,b,y,z, form⟩ := weighted_four_squares t
  refine ⟨[2*z+5, 8*b, h, 3*b, 9*y+1, 13*z, 6*a+1, z, 9*y, 5*b+1, 6*a], rfl, ?_⟩
  rw [← form]
  dsimp only [value]
  nlinarith only [twice_polygon 10 (2*z+5), twice_polygon 11 (8*b),
    twice_polygon 13 (3*b), twice_polygon 14 (9*y+1), twice_polygon 15 (13*z),
    twice_polygon 16 (6*a+1), twice_polygon 17 z, twice_polygon 18 (9*y),
    twice_polygon 19 (5*b+1), twice_polygon 20 (6*a)]

/-- Invert h ↦ 108 + h + 6h(h−1) modulo 648 by successive substitution. -/
def index11 (r : ℕ) : ℕ :=
  let lift := fun u : ℕ => (r+648-(108+6*u*(u-1))%648)%648
  lift (lift (lift (lift 0)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma certificate11 :
    reachableWith 2508528 180 12 11 = 2^2508528-1 ∧
    (List.range 648).all (fun r =>
      let b := 108 + polygonalNumber 14 (index11 r)
      decide (b < 2508528 ∧ b % 648 = r)) = true := by decide +kernel

lemma dimension_eleven (n : ℕ) : represents 12 11 n := by
  by_cases small : n < 2508528
  · apply reachableWith_sound 2508528 180
    rw [certificate11.1, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true small
  let r := n%648
  let b := 108+polygonalNumber 14 (index11 r)
  have entry := List.all_eq_true.mp certificate11.2 r
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change decide (b < 2508528 ∧ b%648 = r) = true at entry
  obtain ⟨hb, hr⟩ := of_decide_eq_true entry
  obtain ⟨q,hq⟩ := fill_progression b n 648 (by omega) hr
  rw [← hq]
  exact block11 q (index11 r)

/-- Every dimension from 11 onward, with ordinary nonnegative polygonal indices. -/
theorem universal_from_eleven (m : ℕ) (hm : 11 ≤ m) (n : ℕ) :
    ∃ x : Fin m → ℕ, n = ∑ i : Fin m, polygonalNumber (m+(i:ℕ)+1) (x i) := by
  by_cases hi : 12 ≤ m
  · exact universal_from_twelve m hi n
  have : m=11 := by omega
  subst m
  exact to_catalog (dimension_eleven n)

end SunPolygonal

namespace SunMiddle

open SunPolygonal
open OeisA160324 (polygonalNumber)

abbrev Three (w n : ℕ) : Prop := ∃ a b c : ℕ, a^2+2*b^2+w*c^2=n

abbrev Ternary (p w : ℕ) : Prop := ∀ n : ℕ, n%p ≠ 0 → Three w n

abbrev Witness := ℕ × ℕ × ℕ

def offsets (k p cap : ℕ) (f : ℕ → ℕ → ℕ) (table : Array Witness) : Bool :=
  (List.range (k*p)).all fun r =>
    let v := table[r]?.getD (0,0,0)
    let b := f v.1 v.2.1 + k*v.2.2
    decide (0 < v.2.2 ∧ v.2.2 < p ∧ b < cap ∧ b%(k*p)=r)

lemma from_certificate (m k p cap choices : ℕ) (hk : 0 < k*p) (f : ℕ → ℕ → ℕ)
    (table : Array Witness)
    (block : ∀ t x y : ℕ, t%p ≠ 0 → represents (m+1) m (f x y + k*t))
    (initial : reachableWith cap choices (m+1) m = 2^cap-1)
    (cover : offsets k p cap f table = true) (n : ℕ) : represents (m+1) m n := by
  by_cases small : n < cap
  · apply reachableWith_sound cap choices
    rw [initial, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true small
  let r := n%(k*p)
  let v := table[r]?.getD (0,0,0)
  let b := f v.1 v.2.1+k*v.2.2
  have entry := (List.all_eq_true.mp cover) r (List.mem_range.mpr (Nat.mod_lt _ hk))
  change decide (0 < v.2.2 ∧ v.2.2 < p ∧ b < cap ∧ b%(k*p)=r) = true at entry
  obtain ⟨hpos,hlt,hle,hr⟩ := of_decide_eq_true entry
  obtain ⟨q,hq⟩ := fill_progression b n (k*p) (by omega) hr
  have good : (v.2.2+p*q)%p ≠ 0 := by
    simpa [Nat.add_mod, Nat.mod_eq_of_lt hlt] using hpos.ne'
  have exactValue : f v.1 v.2.1+k*(v.2.2+p*q)=n := by
    dsimp [b] at hq
    simpa only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc] using hq
  rw [← exactValue]
  exact block _ _ _ good


def offset7 (x _y : ℕ) : ℕ := 3+polygonalNumber 11 x

def table7 : Array Witness := #[
  (6,0,3), (115,0,4), (26,0,4), (144,0,1), (145,0,3), (11,0,3), (66,0,1), (40,0,2), (41,0,2),
  (60,0,3), (106,0,3), (80,0,4), (81,0,4), (91,0,2), (29,0,4), (39,0,2), (22,0,1), (131,0,4),
  (42,0,2), (79,0,4), (17,0,3), (27,0,1), (82,0,4), (56,0,2), (345,0,3), (67,0,3), (5,0,4),
  (15,0,2), (97,0,2), (260,0,3), (18,0,1), (55,0,4), (38,0,2), (12,0,2), (58,0,3), (32,0,3),
  (33,0,4), (43,0,2), (242,0,2), (135,0,3), (73,0,1), (83,0,4), (21,0,4), (31,0,2), (14,0,4),
  (123,0,1), (61,0,1), (8,0,2), (9,0,1), (19,0,4), (74,0,2), (48,0,4), (49,0,3), (59,0,1),
  (114,0,4), (7,0,3), (233,0,4), (99,0,3), (37,0,2), (128,0,3), (30,0,1), (148,0,4), (50,0,2),
  (24,0,1), (25,0,3), (35,0,1), (90,0,4), (64,0,3), (209,0,1), (75,0,3), (13,0,1), (23,0,4),
  (6,0,4), (124,0,1), (53,0,3), (0,0,1), (1,0,1), (11,0,4), (66,0,2), (40,0,3), (41,0,3),
  (51,0,1), (106,0,4), (224,0,1), (225,0,3), (91,0,3), (2,0,1), (39,0,3), (22,0,2), (140,0,3),
  (42,0,3), (16,0,1), (17,0,4), (27,0,2), (109,0,4), (56,0,3), (57,0,1), (67,0,4), (122,0,2),
  (15,0,3), (97,0,3), (107,0,1), (18,0,2), (136,0,2), (38,0,3), (3,0,1), (58,0,4), (32,0,4),
  (177,0,2), (43,0,3), (98,0,1), (72,0,1), (73,0,2), (92,0,2), (138,0,3), (31,0,3), (113,0,4),
  (123,0,2), (34,0,1), (8,0,3), (9,0,2), (28,0,4), (74,0,3), (111,0,2), (49,0,4), (59,0,2),
  (141,0,1), (7,0,4), (89,0,1), (99,0,4), (10,0,1), (47,0,1), (30,0,2), (4,0,1), (50,0,3),
  (24,0,2), (25,0,4), (35,0,2), (117,0,2), (64,0,4), (65,0,1), (75,0,4), (13,0,2), (104,0,1),
  (105,0,3), (115,0,1), (26,0,1), (0,0,2), (1,0,2), (20,0,3), (66,0,3), (40,0,4), (41,0,4),
  (51,0,2), (133,0,3), (80,0,1), (81,0,1), (91,0,4), (2,0,2), (39,0,4), (22,0,3), (131,0,1),
  (42,0,4), (16,0,2), (305,0,3), (27,0,3), (82,0,1), (56,0,4), (57,0,2), (220,0,3), (5,0,1),
  (15,0,4), (97,0,4), (107,0,2), (18,0,3), (55,0,1), (38,0,4), (3,0,2), (202,0,2), (95,0,3),
  (33,0,1), (43,0,4), (98,0,2), (72,0,2), (73,0,3), (83,0,1), (21,0,1), (31,0,4), (14,0,1),
  (123,0,3), (34,0,2), (8,0,4), (9,0,3), (19,0,1), (74,0,4), (48,0,1), (193,0,4), (59,0,3),
  (114,0,1), (88,0,3), (89,0,2), (108,0,4), (10,0,2), (47,0,2), (30,0,3), (4,0,2), (50,0,4),
  (24,0,3), (169,0,1), (35,0,3), (90,0,1), (127,0,1), (65,0,2), (84,0,1), (13,0,3), (23,0,1),
  (6,0,1), (115,0,2), (26,0,2), (0,0,3), (1,0,3), (11,0,1), (66,0,4), (184,0,1), (185,0,3),
  (51,0,3), (106,0,1), (80,0,2), (81,0,2), (100,0,3), (2,0,3), (120,0,4), (22,0,4), (131,0,2),
  (69,0,4), (16,0,3), (17,0,1), (27,0,4), (82,0,2), (119,0,4), (57,0,3), (67,0,1), (5,0,2),
  (96,0,2), (385,0,3), (107,0,3), (18,0,4), (55,0,2), (137,0,2), (3,0,3), (58,0,1), (32,0,1),
  (33,0,2), (52,0,2), (98,0,3), (72,0,3), (73,0,4), (83,0,2), (21,0,2), (175,0,3), (14,0,2),
  (123,0,4), (34,0,3), (71,0,2), (9,0,4), (19,0,2), (101,0,1), (48,0,2), (49,0,1), (59,0,4),
  (114,0,2), (7,0,1), (89,0,3), (99,0,1), (10,0,3), (47,0,3), (30,0,4), (4,0,3), (77,0,2),
  (24,0,4), (25,0,1), (35,0,4), (90,0,2), (64,0,1), (65,0,3), (75,0,1), (13,0,4), (23,0,2),
  (6,0,2), (115,0,3), (26,0,3), (0,0,4), (1,0,4), (11,0,2), (93,0,3), (40,0,1), (41,0,1),
  (51,0,4), (106,0,2), (80,0,3), (81,0,3), (91,0,1), (2,0,4), (39,0,1), (265,0,3), (131,0,3),
  (42,0,1), (16,0,4), (17,0,2), (180,0,3), (82,0,3), (56,0,1), (57,0,4), (67,0,2), (5,0,3),
  (15,0,1), (97,0,1), (107,0,4), (162,0,2), (55,0,3), (38,0,1), (3,0,4), (58,0,2), (32,0,2),
  (33,0,3), (43,0,1), (98,0,4), (72,0,4), (217,0,2), (83,0,3), (21,0,3), (31,0,1), (14,0,3),
  (132,0,2), (34,0,4), (8,0,1), (153,0,4), (19,0,3), (74,0,1), (48,0,3), (49,0,2), (68,0,4),
  (114,0,3), (7,0,2), (89,0,4), (99,0,2), (10,0,4), (47,0,4), (129,0,1), (4,0,4), (50,0,1),
  (87,0,1), (25,0,2), (44,0,1), (90,0,3), (64,0,2), (65,0,4), (75,0,2), (157,0,2), (23,0,3)]

set_option maxHeartbeats 1200000 in
lemma block7 (ternary : Ternary 5 5) (t x y : ℕ) (ht : t%5 ≠ 0) :
    represents 8 7 (offset7 x y + 72*t) := by
  obtain ⟨a,b,c, form⟩ := ternary t ht
  refine ⟨[3*a+1, 4*b+1, 6*c+1, x, 3*a, 4*b, 6*c], rfl, ?_⟩
  rw [← form]
  dsimp only [value, offset7]
  nlinarith only [twice_polygon 6 (3*a+1), twice_polygon 10 (3*a), twice_polygon 7 (4*b+1), twice_polygon 11 (4*b), twice_polygon 8 (6*c+1), twice_polygon 12 (6*c)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma cert7 : reachableWith 665885 160 8 7 = 2^665885-1 ∧
    offsets 72 5 665885 offset7 table7 = true := by decide +kernel

lemma dimension7 (ternary : Ternary 5 5) (n : ℕ) : represents 8 7 n :=
  from_certificate 7 72 5 665885 160 (by decide) offset7 table7
    (block7 ternary) cert7.1 cert7.2 n


def offset8 (x y : ℕ) : ℕ := 3+polygonalNumber 10 x+polygonalNumber 15 y

def table8 : Array Witness := #[
  (0,6,1), (2,0,1), (2,1,1), (3,6,1), (5,0,1), (5,1,1), (0,2,1), (1,2,1), (8,1,1),
  (0,3,1), (1,3,1), (2,4,1), (3,3,1), (4,3,1), (5,4,1), (0,0,1), (0,1,1), (1,1,1),
  (3,0,1), (3,1,1), (4,1,1), (6,0,1), (5,3,1), (7,1,1)]

set_option maxHeartbeats 1200000 in
lemma block8 (ternary : Ternary 2 3) (t x y : ℕ) (ht : t%2 ≠ 0) :
    represents 9 8 (offset8 x y + 12*t) := by
  obtain ⟨a,b,c, form⟩ := ternary t ht
  refine ⟨[2*c+1, x, 2*b, a+1, 2*c, b+1, y, a], rfl, ?_⟩
  rw [← form]
  dsimp only [value, offset8]
  nlinarith only [twice_polygon 10 (a+1), twice_polygon 14 (a), twice_polygon 9 (2*b), twice_polygon 12 (b+1), twice_polygon 7 (2*c+1), twice_polygon 11 (2*c)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma cert8 : reachableWith 249 6 9 8 = 2^249-1 ∧
    offsets 12 2 249 offset8 table8 = true := by decide +kernel

lemma dimension8 (ternary : Ternary 2 3) (n : ℕ) : represents 9 8 n :=
  from_certificate 8 12 2 249 6 (by decide) offset8 table8
    (block8 ternary) cert8.1 cert8.2 n


def offset9 (x y : ℕ) : ℕ := 3+polygonalNumber 13 x+polygonalNumber 18 y

def table9 : Array Witness := #[
  (0,5,1), (4,0,1), (4,1,1), (0,8,1), (4,3,1), (4,4,1), (6,0,1), (6,1,1), (8,1,1),
  (6,3,1), (2,2,1), (8,4,1), (6,6,1), (2,5,1), (8,7,1), (3,0,1), (3,1,1), (8,10,1),
  (3,3,1), (4,2,1), (11,1,1), (3,6,1), (4,5,1), (11,4,1), (6,2,1), (7,0,1), (7,1,1),
  (0,0,1), (0,1,1), (1,1,1), (0,3,1), (1,3,1), (1,4,1), (3,2,1), (1,6,1), (1,7,1),
  (3,5,1), (1,9,1), (1,10,1), (3,8,1), (2,0,1), (2,1,1), (3,11,1), (2,3,1), (2,4,1),
  (0,2,1), (1,2,1), (5,1,1)]

set_option maxHeartbeats 1200000 in
lemma block9 (ternary : Ternary 2 3) (t x y : ℕ) (ht : t%2 ≠ 0) :
    represents 10 9 (offset9 x y + 24*t) := by
  obtain ⟨a,b,c, form⟩ := ternary t ht
  refine ⟨[2*c, 2*a, 2*b+1, x, a+1, 2*c, 2*b, 2*c+1, y], rfl, ?_⟩
  rw [← form]
  dsimp only [value, offset9]
  nlinarith only [twice_polygon 9 (2*a), twice_polygon 12 (a+1), twice_polygon 10 (2*b+1), twice_polygon 14 (2*b), twice_polygon 8 (2*c), twice_polygon 13 (2*c), twice_polygon 15 (2*c+1)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma cert9 : reachableWith 1074 8 10 9 = 2^1074-1 ∧
    offsets 24 2 1074 offset9 table9 = true := by decide +kernel

lemma dimension9 (ternary : Ternary 2 3) (n : ℕ) : represents 10 9 n :=
  from_certificate 9 24 2 1074 8 (by decide) offset9 table9
    (block9 ternary) cert9.1 cert9.2 n


def offset10 (x y : ℕ) : ℕ := 4+polygonalNumber 11 x+polygonalNumber 17 y

def table10 : Array Witness := #[
  (2,0,1), (2,1,1), (6,7,1), (11,3,1), (4,2,1), (4,3,1), (0,2,1), (1,2,1), (1,3,1),
  (8,0,1), (6,0,1), (5,2,1), (5,3,1), (8,4,1), (6,4,1), (6,5,1), (5,7,1), (2,2,1),
  (2,3,1), (0,0,1), (0,1,1), (1,1,1), (4,5,1), (0,4,1), (1,4,1), (5,1,1), (8,2,1),
  (6,2,1), (5,4,1), (5,5,1)]

set_option maxHeartbeats 1200000 in
lemma block10 (ternary : Ternary 2 3) (t x y : ℕ) (ht : t%2 ≠ 0) :
    represents 11 10 (offset10 x y + 15*t) := by
  obtain ⟨a,b,c, form⟩ := ternary t ht
  refine ⟨[x, c+1, 2*b, 2*c, a+1, c, y, b+1, a, c+1], rfl, ?_⟩
  rw [← form]
  dsimp only [value, offset10]
  nlinarith only [twice_polygon 13 (a+1), twice_polygon 17 (a), twice_polygon 11 (2*b), twice_polygon 16 (b+1), twice_polygon 10 (c+1), twice_polygon 12 (2*c), twice_polygon 14 (c), twice_polygon 18 (c+1)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma cert10 : reachableWith 574 6 11 10 = 2^574-1 ∧
    offsets 15 2 574 offset10 table10 = true := by decide +kernel

lemma dimension10 (ternary : Ternary 2 3) (n : ℕ) : represents 11 10 n :=
  from_certificate 10 15 2 574 6 (by decide) offset10 table10
    (block10 ternary) cert10.1 cert10.2 n


/-- Only the two indicated classical ternary results are needed for the full range. -/
theorem universal_from_seven_of_ternary (h5 : Ternary 5 5) (h3 : Ternary 2 3) (m : ℕ)
    (hm : 7 ≤ m) (n : ℕ) :
    ∃ x : Fin m → ℕ, n = ∑ i : Fin m, polygonalNumber (m+(i:ℕ)+1) (x i) := by
  by_cases hi : 11 ≤ m
  · exact SunPolygonal.universal_from_eleven m hi n
  apply to_catalog
  interval_cases m
  · exact dimension7 h5 n
  · exact dimension8 h3 n
  · exact dimension9 h3 n
  · exact dimension10 h3 n

end SunMiddle

#print axioms SunPolygonal.universal_from_eleven
#print axioms SunMiddle.universal_from_seven_of_ternary
