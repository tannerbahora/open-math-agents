import Mathlib

namespace Fixed335431TwoZeros

/-- t one bits, with two missing positions b and c+1. -/
def twoWord (t b c : ℕ) := 2^(t+2)-2^(c+1)-2^b-1

theorem word_sum {t b c : ℕ} (hb : b≤c) (hc : c<t) :
    twoWord t b c + 2^(c+1) + 2^b + 1 = 2^(t+2) := by
  have x := Nat.pow_le_pow_right (by decide : 0<2) hb
  have y := Nat.pow_le_pow_right (by decide : 0<2) (show c+1≤t by omega)
  have z := pow_pos (by decide : 0<(2:ℕ)) t
  rw [pow_succ (2:ℕ) c] at y ⊢
  unfold twoWord
  rw [pow_succ (2:ℕ) c,pow_succ (2:ℕ) (t+1),pow_succ (2:ℕ) t]
  omega

private theorem reduce_pow (k s : ℕ) :
    2^s ≡ 2^(s%k) [MOD 2^k-1] := by
  have pos := pow_pos (by decide : 0<(2:ℕ)) k
  have he : 2^k = (2^k-1)+1 := by omega
  have step : 2^k ≡ 1 [MOD 2^k-1] := by
    change 2^k % (2^k-1) = 1 % (2^k-1)
    calc
      _ = ((2^k-1)+1) % (2^k-1) := congrArg (· % (2^k-1)) he
      _ = _ := by simp
  have prod := (step.pow (s/k)).mul_left (2^(s%k))
  simpa only [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] using prod

private theorem residue_bound {l : ℕ} (hl : 4≤l) {s : ℕ} (hs : s<l) :
    2^s+3 < 2^l-1 := by
  have top := Nat.pow_le_pow_right (by decide : 0<2) (show s≤l-1 by omega)
  have half := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤l-1 by omega)
  have eq : (2:ℕ)^l = 2^(l-1)*2 := by rw [←pow_succ,show l-1+1=l by omega]
  norm_num at half
  omega

private theorem equal_residues {M x y : ℕ} (hx : x<M) (hy : y<M)
    (cong : x ≡ y [MOD M]) : x=y := by
  change x%M=y%M at cong
  simpa only [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] using cong

/-- A large Mersenne divisor at the lower zero forces its exponent to divide t+1. -/
theorem lower_index_divides {t b c : ℕ} (hb : 3≤b) (hbc : b≤c) (hc : c<t)
    (hd : 2^(b+1)-1 ∣ twoWord t b c) : b+1 ∣ t+1 := by
  let l := b+1
  let M := 2^l-1
  have hl : 4≤l := by dsimp [l]; omega
  have divide : M ∣ twoWord t b c := hd
  have identity : 2^(t+3) = (2*twoWord t b c+M) + (2^(c+2)+3) := by
    have h := word_sum hbc hc
    dsimp only [M,l]
    rw [pow_succ (2:ℕ) (t+2),pow_succ (2:ℕ) (c+1),pow_succ (2:ℕ) b]
    have pos := pow_pos (by decide : 0<(2:ℕ)) b
    omega
  have cong : 2^(t+3) ≡ 2^(c+2)+3 [MOD M] := by
    change 2^(t+3)%M=(2^(c+2)+3)%M
    rw [identity,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_add (dvd_mul_of_dvd_right divide 2) (dvd_refl M))]
    simp
  have small := (reduce_pow l (t+3)).symm.trans (cong.trans ((reduce_pow l (c+2)).add_right 3))
  have left := residue_bound hl (Nat.mod_lt (t+3) (by omega))
  have right := residue_bound hl (Nat.mod_lt (c+2) (by omega))
  have eq := equal_residues (by omega : 2^((t+3)%l) < 2^l-1) right small
  have zero : (c+2)%l=0 := by
    cases hr : (c+2)%l with
    | zero => rfl
    | succ r =>
      rw [hr,pow_succ] at eq
      cases hs : (t+3)%l with
      | zero => simp [hs] at eq
      | succ s => rw [hs,pow_succ] at eq; omega
  have se : (t+3)%l = 2 := Nat.pow_right_injective (by decide : 2≤2)
    (by simpa [zero] using eq : (2:ℕ)^((t+3)%l)=2^2)
  refine ⟨(t+3)/l,?_⟩
  have := Nat.mod_add_div (t+3) l
  change t+1=l*((t+3)/l)
  omega

/-- At the higher zero, divisibility forces the first zero to be next to the units bit. -/
theorem higher_index_divides {t b c : ℕ} (hb : 1≤b) (hbc : b≤c) (hc : c<t)
    (hl : 4≤c+1) (hd : 2^(c+1)-1 ∣ twoWord t b c) : b=1 ∧ c+1∣t := by
  let l := c+1
  let M := 2^l-1
  have divide : M ∣ twoWord t b c := hd
  have identity : 2^(t+2) = (twoWord t b c+M)+(2^b+2) := by
    have h := word_sum hbc hc
    dsimp only [M,l]
    have pos := pow_pos (by decide : 0<(2:ℕ)) (c+1)
    omega
  have cong : 2^(t+2) ≡ 2^b+2 [MOD M] := by
    change 2^(t+2)%M=(2^b+2)%M
    rw [identity,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_add divide (dvd_refl M))]
    simp
  have small := (reduce_pow l (t+2)).symm.trans cong
  have left := residue_bound hl (Nat.mod_lt (t+2) (by omega : 0<l))
  have right := residue_bound hl (show b<l by dsimp [l]; omega)
  have eq := equal_residues (by omega : 2^((t+2)%l)<2^l-1)
    (by omega : 2^b+2<2^l-1) small
  have b_one : b=1 := by
    by_contra hne
    obtain ⟨j,rfl⟩ : ∃ j, b=j+2 := ⟨b-2,by omega⟩
    have pos := pow_pos (by decide : 0<(2:ℕ)) j
    rw [pow_succ (2:ℕ) (j+1),pow_succ (2:ℕ) j] at eq
    cases hs : (t+2)%l with
    | zero => simp [hs] at eq
    | succ s =>
      cases s with
      | zero => rw [hs] at eq; norm_num at eq; omega
      | succ s => rw [hs,pow_succ,pow_succ] at eq; omega
  have se : (t+2)%l = 2 := Nat.pow_right_injective (by decide : 2≤2)
    (by simpa [b_one] using eq : (2:ℕ)^((t+2)%l)=2^2)
  refine ⟨b_one,(t+2)/l,?_⟩
  have := Nat.mod_add_div (t+2) l
  change t=l*((t+2)/l)
  omega

end Fixed335431TwoZeros
