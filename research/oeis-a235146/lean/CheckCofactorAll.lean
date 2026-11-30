import Mathlib

namespace OMA.R_Erdos406_erdos_406_R1
def H2 : Prop := {m : ℕ | (6 < ((Nat.digits 3 m).filter (fun d => d != 0)).length ∧ ∀ j : ℕ, 2*m+1 ≠ 3^j) ∧
  Nat.digits 3 (4^m) ⊆ [0,1]}.Finite
end OMA.R_Erdos406_erdos_406_R1

/-! At the exact ternary valuation of 2m+1, the low output digits are ones.
The following equally long block is an affine function of its odd cofactor.
Only the higher tail of 4^m remains in the finiteness question. -/
namespace OMA.R_Erdos406_erdos_406_R1_H2_R1

def H1 : Prop := ∀ j k m : ℕ, 2*m+1 = 3^j*(2*k+1) →
  let b : ℕ := 2^(3^j-1) / 3^(j+1)
  (∀ i : ℕ, i < j+1 → 4^m / 3^i % 3 = 1) ∧
  (4^m / 3^(j+1)) % 3^(j+1) = (b+(2*b+1)*k) % 3^(j+1)

def H2 : Prop := {m : ℕ |
  (6 < ((Nat.digits 3 m).filter (fun d => d != 0)).length ∧ ∀ l : ℕ, 2*m+1 ≠ 3^l) ∧
  ∃ j k : ℕ, 2*m+1 = 3^j*(2*k+1) ∧ (2*k+1)%3 ≠ 0 ∧
    let b : ℕ := 2^(3^j-1) / 3^(j+1)
    (∀ i : ℕ, i < j+1 → (b+(2*b+1)*k) / 3^i % 3 ≠ 2) ∧
    ∀ i : ℕ, 4^m / 3^(2*(j+1)+i) % 3 ≠ 2}.Finite

lemma digit_ne_two {n : ℕ} (good : Nat.digits 3 n ⊆ [0,1]) (i : ℕ) :
    n / 3^i % 3 ≠ 2 := by
  intro h
  rw [← Nat.getD_digits n i (by decide : 2 ≤ 3)] at h
  have bad : 2 ∈ Nat.digits 3 n := by
    by_cases hi : i < (Nat.digits 3 n).length
    · rw [← h]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    · simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none_iff.mpr (by omega : (Nat.digits 3 n).length ≤ i)] at h
  simpa using good bad

lemma cofactor (m : ℕ) : ∃ j k : ℕ, 2*m+1=3^j*(2*k+1) ∧ (2*k+1)%3≠0 := by
  have extract (t : ℕ) (ht : t≠0) : ∃ j u : ℕ, t=3^j*u ∧ u%3≠0 := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases h : t%3=0
      · have hp : 0<t/3 := by omega
        obtain ⟨j,u,eqn,hu⟩ := ih (t/3) (Nat.div_lt_self (by omega) (by decide)) hp.ne'
        refine ⟨j+1,u,?_,hu⟩
        rw [pow_succ', Nat.mul_assoc, ← eqn]
        omega
      · exact ⟨0,t,by simp,h⟩
  obtain ⟨j,u,e,hu⟩ := extract (2*m+1) (by omega)
  have hp (v : ℕ) : 3^v%2=1 := by
    induction v with
    | zero => rfl
    | succ v ih => rw [pow_succ, Nat.mul_mod, ih]
  have hpar : u%2=1 := calc
    u%2 = (3^j*u)%2 := by rw [Nat.mul_mod, hp]; simp
    _ = (2*m+1)%2 := congrArg (fun n : ℕ => n%2) e.symm
    _ = 1 := by omega
  have eu : 2*(u/2)+1=u := by omega
  exact ⟨j,u/2,by simpa only [eu] using e,by simpa only [eu] using hu⟩

lemma congr_digit {a b i L : ℕ} (hi : i < L) (h : a%3^L=b%3^L) :
    a / 3^i % 3 = b / 3^i % 3 := by
  have eq : a ≡ b [MOD 3^L] := h
  have smaller : a ≡ b [MOD 3^(i+1)] := eq.of_dvd (pow_dvd_pow 3 (by omega))
  rw [← Nat.mod_mul_right_div_self a, ← Nat.mod_mul_right_div_self b]
  change a % (3^i*3) = b % (3^i*3) at smaller
  rw [smaller]

lemma window_iff {n j a : ℕ} (initial : ∀ i : ℕ, i < j+1 → n / 3^i % 3=1)
    (window : (n/3^(j+1))%3^(j+1)=a%3^(j+1)) :
    (∀ t : ℕ, n / 3^t % 3 ≠ 2) ↔
    (∀ i : ℕ, i < j+1 → a / 3^i % 3 ≠ 2) ∧
    ∀ i : ℕ, n / 3^(2*(j+1)+i) % 3 ≠ 2 := by
  have mid (i : ℕ) (hi : i < j+1) : n / 3^(j+1+i) % 3 = a / 3^i % 3 := by
    have e := congr_digit hi window
    rwa [Nat.div_div_eq_div_mul, ← pow_add] at e
  constructor
  · intro all
    refine ⟨?_,fun i => all _⟩
    intro i hi
    rw [← mid i hi]
    exact all _
  · rintro ⟨middle,tail⟩ i
    by_cases lo : i < j+1
    · rw [initial _ lo]
      decide
    by_cases ins : i < 2*(j+1)
    · have hi : i-(j+1) < j+1 := by omega
      have h := middle (i-(j+1)) hi
      rwa [← mid _ hi, show j+1+(i-(j+1))=i by omega] at h
    · have h := tail (i-2*(j+1))
      rwa [show 2*(j+1)+(i-2*(j+1))=i by omega] at h

theorem main : H1 → H2 → OMA.R_Erdos406_erdos_406_R1.H2 := by
  intro windows remaining
  apply remaining.subset
  intro m hm
  obtain ⟨dense,good⟩ := hm
  obtain ⟨j,k,hmk,hu⟩ := cofactor m
  obtain ⟨initial,window⟩ := windows j k m hmk
  exact ⟨dense,j,k,hmk,hu,(window_iff initial window).mp (digit_ne_two good)⟩

end OMA.R_Erdos406_erdos_406_R1_H2_R1


namespace Cofactor406

/-- Normalized odd power of two. Cubing gives the recurrence. -/
def unit : ℕ → ℤ
  | 0 => 1
  | j+1 => let a := (3:ℤ)^j; let u := unit j
           u + 3^(j+1)*u^2*(a*u-1)

lemma expand (j : ℕ) : (2:ℤ)^(3^j)+1 = (3:ℤ)^(j+1)*unit j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have value : (2:ℤ)^(3^j) = 3*(3:ℤ)^j*unit j-1 := by
      rw [pow_succ'] at ih
      linarith
    rw [show (3:ℕ)^(j+1) = 3^j*3 by rw [pow_succ], pow_mul, value]
    simp only [unit, pow_succ]
    ring

/-- The normalized residue of an odd power follows its odd cofactor. -/
lemma odd_lift {x p u N : ℤ} (hx : x+1=p*u) (hp : p ≡ 0 [ZMOD N]) (k : ℕ) :
    ∃ w : ℤ, x^(2*k+1)+1=p*w ∧ w ≡ (2*(k:ℤ)+1)*u [ZMOD N] := by
  have h0 : x+1 ≡ 0 [ZMOD N] := by
    rw [hx]
    simpa only [zero_mul] using hp.mul (Int.ModEq.refl u)
  have hxmod : x ≡ -1 [ZMOD N] := by simpa using h0.sub_right 1
  have hx2 : x^2 ≡ (1:ℤ) [ZMOD N] := by simpa using hxmod.pow 2
  have hxsub : 1-x ≡ (2:ℤ) [ZMOD N] := by
    simpa using (Int.ModEq.refl (1:ℤ)).sub hxmod
  induction k with
  | zero => exact ⟨u, by simpa using hx, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw, hwmod⟩ := ih
    refine ⟨x^2*w+(1-x)*u, ?_, ?_⟩
    · rw [show 2*(k+1)+1=(2*k+1)+2 by omega, pow_add]
      linear_combination x^2*hw + (1-x)*hx
    · convert (hx2.mul hwmod).add (hxsub.mul (Int.ModEq.refl u)) using 1 <;> push_cast <;> ring

lemma normalized_quotient {y p : ℕ} {w : ℤ} (hp : 0 < p)
    (h : 2*(y:ℤ)+1=(p:ℤ)*w) : w=2*((y/p:ℕ):ℤ)+1 := by
  have hpz : 0 < (p:ℤ) := by exact_mod_cast hp
  have divmod : ((y%p:ℕ):ℤ)+(p:ℤ)*((y/p:ℕ):ℤ)=(y:ℤ) := by exact_mod_cast Nat.mod_add_div y p
  have remainder : ((y%p:ℕ):ℤ)<(p:ℤ) := by exact_mod_cast Nat.mod_lt y hp
  have prod : (p:ℤ)*(w-2*((y/p:ℕ):ℤ))=2*((y%p:ℕ):ℤ)+1 := by linarith
  have lower : 0 < (p:ℤ)*(w-2*((y/p:ℕ):ℤ)) := by rw [prod]; positivity
  have upper : (p:ℤ)*(w-2*((y/p:ℕ):ℤ)) < p*2 := by rw [prod]; omega
  have lo := (mul_pos_iff_of_pos_left hpz).mp lower
  have hi : w-2*((y/p:ℕ):ℤ) < 2 := by
    by_contra! hh
    exact (not_le_of_gt upper) (mul_le_mul_of_nonneg_left hh hpz.le)
  omega

lemma cancel_two {a b N t : ℤ} (hN : N=2*t+1)
    (h : 2*a+1 ≡ 2*b+1 [ZMOD N]) : a ≡ b [ZMOD N] := by
  obtain ⟨d,hd⟩ := Int.modEq_iff_dvd.mp h
  apply Int.modEq_iff_dvd.mpr
  refine ⟨(t+1)*d-(b-a), ?_⟩
  calc
    b-a = (t+1)*((2*b+1)-(2*a+1)) - (2*t+1)*(b-a) := by ring
    _ = N*((t+1)*d-(b-a)) := by rw [hd, ← hN]; ring

lemma base_quotient (j : ℕ) :
    unit j = 2*((2^(3^j-1) / 3^(j+1) : ℕ):ℤ)+1 := by
  have hp : 0 < (3:ℕ)^(j+1) := by positivity
  have pos : 0 < (3:ℕ)^j := by positivity
  have e : 3^j-1+1=3^j := by omega
  have hval : (2:ℤ)^(3^j) = 2*((2^(3^j-1):ℕ):ℤ) := by
    calc
      (2:ℤ)^(3^j) = 2^(3^j-1+1) := by rw [e]
      _ = 2*((2^(3^j-1):ℕ):ℤ) := by push_cast; rw [pow_succ]; ring
  apply normalized_quotient hp
  simpa only [Nat.cast_pow, Nat.cast_ofNat, hval] using expand j

lemma low_digit {y i : ℕ} {z : ℤ} (h : 2*(y:ℤ)+1=(3:ℤ)^(i+1)*z) :
    y / 3^i % 3 = 1 := by
  have hp : 0 < (3:ℕ)^i := by positivity
  have three : 3*z = 2*((y/3^i:ℕ):ℤ)+1 := normalized_quotient hp (by
    simp only [Nat.cast_pow, Nat.cast_ofNat, pow_succ] at h ⊢
    linear_combination h)
  omega

end Cofactor406

open Cofactor406

theorem OMA.solution : OMA.R_Erdos406_erdos_406_R1_H2_R1.H1 := by
  intro j k m hmk
  let p : ℕ := 3^(j+1)
  let y : ℕ := 4^m
  let b : ℕ := 2^(3^j-1)/p
  have hp : 0 < p := by dsimp [p]; positivity
  have zero : (3:ℤ)^(j+1) ≡ 0 [ZMOD (3:ℤ)^(j+1)] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
  obtain ⟨w, hw, hwr⟩ := odd_lift (expand j) zero k
  have power : ((2:ℤ)^(3^j))^(2*k+1) = 2*(y:ℤ) := by
    rw [← pow_mul, ← hmk, pow_succ, pow_mul]
    dsimp only [y]
    push_cast
    ring
  have hwval : 2*(y:ℤ)+1=(3:ℤ)^(j+1)*w := by rw [← power]; exact hw
  have wq : w=2*((y/p:ℕ):ℤ)+1 := normalized_quotient hp (by
    simpa only [p, Nat.cast_pow, Nat.cast_ofNat] using hwval)
  have ub : unit j=2*(b:ℤ)+1 := base_quotient j
  constructor
  · intro i hi
    have hd : (3:ℤ)^(i+1) ∣ (3:ℤ)^(j+1) := pow_dvd_pow _ (by omega)
    obtain ⟨t,ht⟩ := hd
    apply low_digit (z:=t*w)
    rw [hwval, ht, mul_assoc]
  · have congr : 2*((y/p:ℕ):ℤ)+1 ≡ 2*((b:ℤ)+(2*(b:ℤ)+1)*(k:ℤ))+1
        [ZMOD (3:ℤ)^(j+1)] := calc
      2*((y/p:ℕ):ℤ)+1 = w := wq.symm
      _ ≡ (2*(k:ℤ)+1)*unit j [ZMOD (3:ℤ)^(j+1)] := hwr
      _ = 2*((b:ℤ)+(2*(b:ℤ)+1)*(k:ℤ))+1 := by rw [ub]; ring
    have hOdd : Odd ((3:ℤ)^(j+1)) := (show Odd (3:ℤ) from ⟨1,by norm_num⟩).pow
    obtain ⟨t,ht⟩ := hOdd
    have c := cancel_two ht congr
    have lifted : ((y/p:ℕ):ℤ) ≡ ((b+(2*b+1)*k:ℕ):ℤ) [ZMOD (p:ℤ)] := by
      simpa only [p, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_one] using c
    exact Int.natCast_modEq_iff.mp lifted


#print axioms OMA.R_Erdos406_erdos_406_R1_H2_R1.main
#print axioms OMA.solution
