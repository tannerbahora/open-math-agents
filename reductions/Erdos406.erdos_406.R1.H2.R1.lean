import OMAReductions.R_Erdos406_erdos_406_R1
import Mathlib

/- At the exact ternary valuation of 2m+1, the low output digits are ones.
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
    | ind t ih =>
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
    | succ v ih => rw [pow_succ, Nat.mul_mod, ih]; decide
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
