import OMAReductions.R_oeis_a229609_R1
import Mathlib

/-! Fourteen prime iterations suffice for the strict upper bound in all four
rows of Kimberling's A229609. Each proposed upper step is checked by ruling
out the short interval of composite numbers above it. -/

namespace PrimeRowUpper

open OMA.S_oeis_a229609 OMA.R_oeis_a229609_R1

private theorem step_mono : Monotone step := by
  intro p q hpq
  exact Nat.findGreatest_mono_right Nat.Prime (by omega : 3*p-1 ≤ 3*q-1)

private theorem avoid {p q : ℕ} (j : ℕ) (h₀ : p ≤ step p)
    (h₁ : ∀ k : Fin j, step^[k.val] p ≠ q) (h₂ : q < step^[j] p) :
    ∀ k : ℕ, q ≠ step^[k] p := by
  have mono : Monotone (fun k : ℕ => step^[k] p) := by
    apply monotone_nat_of_le_succ
    intro k
    exact (step_mono.iterate k) h₀
  intro k
  by_cases h : k < j
  · exact (h₁ ⟨k,h⟩).symm
  · exact ne_of_lt (lt_of_lt_of_le h₂ (mono (Nat.le_of_not_lt h)))

private noncomputable def newStart (l : List ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ ∀ s ∈ l, ∀ k : ℕ, p ≠ step^[k] s}

private theorem newStart_eq {l : List ℕ} {a : ℕ} (ha : a.Prime)
    (fresh : ∀ s ∈ l, ∀ k : ℕ, a ≠ step^[k] s)
    (old : ∀ p : ℕ, p.Prime → p < a → ∃ s ∈ l, ∃ k : ℕ, p = step^[k] s) :
    newStart l = a := by
  have ha' : a ∈ {p : ℕ | p.Prime ∧ ∀ s ∈ l, ∀ k : ℕ, p ≠ step^[k] s} := ⟨ha, fresh⟩
  apply le_antisymm (csInf_le' ha')
  apply le_csInf ⟨a, ha'⟩
  intro p hp
  by_contra! h
  obtain ⟨s,hs,k,hk⟩ := old p hp.1 h
  exact hp.2 s hs k hk

private theorem first : newStart [] = 2 := by
  apply newStart_eq Nat.prime_two (by simp)
  intro p hp hl
  have := hp.two_le
  omega

private theorem second : newStart [2] = 3 := by
  apply newStart_eq Nat.prime_three
  · intro s hs
    have he : s = 2 := by simpa using hs
    subst s
    exact avoid 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro p hp hl
    have h : p = 2 := by have := hp.two_le; omega
    exact ⟨2, by simp, 0, h⟩

private theorem third : newStart [2,3] = 11 := by
  apply newStart_eq (by decide : Nat.Prime 11)
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact avoid 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact avoid 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro p hp hl
    have choices : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by interval_cases p <;> norm_num at *
    rcases choices with rfl | rfl | rfl | rfl
    · exact ⟨2, by simp, 0, rfl⟩
    · exact ⟨3, by simp, 0, rfl⟩
    · exact ⟨2, by simp, 1, by decide +kernel⟩
    · exact ⟨3, by simp, 1, by decide +kernel⟩

private theorem fourth : newStart [2,3,11] = 17 := by
  apply newStart_eq (by decide : Nat.Prime 17)
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact avoid 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact avoid 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact avoid 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro p hp hl
    have choices : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 := by
      interval_cases p <;> norm_num at *
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, by simp, 0, rfl⟩
    · exact ⟨3, by simp, 0, rfl⟩
    · exact ⟨2, by simp, 1, by decide +kernel⟩
    · exact ⟨3, by simp, 1, by decide +kernel⟩
    · exact ⟨11, by simp, 0, rfl⟩
    · exact ⟨2, by simp, 2, by decide +kernel⟩

private theorem starts_succ (r : ℕ) : starts (r+1) = starts r ++ [newStart (starts r)] := rfl

private theorem starts_one : starts 1 = [2] := by
  rw [starts_succ 0, show starts 0 = [] from rfl, first] <;> rfl
private theorem starts_two : starts 2 = [2,3] := by
  rw [starts_succ 1, starts_one, second] <;> rfl
private theorem starts_three : starts 3 = [2,3,11] := by
  rw [starts_succ 2, starts_two, third] <;> rfl
private theorem starts_four : starts 4 = [2,3,11,17] := by
  rw [starts_succ 3, starts_three, fourth] <;> rfl

private theorem start0 : start 0 = 2 := by unfold start; rw [starts_one] <;> rfl
private theorem start1 : start 1 = 3 := by unfold start; rw [starts_two] <;> rfl
private theorem start2 : start 2 = 11 := by unfold start; rw [starts_three] <;> rfl
private theorem start3 : start 3 = 17 := by unfold start; rw [starts_four] <;> rfl

private def factorsOK : ℕ → List ℕ → Bool
  | _, [] => true
  | k, d::ds => decide (1 < d ∧ d < k ∧ k % d = 0) && factorsOK (k+1) ds

private theorem split_composite {k i : ℕ} {ds : List ℕ}
    (ok : factorsOK k ds = true) (hi : i < ds.length) : ¬ (k+i).Prime := by
  induction ds generalizing k i with
  | nil => simp at hi
  | cons d ds ih =>
    obtain ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hd, hlt, hmod⟩ := of_decide_eq_true hhead
    cases i with
    | zero =>
      change ¬ k.Prime
      intro hp
      have hdiv : d ∣ k := Nat.dvd_of_mod_eq_zero hmod
      rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> omega
    | succ i =>
      have hi' : i < ds.length := by simpa using hi
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        ih htail hi'

private def gapOK (p q : ℕ) (ds : List ℕ) : Bool :=
  decide (3*p-1 ≤ q+ds.length) && factorsOK (q+1) ds

private theorem step_le {p q : ℕ} {ds : List ℕ} (hc : gapOK p q ds = true) : step p ≤ q := by
  obtain ⟨hr, hf⟩ := Bool.and_eq_true_iff.mp hc
  have hr' : 3*p-1 ≤ q+ds.length := of_decide_eq_true hr
  by_contra! h
  have hmax : step p ≤ 3*p-1 := Nat.findGreatest_le _
  have hprime : (step p).Prime := Nat.findGreatest_of_ne_zero (P := Nat.Prime)
    (n := 3*p-1) rfl (by omega : step p ≠ 0)
  have hoff : step p-(q+1) < ds.length := by omega
  have heq : q+1+(step p-(q+1)) = step p := by omega
  exact (split_composite hf hoff) (by rwa [heq])

private def valid : ℕ → List (ℕ × List ℕ) → Bool
  | _, [] => true
  | p, (q,ds)::xs => gapOK p q ds && valid q xs

private def terminal : ℕ → List (ℕ × List ℕ) → ℕ
  | p, [] => p
  | _, (q,_)::xs => terminal q xs

private theorem bound_orbit {a p : ℕ} (hap : a ≤ p) (xs : List (ℕ × List ℕ)) (hv : valid p xs = true) :
    step^[xs.length] a ≤ terminal p xs := by
  induction xs generalizing a p with
  | nil => exact hap
  | cons x xs ih =>
    obtain ⟨q,ds⟩ := x
    obtain ⟨h, ht⟩ := Bool.and_eq_true_iff.mp hv
    exact ih ((step_mono hap).trans (step_le h)) ht

private def table0 : List (ℕ × List ℕ) := [
  (5, []),
  (13, [2]),
  (37, [2]),
  (109, [2]),
  (317, [2,11,2,3,2,17,2,5,2]),
  (947, [2,13,2]),
  (2837, [2,17,2]),
  (8501, [2,11,2,3,2,47,2,67,2]),
  (25471, [2,3,2,5,2,73,2,3,2,83,2,17,2,3,2,7,2,71,2,3,2,13,2,5,2,3,2,43,2,7,2]),
  (76403, [2,5,2,3,2,109,2,43,2]),
  (229199, [2,7,2,3,2,5,2,11,2]),
  (687593, [2,5,2]),
  (2062759, [2,3,2,17,2,5,2,3,2,79,2,31,2,3,2,5,2,337,2]),
  (6188263, [2,3,2,61,2,599,2,3,2,7,2,5,2])
]

private def table1 : List (ℕ × List ℕ) := [
  (7, [2]),
  (19, [2]),
  (53, [2,5,2]),
  (157, [2]),
  (467, [2,7,2]),
  (1399, [2]),
  (4177, [2,3,2,37,2,47,2,3,2,53,2,59,2,3,2,7,2,5,2]),
  (12527, [2,11,2]),
  (37579, [2]),
  (112691, [2,7,2,3,2,13,2,251,2,3,2,43,2,5,2,3,2,41,2,269,2,3,2,5,2,11,2,3,2,7,2,13,2,3,2,17,2,139,2,3,2,79,2,5,2]),
  (338033, [2,5,2,3,2,13,2,11,2,3,2,5,2,101,2,3,2,7,2,29,2,3,2,311,2,83,2,3,2,11,2,5,2,3,2,37,2,47,2]),
  (1014089, [2,13,2,3,2,5,2,7,2]),
  (3042257, [2,11,2,3,2,7,2,5,2]),
  (9126757, [2,3,2,7,2,83,2,3,2,13,2,59,2])
]

private def table2 : List (ℕ × List ℕ) := [
  (31, [2]),
  (89, [2,7,2]),
  (263, [2,5,2]),
  (787, [2]),
  (2357, [2,7,2]),
  (7069, [2]),
  (21193, [2,3,2,11,2,17,2,3,2,7,2,5,2]),
  (63577, [2]),
  (190717, [2,3,2,269,2,13,2,3,2,89,2,7,2]),
  (572137, [2,3,2,29,2,11,2,3,2,19,2,727,2]),
  (1716401, [2,13,2,3,2,7,2,311,2]),
  (5149189, [2,3,2,7,2,5,2,3,2,11,2,73,2]),
  (15447547, [2,3,2,7,2,11,2,3,2,59,2,23,2,3,2,2687,2,5,2]),
  (46342633, [2,3,2,11,2,7,2])
]

private def table3 : List (ℕ × List ℕ) := [
  (47, [2,7,2]),
  (139, [2]),
  (409, [2,3,2,7,2,5,2]),
  (1223, [2,5,2]),
  (3659, [2,7,2,3,2,5,2,19,2]),
  (10973, [2,5,2]),
  (32917, [2]),
  (98737, [2,3,2,293,2,19,2,3,2,11,2,7,2]),
  (296201, [2,271,2,3,2,67,2,139,2]),
  (888557, [2,7,2,3,2,13,2,5,2,3,2,11,2,449,2,3,2,5,2,523,2,3,2,103,2,683,2,3,2,7,2,13,2,3,2,41,2,5,2,3,2,59,2,7,2]),
  (2665669, [2]),
  (7996997, [2,1109,2,3,2,7,2,5,2]),
  (23990969, [2,71,2,3,2,5,2,19,2,3,2,7,2,139,2,3,2,373,2,11,2]),
  (71972891, [2,19,2,3,2,421,2,4751,2,3,2,101,2,5,2])
]

private theorem tableOK0 : valid 2 table0 = true := by decide +kernel

private theorem tableOK1 : valid 3 table1 = true := by decide +kernel

private theorem tableOK2 : valid 11 table2 = true := by decide +kernel

private theorem tableOK3 : valid 17 table3 = true := by decide +kernel

theorem upper_bounds : H2 := by
  intro i
  have certify (r p : ℕ) (xs : List (ℕ × List ℕ)) (hs : start r = p) (hv : valid p xs = true)
      (hu : (terminal p xs : ℝ) < (![0.431271, 0.636060, 3.229698, 5.015915] : Fin 4 → ℝ) i
        * 3^(xs.length+1)) :
      ∃ k : ℕ, (T r k : ℝ) / 3^(k+1) <
        (![0.431271, 0.636060, 3.229698, 5.015915] : Fin 4 → ℝ) i := by
    refine ⟨xs.length, (div_lt_iff₀ (by positivity)).2 ?_⟩
    have hn : T r xs.length ≤ terminal p xs := by
      unfold T
      rw [hs]
      exact bound_orbit (le_refl _) xs hv
    exact (show (T r xs.length : ℝ) ≤ terminal p xs by exact_mod_cast hn).trans_lt hu
  fin_cases i
  · apply certify 0 2 table0 start0 tableOK0
    norm_num [terminal, table0]
  · apply certify 1 3 table1 start1 tableOK1
    norm_num [terminal, table1]
  · apply certify 2 11 table2 start2 tableOK2
    norm_num [terminal, table2]
  · apply certify 3 17 table3 start3 tableOK3
    norm_num [terminal, table3]

end PrimeRowUpper

theorem OMA.solution : OMA.R_oeis_a229609_R1.H2 := PrimeRowUpper.upper_bounds
