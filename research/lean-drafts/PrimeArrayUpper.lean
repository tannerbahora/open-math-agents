import Mathlib

/-!
# OEIS A229609: prime array where each prime p is followed by the greatest prime < 3p

Source: https://oeis.org/A229609
Credit: Sudharsan Rajendiran

A229609 is the square array in which each row starts with the least prime not in a previous row,
and each prime `p` in a row is followed by the greatest prime `< 3p`. Clark Kimberling conjectured
that for each row `r(k)` the limit of `r(k)/3^k` exists, and that for rows 1 to 4 the limits are
`0.431270...`, `0.636059...`, `3.229697...`, `5.015914...`. We state the existence of the limit
for every row, and for rows 1 to 4 that the limit lies in the interval given by the truncated
decimals (e.g. `0.431270 ≤ c < 0.431271`). The entry also conjectures that row 1 is A126031 (true
by definition) and that column 1 is A164952 (whose name, read literally, does not match its data
for the primes 5 and 7); these are not included.

Conventions: rows and positions are indexed from `0` here: `T r k` is the `(k+1)`-th term of row
`r+1`, so the OEIS quantity `r(k)/3^k` (with `k ≥ 1`) is `T r (k-1) / 3^k`, i.e. we take the limit
of `T r k / 3^(k+1)`. The starts of the rows are built by structural recursion as a list.
-/

namespace OMA.S_oeis_a229609

/-- The greatest prime `< 3p` (the greatest prime `≤ 3p - 1`). -/
def step (p : ℕ) : ℕ :=
  Nat.findGreatest Nat.Prime (3 * p - 1)

/-- The list of the starts of the first `r` rows: each start is the least prime not occurring in
any previous row (a previous row with start `s` is `s, step s, step (step s), ...`). -/
noncomputable def starts : ℕ → List ℕ
  | 0 => []
  | r + 1 =>
    starts r ++ [sInf {p : ℕ | p.Prime ∧ ∀ s ∈ starts r, ∀ k : ℕ, p ≠ step^[k] s}]

/-- The start of row `r` (0-indexed). -/
noncomputable def start (r : ℕ) : ℕ :=
  (starts (r + 1)).getD r 0

/-- The array entry: term `k` (0-indexed) of row `r` (0-indexed). -/
noncomputable def T (r k : ℕ) : ℕ :=
  step^[k] (start r)

/-- `c` is the limit of `r(k)/3^k` for the row with 0-based index `r`. -/
def RowLimit (r : ℕ) (c : ℝ) : Prop :=
  Filter.Tendsto (fun k : ℕ => (T r k : ℝ) / 3 ^ (k + 1)) Filter.atTop (nhds c)

theorem main :
    (∀ r : ℕ, ∃ c : ℝ, RowLimit r c) ∧
    (∃ c : ℝ, RowLimit 0 c ∧ (0.431270 : ℝ) ≤ c ∧ c < 0.431271) ∧
    (∃ c : ℝ, RowLimit 1 c ∧ (0.636059 : ℝ) ≤ c ∧ c < 0.636060) ∧
    (∃ c : ℝ, RowLimit 2 c ∧ (3.229697 : ℝ) ≤ c ∧ c < 3.229698) ∧
    (∃ c : ℝ, RowLimit 3 c ∧ (5.015914 : ℝ) ≤ c ∧ c < 5.015915) := by
  sorry

end OMA.S_oeis_a229609


/-! A real monotone convergence argument proves existence for every row. For
the four decimal intervals the lower endpoints require control at every
iteration, whereas one finite value below each upper endpoint is sufficient.
The prime iteration and proposed intervals are from Clark Kimberling's
OEIS A229609 (September 2013). -/

namespace OMA.R_oeis_a229609_R1

open OMA.S_oeis_a229609 Filter Set
open scoped Topology

def H1 : Prop := ∀ i : Fin 4, ∀ k : ℕ,
  (![0.431270, 0.636059, 3.229697, 5.015914] : Fin 4 → ℝ) i ≤
    (T i.val k : ℝ) / 3^(k+1)
def H2 : Prop := ∀ i : Fin 4, ∃ k : ℕ,
  (T i.val k : ℝ) / 3^(k+1) <
    (![0.431271, 0.636060, 3.229698, 5.015915] : Fin 4 → ℝ) i

theorem ratio_antitone (r : ℕ) : Antitone (fun k : ℕ => (T r k : ℝ) / 3^(k+1)) := by
  apply antitone_nat_of_succ_le
  intro k
  have base : T r (k+1) ≤ 3 * T r k := by
    change step^[k+1] (start r) ≤ 3 * step^[k] (start r)
    rw [Function.iterate_succ_apply']
    exact (Nat.findGreatest_le (P := Nat.Prime) _).trans (Nat.sub_le _ _)
  have bc : (T r (k+1) : ℝ) ≤ 3 * (T r k : ℝ) := by exact_mod_cast base
  change (T r (k+1) : ℝ) / 3^(k+1+1) ≤ (T r k : ℝ) / 3^(k+1)
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ (3 : ℝ) (k+1)]
  nlinarith [mul_le_mul_of_nonneg_right bc (show 0 ≤ (3:ℝ)^(k+1) by positivity)]

theorem ratio_bddBelow (r : ℕ) :
    BddBelow (range (fun k : ℕ => (T r k : ℝ) / 3^(k+1))) := by
  refine ⟨0, ?_⟩
  rintro y ⟨k, rfl⟩
  positivity

theorem row_limit (r : ℕ) : RowLimit r (⨅ k : ℕ, (T r k : ℝ) / 3^(k+1)) :=
  tendsto_atTop_ciInf (ratio_antitone r) (ratio_bddBelow r)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a229609.main := by
  intro hlo hup
  have band (i : Fin 4) : ∃ c : ℝ, RowLimit i.val c ∧
      (![0.431270, 0.636059, 3.229697, 5.015914] : Fin 4 → ℝ) i ≤ c ∧
      c < (![0.431271, 0.636060, 3.229698, 5.015915] : Fin 4 → ℝ) i := by
    obtain ⟨k, hk⟩ := hup i
    exact ⟨_, row_limit i.val, le_ciInf (hlo i), (ciInf_le (ratio_bddBelow i.val) k).trans_lt hk⟩
  exact ⟨fun r => ⟨_, row_limit r⟩, band 0, band 1, band 2, band 3⟩

end OMA.R_oeis_a229609_R1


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

private def newStart (l : List ℕ) : ℕ :=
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
  rw [starts_succ 0, show starts 0 = [] from rfl, first]
  rfl
private theorem starts_two : starts 2 = [2,3] := by
  rw [starts_succ 1, starts_one, second]
  rfl
private theorem starts_three : starts 3 = [2,3,11] := by
  rw [starts_succ 2, starts_two, third]
  rfl
private theorem starts_four : starts 4 = [2,3,11,17] := by
  rw [starts_succ 3, starts_three, fourth]
  rfl

private theorem start0 : start 0 = 2 := by unfold start; rw [starts_one]; rfl
private theorem start1 : start 1 = 3 := by unfold start; rw [starts_two]; rfl
private theorem start2 : start 2 = 11 := by unfold start; rw [starts_three]; rfl
private theorem start3 : start 3 = 17 := by unfold start; rw [starts_four]; rfl

private def clean (p q : ℕ) : Bool :=
  (List.range (3*p-1-q)).all fun i => !decide (q+1+i).Prime

private theorem step_le {p q : ℕ} (hc : clean p q = true) : step p ≤ q := by
  by_contra! h
  have hmax : step p ≤ 3*p-1 := Nat.findGreatest_le _
  have hprime : (step p).Prime := Nat.findGreatest_of_ne_zero (P := Nat.Prime)
    (n := 3*p-1) rfl (by omega : step p ≠ 0)
  have hmem : step p - (q+1) ∈ List.range (3*p-1-q) := List.mem_range.mpr (by omega)
  have hbad := (List.all_eq_true.mp hc) _ hmem
  have hid : q+1+(step p-(q+1)) = step p := by omega
  simp [hid, hprime] at hbad

private def valid : ℕ → List ℕ → Bool
  | _, [] => true
  | p, q::xs => clean p q && valid q xs

private def terminal : ℕ → List ℕ → ℕ
  | p, [] => p
  | _, q::xs => terminal q xs

private theorem bound_orbit {a p : ℕ} (hap : a ≤ p) (xs : List ℕ) (hv : valid p xs = true) :
    step^[xs.length] a ≤ terminal p xs := by
  induction xs generalizing a p with
  | nil => exact hap
  | cons q xs ih =>
    obtain ⟨h, ht⟩ := Bool.and_eq_true.mp hv
    exact ih ((step_mono hap).trans (step_le h)) ht

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem upper_bounds : H2 := by
  intro i
  have certify (r p : ℕ) (xs : List ℕ) (hs : start r = p) (hv : valid p xs = true)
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
  · apply certify 0 2 [5,13,37,109,317,947,2837,8501,25471,76403,229199,687593,2062759,6188263] start0
    · decide +kernel
    · norm_num [terminal]
  · apply certify 1 3 [7,19,53,157,467,1399,4177,12527,37579,112691,338033,1014089,3042257,9126757] start1
    · decide +kernel
    · norm_num [terminal]
  · apply certify 2 11 [31,89,263,787,2357,7069,21193,63577,190717,572137,1716401,5149189,15447547,46342633] start2
    · decide +kernel
    · norm_num [terminal]
  · apply certify 3 17 [47,139,409,1223,3659,10973,32917,98737,296201,888557,2665669,7996997,23990969,71972891] start3
    · decide +kernel
    · norm_num [terminal]

end PrimeRowUpper

theorem OMA.solution : OMA.R_oeis_a229609_R1.H2 := PrimeRowUpper.upper_bounds

#print axioms OMA.solution
