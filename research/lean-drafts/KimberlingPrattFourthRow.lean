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

#print axioms OMA.R_oeis_a229609_R1.main


/-!
The modular exponentiation implementation is adapted from Rao Xiaojia's
Apache-2.0 licensed Mathlib.Tactic.Primality.Lucas, which postdates
this catalogue's pinned August 2026 Mathlib.
-/
namespace PrimePathCheck

def modPowerAux (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, n => a ^ n % m
  | fuel + 1, n => if n = 0 then 1 % m else
      (modPowerAux a m fuel (n / 16)) ^ 16 * a ^ (n % 16) % m

def modPower (a n m : ℕ) : ℕ := modPowerAux a m 64 n

theorem modPower_spec (a n m : ℕ) : modPower a n m = a ^ n % m := by
  suffices h : ∀ fuel e, modPowerAux a m fuel e = a ^ e % m from h 64 n
  intro fuel
  induction fuel with
  | zero => intro e; rfl
  | succ fuel ih =>
    intro e
    by_cases he : e = 0
    · simp [he, modPowerAux]
    · simp [modPowerAux, he, ih, ← ZMod.natCast_eq_natCast_iff', ← pow_mul,
        ← pow_add, Nat.div_add_mod']

def primeCheck (p a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  modPower a (p - 1) p == 1 &&
    fs.all (fun f => modPower a ((p - 1) / f.1) p != 1) &&
    (fs.map (fun f => f.1 ^ f.2)).prod == p - 1

theorem checked {p a : ℕ} {fs : List (ℕ × ℕ)}
    (hp : 1 < p) (hfs : ∀ f ∈ fs, f.1.Prime)
    (h : primeCheck p a fs = true) : p.Prime := by
  simp only [primeCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne] at h
  obtain ⟨⟨hw, hs⟩, hprod⟩ := h
  refine lucas_primality p a ?_ (fun q hq hdiv heq => ?_)
  · change ((a : ℕ) : ZMod p) ^ (p - 1) = 1
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← modPower_spec, hw, Nat.cast_one]
  · obtain ⟨_, hx, hqf⟩ := hq.prime.dvd_prod_iff.mp (hprod ▸ hdiv)
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (hfs f hf)).mp (hq.dvd_of_dvd_pow hqf)
    apply hs f hf
    rw [modPower_spec, ← ZMod.val_natCast, Nat.cast_pow, heq, ZMod.val_one'' (by omega)]

theorem cert2 : Nat.Prime 2 := Nat.prime_two

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000


theorem cert3 : Nat.Prime 3 :=
  checked (a := 2) (fs := [(2, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_nil _⟩) (by rfl)

theorem cert5 : Nat.Prime 5 :=
  checked (a := 2) (fs := [(2, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_nil _⟩) (by rfl)

theorem cert7 : Nat.Prime 7 :=
  checked (a := 3) (fs := [(2, 1), (3, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert11 : Nat.Prime 11 :=
  checked (a := 2) (fs := [(2, 1), (5, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert13 : Nat.Prime 13 :=
  checked (a := 2) (fs := [(2, 2), (3, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert17 : Nat.Prime 17 :=
  checked (a := 3) (fs := [(2, 4)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_nil _⟩) (by rfl)

theorem cert19 : Nat.Prime 19 :=
  checked (a := 2) (fs := [(2, 1), (3, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert23 : Nat.Prime 23 :=
  checked (a := 5) (fs := [(2, 1), (11, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert29 : Nat.Prime 29 :=
  checked (a := 2) (fs := [(2, 2), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert31 : Nat.Prime 31 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (5, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert37 : Nat.Prime 37 :=
  checked (a := 2) (fs := [(2, 2), (3, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert41 : Nat.Prime 41 :=
  checked (a := 6) (fs := [(2, 3), (5, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert43 : Nat.Prime 43 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert47 : Nat.Prime 47 :=
  checked (a := 5) (fs := [(2, 1), (23, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert53 : Nat.Prime 53 :=
  checked (a := 2) (fs := [(2, 2), (13, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert59 : Nat.Prime 59 :=
  checked (a := 2) (fs := [(2, 1), (29, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert61 : Nat.Prime 61 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (5, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert67 : Nat.Prime 67 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (11, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert71 : Nat.Prime 71 :=
  checked (a := 7) (fs := [(2, 1), (5, 1), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert73 : Nat.Prime 73 :=
  checked (a := 5) (fs := [(2, 3), (3, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert79 : Nat.Prime 79 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (13, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert83 : Nat.Prime 83 :=
  checked (a := 2) (fs := [(2, 1), (41, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert89 : Nat.Prime 89 :=
  checked (a := 3) (fs := [(2, 3), (11, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert97 : Nat.Prime 97 :=
  checked (a := 5) (fs := [(2, 5), (3, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert101 : Nat.Prime 101 :=
  checked (a := 2) (fs := [(2, 2), (5, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert103 : Nat.Prime 103 :=
  checked (a := 5) (fs := [(2, 1), (3, 1), (17, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert107 : Nat.Prime 107 :=
  checked (a := 2) (fs := [(2, 1), (53, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert53, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert109 : Nat.Prime 109 :=
  checked (a := 6) (fs := [(2, 2), (3, 3)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert113 : Nat.Prime 113 :=
  checked (a := 3) (fs := [(2, 4), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert127 : Nat.Prime 127 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert137 : Nat.Prime 137 :=
  checked (a := 3) (fs := [(2, 3), (17, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert139 : Nat.Prime 139 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (23, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert149 : Nat.Prime 149 :=
  checked (a := 2) (fs := [(2, 2), (37, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert151 : Nat.Prime 151 :=
  checked (a := 6) (fs := [(2, 1), (3, 1), (5, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert157 : Nat.Prime 157 :=
  checked (a := 5) (fs := [(2, 2), (3, 1), (13, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert163 : Nat.Prime 163 :=
  checked (a := 2) (fs := [(2, 1), (3, 4)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert167 : Nat.Prime 167 :=
  checked (a := 5) (fs := [(2, 1), (83, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert83, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert173 : Nat.Prime 173 :=
  checked (a := 2) (fs := [(2, 2), (43, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert179 : Nat.Prime 179 :=
  checked (a := 2) (fs := [(2, 1), (89, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert89, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert181 : Nat.Prime 181 :=
  checked (a := 2) (fs := [(2, 2), (3, 2), (5, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert191 : Nat.Prime 191 :=
  checked (a := 19) (fs := [(2, 1), (5, 1), (19, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert193 : Nat.Prime 193 :=
  checked (a := 5) (fs := [(2, 6), (3, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert197 : Nat.Prime 197 :=
  checked (a := 2) (fs := [(2, 2), (7, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert199 : Nat.Prime 199 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (11, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert211 : Nat.Prime 211 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (5, 1), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert223 : Nat.Prime 223 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (37, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert233 : Nat.Prime 233 :=
  checked (a := 3) (fs := [(2, 3), (29, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert239 : Nat.Prime 239 :=
  checked (a := 7) (fs := [(2, 1), (7, 1), (17, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert241 : Nat.Prime 241 :=
  checked (a := 7) (fs := [(2, 4), (3, 1), (5, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert251 : Nat.Prime 251 :=
  checked (a := 6) (fs := [(2, 1), (5, 3)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert269 : Nat.Prime 269 :=
  checked (a := 2) (fs := [(2, 2), (67, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert67, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert271 : Nat.Prime 271 :=
  checked (a := 6) (fs := [(2, 1), (3, 3), (5, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert277 : Nat.Prime 277 :=
  checked (a := 5) (fs := [(2, 2), (3, 1), (23, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert281 : Nat.Prime 281 :=
  checked (a := 3) (fs := [(2, 3), (5, 1), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert283 : Nat.Prime 283 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (47, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert293 : Nat.Prime 293 :=
  checked (a := 2) (fs := [(2, 2), (73, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert73, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert307 : Nat.Prime 307 :=
  checked (a := 5) (fs := [(2, 1), (3, 2), (17, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert331 : Nat.Prime 331 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (5, 1), (11, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert347 : Nat.Prime 347 :=
  checked (a := 2) (fs := [(2, 1), (173, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert173, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert359 : Nat.Prime 359 :=
  checked (a := 7) (fs := [(2, 1), (179, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert179, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert373 : Nat.Prime 373 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (31, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert379 : Nat.Prime 379 :=
  checked (a := 2) (fs := [(2, 1), (3, 3), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert383 : Nat.Prime 383 :=
  checked (a := 5) (fs := [(2, 1), (191, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert191, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert397 : Nat.Prime 397 :=
  checked (a := 5) (fs := [(2, 2), (3, 2), (11, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert409 : Nat.Prime 409 :=
  checked (a := 21) (fs := [(2, 3), (3, 1), (17, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert421 : Nat.Prime 421 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (5, 1), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert439 : Nat.Prime 439 :=
  checked (a := 15) (fs := [(2, 1), (3, 1), (73, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert73, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert449 : Nat.Prime 449 :=
  checked (a := 3) (fs := [(2, 6), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert463 : Nat.Prime 463 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (7, 1), (11, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert491 : Nat.Prime 491 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (7, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert499 : Nat.Prime 499 :=
  checked (a := 7) (fs := [(2, 1), (3, 1), (83, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert83, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert509 : Nat.Prime 509 :=
  checked (a := 2) (fs := [(2, 2), (127, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert127, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert541 : Nat.Prime 541 :=
  checked (a := 2) (fs := [(2, 2), (3, 3), (5, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert547 : Nat.Prime 547 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (7, 1), (13, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert569 : Nat.Prime 569 :=
  checked (a := 3) (fs := [(2, 3), (71, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert71, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert577 : Nat.Prime 577 :=
  checked (a := 5) (fs := [(2, 6), (3, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert587 : Nat.Prime 587 :=
  checked (a := 2) (fs := [(2, 1), (293, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert293, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert593 : Nat.Prime 593 :=
  checked (a := 3) (fs := [(2, 4), (37, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert599 : Nat.Prime 599 :=
  checked (a := 7) (fs := [(2, 1), (13, 1), (23, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert601 : Nat.Prime 601 :=
  checked (a := 7) (fs := [(2, 3), (3, 1), (5, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert653 : Nat.Prime 653 :=
  checked (a := 2) (fs := [(2, 2), (163, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert163, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert659 : Nat.Prime 659 :=
  checked (a := 2) (fs := [(2, 1), (7, 1), (47, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert677 : Nat.Prime 677 :=
  checked (a := 2) (fs := [(2, 2), (13, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert683 : Nat.Prime 683 :=
  checked (a := 5) (fs := [(2, 1), (11, 1), (31, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert691 : Nat.Prime 691 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (5, 1), (23, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert751 : Nat.Prime 751 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (5, 3)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert757 : Nat.Prime 757 :=
  checked (a := 2) (fs := [(2, 2), (3, 3), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert761 : Nat.Prime 761 :=
  checked (a := 6) (fs := [(2, 3), (5, 1), (19, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert773 : Nat.Prime 773 :=
  checked (a := 2) (fs := [(2, 2), (193, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert193, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert797 : Nat.Prime 797 :=
  checked (a := 2) (fs := [(2, 2), (199, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert199, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert853 : Nat.Prime 853 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (71, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert71, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert877 : Nat.Prime 877 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (73, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert73, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert907 : Nat.Prime 907 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (151, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert151, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert911 : Nat.Prime 911 :=
  checked (a := 17) (fs := [(2, 1), (5, 1), (7, 1), (13, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert929 : Nat.Prime 929 :=
  checked (a := 3) (fs := [(2, 5), (29, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert997 : Nat.Prime 997 :=
  checked (a := 7) (fs := [(2, 2), (3, 1), (83, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert83, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1019 : Nat.Prime 1019 :=
  checked (a := 2) (fs := [(2, 1), (509, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert509, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert1021 : Nat.Prime 1021 :=
  checked (a := 10) (fs := [(2, 2), (3, 1), (5, 1), (17, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1109 : Nat.Prime 1109 :=
  checked (a := 2) (fs := [(2, 2), (277, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert277, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert1129 : Nat.Prime 1129 :=
  checked (a := 11) (fs := [(2, 3), (3, 1), (47, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1153 : Nat.Prime 1153 :=
  checked (a := 5) (fs := [(2, 7), (3, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert1181 : Nat.Prime 1181 :=
  checked (a := 7) (fs := [(2, 2), (5, 1), (59, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert59, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1201 : Nat.Prime 1201 :=
  checked (a := 11) (fs := [(2, 4), (3, 1), (5, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1213 : Nat.Prime 1213 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (101, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert101, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1223 : Nat.Prime 1223 :=
  checked (a := 5) (fs := [(2, 1), (13, 1), (47, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1229 : Nat.Prime 1229 :=
  checked (a := 2) (fs := [(2, 2), (307, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert307, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert1259 : Nat.Prime 1259 :=
  checked (a := 2) (fs := [(2, 1), (17, 1), (37, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1301 : Nat.Prime 1301 :=
  checked (a := 2) (fs := [(2, 2), (5, 2), (13, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1303 : Nat.Prime 1303 :=
  checked (a := 6) (fs := [(2, 1), (3, 1), (7, 1), (31, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1307 : Nat.Prime 1307 :=
  checked (a := 2) (fs := [(2, 1), (653, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert653, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert1321 : Nat.Prime 1321 :=
  checked (a := 13) (fs := [(2, 3), (3, 1), (5, 1), (11, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1451 : Nat.Prime 1451 :=
  checked (a := 2) (fs := [(2, 1), (5, 2), (29, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1481 : Nat.Prime 1481 :=
  checked (a := 3) (fs := [(2, 3), (5, 1), (37, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1493 : Nat.Prime 1493 :=
  checked (a := 2) (fs := [(2, 2), (373, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert373, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert1559 : Nat.Prime 1559 :=
  checked (a := 19) (fs := [(2, 1), (19, 1), (41, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1567 : Nat.Prime 1567 :=
  checked (a := 3) (fs := [(2, 1), (3, 3), (29, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1583 : Nat.Prime 1583 :=
  checked (a := 5) (fs := [(2, 1), (7, 1), (113, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert113, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1597 : Nat.Prime 1597 :=
  checked (a := 11) (fs := [(2, 2), (3, 1), (7, 1), (19, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1613 : Nat.Prime 1613 :=
  checked (a := 3) (fs := [(2, 2), (13, 1), (31, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1789 : Nat.Prime 1789 :=
  checked (a := 6) (fs := [(2, 2), (3, 1), (149, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert149, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1811 : Nat.Prime 1811 :=
  checked (a := 6) (fs := [(2, 1), (5, 1), (181, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert181, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1861 : Nat.Prime 1861 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (5, 1), (31, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1877 : Nat.Prime 1877 :=
  checked (a := 2) (fs := [(2, 2), (7, 1), (67, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert67, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2003 : Nat.Prime 2003 :=
  checked (a := 5) (fs := [(2, 1), (7, 1), (11, 1), (13, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert2017 : Nat.Prime 2017 :=
  checked (a := 5) (fs := [(2, 5), (3, 2), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2111 : Nat.Prime 2111 :=
  checked (a := 7) (fs := [(2, 1), (5, 1), (211, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert211, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2143 : Nat.Prime 2143 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (7, 1), (17, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert2357 : Nat.Prime 2357 :=
  checked (a := 2) (fs := [(2, 2), (19, 1), (31, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2399 : Nat.Prime 2399 :=
  checked (a := 11) (fs := [(2, 1), (11, 1), (109, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert109, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2437 : Nat.Prime 2437 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (7, 1), (29, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert2459 : Nat.Prime 2459 :=
  checked (a := 2) (fs := [(2, 1), (1229, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1229, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert2609 : Nat.Prime 2609 :=
  checked (a := 3) (fs := [(2, 4), (163, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert163, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert2753 : Nat.Prime 2753 :=
  checked (a := 3) (fs := [(2, 6), (43, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert2801 : Nat.Prime 2801 :=
  checked (a := 3) (fs := [(2, 4), (5, 2), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3119 : Nat.Prime 3119 :=
  checked (a := 7) (fs := [(2, 1), (1559, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1559, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert3557 : Nat.Prime 3557 :=
  checked (a := 2) (fs := [(2, 2), (7, 1), (127, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert127, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3659 : Nat.Prime 3659 :=
  checked (a := 2) (fs := [(2, 1), (31, 1), (59, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert59, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3943 : Nat.Prime 3943 :=
  checked (a := 3) (fs := [(2, 1), (3, 3), (73, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert73, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert4099 : Nat.Prime 4099 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (683, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert683, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert4271 : Nat.Prime 4271 :=
  checked (a := 7) (fs := [(2, 1), (5, 1), (7, 1), (61, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert61, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert4339 : Nat.Prime 4339 :=
  checked (a := 10) (fs := [(2, 1), (3, 2), (241, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert241, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert4397 : Nat.Prime 4397 :=
  checked (a := 2) (fs := [(2, 2), (7, 1), (157, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert157, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert4481 : Nat.Prime 4481 :=
  checked (a := 3) (fs := [(2, 7), (5, 1), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert4517 : Nat.Prime 4517 :=
  checked (a := 2) (fs := [(2, 2), (1129, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1129, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert4799 : Nat.Prime 4799 :=
  checked (a := 7) (fs := [(2, 1), (2399, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert2399, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert5051 : Nat.Prime 5051 :=
  checked (a := 2) (fs := [(2, 1), (5, 2), (101, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert101, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert5059 : Nat.Prime 5059 :=
  checked (a := 2) (fs := [(2, 1), (3, 2), (281, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert281, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert5147 : Nat.Prime 5147 :=
  checked (a := 2) (fs := [(2, 1), (31, 1), (83, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert83, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert5471 : Nat.Prime 5471 :=
  checked (a := 7) (fs := [(2, 1), (5, 1), (547, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert547, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert5573 : Nat.Prime 5573 :=
  checked (a := 2) (fs := [(2, 2), (7, 1), (199, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert199, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert5851 : Nat.Prime 5851 :=
  checked (a := 2) (fs := [(2, 1), (3, 2), (5, 2), (13, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert6337 : Nat.Prime 6337 :=
  checked (a := 10) (fs := [(2, 6), (3, 2), (11, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert6481 : Nat.Prime 6481 :=
  checked (a := 7) (fs := [(2, 4), (3, 4), (5, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert6679 : Nat.Prime 6679 :=
  checked (a := 7) (fs := [(2, 1), (3, 2), (7, 1), (53, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert53, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert6833 : Nat.Prime 6833 :=
  checked (a := 3) (fs := [(2, 4), (7, 1), (61, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert61, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert6883 : Nat.Prime 6883 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (31, 1), (37, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert7243 : Nat.Prime 7243 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (17, 1), (71, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert71, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert7351 : Nat.Prime 7351 :=
  checked (a := 6) (fs := [(2, 1), (3, 1), (5, 2), (7, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert7433 : Nat.Prime 7433 :=
  checked (a := 3) (fs := [(2, 3), (929, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert929, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert7589 : Nat.Prime 7589 :=
  checked (a := 2) (fs := [(2, 2), (7, 1), (271, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert271, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert7829 : Nat.Prime 7829 :=
  checked (a := 2) (fs := [(2, 2), (19, 1), (103, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert103, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert8293 : Nat.Prime 8293 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (691, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert691, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert8573 : Nat.Prime 8573 :=
  checked (a := 2) (fs := [(2, 2), (2143, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert2143, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert8707 : Nat.Prime 8707 :=
  checked (a := 5) (fs := [(2, 1), (3, 1), (1451, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1451, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert8963 : Nat.Prime 8963 :=
  checked (a := 2) (fs := [(2, 1), (4481, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert4481, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert9403 : Nat.Prime 9403 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (1567, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1567, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert9679 : Nat.Prime 9679 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (1613, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1613, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert9721 : Nat.Prime 9721 :=
  checked (a := 7) (fs := [(2, 3), (3, 5), (5, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert9749 : Nat.Prime 9749 :=
  checked (a := 2) (fs := [(2, 2), (2437, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert2437, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert9781 : Nat.Prime 9781 :=
  checked (a := 6) (fs := [(2, 2), (3, 1), (5, 1), (163, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert163, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert9901 : Nat.Prime 9901 :=
  checked (a := 2) (fs := [(2, 2), (3, 2), (5, 2), (11, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert10973 : Nat.Prime 10973 :=
  checked (a := 2) (fs := [(2, 2), (13, 1), (211, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert211, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert11743 : Nat.Prime 11743 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (19, 1), (103, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert103, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert13099 : Nat.Prime 13099 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (37, 1), (59, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_cons.mpr ⟨cert59, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert13187 : Nat.Prime 13187 :=
  checked (a := 2) (fs := [(2, 1), (19, 1), (347, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert347, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert14867 : Nat.Prime 14867 :=
  checked (a := 2) (fs := [(2, 1), (7433, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7433, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert15937 : Nat.Prime 15937 :=
  checked (a := 7) (fs := [(2, 6), (3, 1), (83, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert83, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert17891 : Nat.Prime 17891 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (1789, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert1789, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert18217 : Nat.Prime 18217 :=
  checked (a := 7) (fs := [(2, 3), (3, 2), (11, 1), (23, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert19163 : Nat.Prime 19163 :=
  checked (a := 2) (fs := [(2, 1), (11, 1), (13, 1), (67, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert67, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert20759 : Nat.Prime 20759 :=
  checked (a := 7) (fs := [(2, 1), (97, 1), (107, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert97, List.forall_mem_cons.mpr ⟨cert107, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert22193 : Nat.Prime 22193 :=
  checked (a := 3) (fs := [(2, 4), (19, 1), (73, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert73, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert22409 : Nat.Prime 22409 :=
  checked (a := 3) (fs := [(2, 3), (2801, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert2801, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert25037 : Nat.Prime 25037 :=
  checked (a := 2) (fs := [(2, 2), (11, 1), (569, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert569, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert26687 : Nat.Prime 26687 :=
  checked (a := 5) (fs := [(2, 1), (11, 1), (1213, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert1213, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert29063 : Nat.Prime 29063 :=
  checked (a := 10) (fs := [(2, 1), (11, 1), (1321, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert1321, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert32917 : Nat.Prime 32917 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (13, 1), (211, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert211, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert33037 : Nat.Prime 33037 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (2753, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert2753, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert33851 : Nat.Prime 33851 :=
  checked (a := 2) (fs := [(2, 1), (5, 2), (677, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert677, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert38333 : Nat.Prime 38333 :=
  checked (a := 2) (fs := [(2, 2), (7, 1), (37, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert39857 : Nat.Prime 39857 :=
  checked (a := 3) (fs := [(2, 4), (47, 1), (53, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_cons.mpr ⟨cert53, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert40801 : Nat.Prime 40801 :=
  checked (a := 13) (fs := [(2, 5), (3, 1), (5, 2), (17, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert41117 : Nat.Prime 41117 :=
  checked (a := 2) (fs := [(2, 2), (19, 1), (541, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert541, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert44263 : Nat.Prime 44263 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (2459, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert2459, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert44819 : Nat.Prime 44819 :=
  checked (a := 2) (fs := [(2, 1), (22409, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert22409, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert45061 : Nat.Prime 45061 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (5, 1), (751, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert751, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert52121 : Nat.Prime 52121 :=
  checked (a := 3) (fs := [(2, 3), (5, 1), (1303, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert1303, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert53381 : Nat.Prime 53381 :=
  checked (a := 2) (fs := [(2, 2), (5, 1), (17, 1), (157, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert157, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert53923 : Nat.Prime 53923 :=
  checked (a := 5) (fs := [(2, 1), (3, 1), (11, 1), (19, 1), (43, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert74719 : Nat.Prime 74719 :=
  checked (a := 7) (fs := [(2, 1), (3, 2), (7, 1), (593, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert593, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert74857 : Nat.Prime 74857 :=
  checked (a := 5) (fs := [(2, 3), (3, 1), (3119, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert3119, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert76667 : Nat.Prime 76667 :=
  checked (a := 2) (fs := [(2, 1), (38333, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert38333, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert79181 : Nat.Prime 79181 :=
  checked (a := 2) (fs := [(2, 2), (5, 1), (37, 1), (107, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_cons.mpr ⟨cert107, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert87071 : Nat.Prime 87071 :=
  checked (a := 17) (fs := [(2, 1), (5, 1), (8707, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert8707, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert89203 : Nat.Prime 89203 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (14867, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert14867, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert92567 : Nat.Prime 92567 :=
  checked (a := 5) (fs := [(2, 1), (31, 1), (1493, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert1493, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert98491 : Nat.Prime 98491 :=
  checked (a := 7) (fs := [(2, 1), (3, 1), (5, 1), (7, 2), (67, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert67, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert98737 : Nat.Prime 98737 :=
  checked (a := 5) (fs := [(2, 4), (3, 1), (11, 2), (17, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert105683 : Nat.Prime 105683 :=
  checked (a := 2) (fs := [(2, 1), (53, 1), (997, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert53, List.forall_mem_cons.mpr ⟨cert997, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert116989 : Nat.Prime 116989 :=
  checked (a := 10) (fs := [(2, 2), (3, 1), (9749, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert9749, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert119851 : Nat.Prime 119851 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (5, 2), (17, 1), (47, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert122201 : Nat.Prime 122201 :=
  checked (a := 3) (fs := [(2, 3), (5, 2), (13, 1), (47, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert146011 : Nat.Prime 146011 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (5, 1), (31, 1), (157, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert157, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert153001 : Nat.Prime 153001 :=
  checked (a := 11) (fs := [(2, 3), (3, 2), (5, 3), (17, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert171529 : Nat.Prime 171529 :=
  checked (a := 11) (fs := [(2, 3), (3, 1), (7, 1), (1021, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert1021, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert174143 : Nat.Prime 174143 :=
  checked (a := 5) (fs := [(2, 1), (87071, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert87071, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert188369 : Nat.Prime 188369 :=
  checked (a := 3) (fs := [(2, 4), (61, 1), (193, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert61, List.forall_mem_cons.mpr ⟨cert193, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert200297 : Nat.Prime 200297 :=
  checked (a := 3) (fs := [(2, 3), (25037, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert25037, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert203857 : Nat.Prime 203857 :=
  checked (a := 5) (fs := [(2, 4), (3, 1), (31, 1), (137, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert137, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert206821 : Nat.Prime 206821 :=
  checked (a := 2) (fs := [(2, 2), (3, 3), (5, 1), (383, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert383, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert229939 : Nat.Prime 229939 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (19, 1), (2017, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert2017, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert231611 : Nat.Prime 231611 :=
  checked (a := 6) (fs := [(2, 1), (5, 1), (19, 1), (23, 1), (53, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert53, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert235397 : Nat.Prime 235397 :=
  checked (a := 2) (fs := [(2, 2), (7, 2), (1201, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert1201, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert244403 : Nat.Prime 244403 :=
  checked (a := 2) (fs := [(2, 1), (122201, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert122201, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert296201 : Nat.Prime 296201 :=
  checked (a := 3) (fs := [(2, 3), (5, 2), (1481, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert1481, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert301211 : Nat.Prime 301211 :=
  checked (a := 7) (fs := [(2, 1), (5, 1), (7, 1), (13, 1), (331, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert331, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert308311 : Nat.Prime 308311 :=
  checked (a := 6) (fs := [(2, 1), (3, 1), (5, 1), (43, 1), (239, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_cons.mpr ⟨cert239, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert336491 : Nat.Prime 336491 :=
  checked (a := 10) (fs := [(2, 1), (5, 1), (7, 1), (11, 1), (19, 1), (23, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert342863 : Nat.Prime 342863 :=
  checked (a := 5) (fs := [(2, 1), (13, 1), (13187, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert13187, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert399263 : Nat.Prime 399263 :=
  checked (a := 5) (fs := [(2, 1), (17, 1), (11743, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert11743, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert431881 : Nat.Prime 431881 :=
  checked (a := 22) (fs := [(2, 3), (3, 1), (5, 1), (59, 1), (61, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert59, List.forall_mem_cons.mpr ⟨cert61, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert437681 : Nat.Prime 437681 :=
  checked (a := 6) (fs := [(2, 4), (5, 1), (5471, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert5471, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert478111 : Nat.Prime 478111 :=
  checked (a := 6) (fs := [(2, 1), (3, 1), (5, 1), (15937, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert15937, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert516053 : Nat.Prime 516053 :=
  checked (a := 3) (fs := [(2, 2), (17, 1), (7589, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert7589, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert626033 : Nat.Prime 626033 :=
  checked (a := 3) (fs := [(2, 4), (11, 1), (3557, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert3557, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert672983 : Nat.Prime 672983 :=
  checked (a := 5) (fs := [(2, 1), (336491, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert336491, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert697513 : Nat.Prime 697513 :=
  checked (a := 5) (fs := [(2, 3), (3, 1), (29063, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert29063, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert747283 : Nat.Prime 747283 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (269, 1), (463, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert269, List.forall_mem_cons.mpr ⟨cert463, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert761399 : Nat.Prime 761399 :=
  checked (a := 7) (fs := [(2, 1), (11, 1), (53, 1), (653, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert53, List.forall_mem_cons.mpr ⟨cert653, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert852751 : Nat.Prime 852751 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (5, 3), (379, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert379, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert862769 : Nat.Prime 862769 :=
  checked (a := 3) (fs := [(2, 4), (53923, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert53923, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert888557 : Nat.Prime 888557 :=
  checked (a := 2) (fs := [(2, 2), (17, 1), (73, 1), (179, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert73, List.forall_mem_cons.mpr ⟨cert179, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1009937 : Nat.Prime 1009937 :=
  checked (a := 3) (fs := [(2, 4), (17, 1), (47, 1), (79, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_cons.mpr ⟨cert79, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1032107 : Nat.Prime 1032107 :=
  checked (a := 2) (fs := [(2, 1), (516053, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert516053, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert1081163 : Nat.Prime 1081163 :=
  checked (a := 2) (fs := [(2, 1), (97, 1), (5573, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert97, List.forall_mem_cons.mpr ⟨cert5573, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1189333 : Nat.Prime 1189333 :=
  checked (a := 2) (fs := [(2, 2), (3, 2), (33037, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert33037, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1321951 : Nat.Prime 1321951 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (5, 2), (7, 1), (1259, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert1259, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert1407599 : Nat.Prime 1407599 :=
  checked (a := 7) (fs := [(2, 1), (103, 1), (6833, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert103, List.forall_mem_cons.mpr ⟨cert6833, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1522799 : Nat.Prime 1522799 :=
  checked (a := 11) (fs := [(2, 1), (761399, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert761399, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert1643843 : Nat.Prime 1643843 :=
  checked (a := 5) (fs := [(2, 1), (19, 1), (181, 1), (239, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert181, List.forall_mem_cons.mpr ⟨cert239, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1745231 : Nat.Prime 1745231 :=
  checked (a := 11) (fs := [(2, 1), (5, 1), (199, 1), (877, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert199, List.forall_mem_cons.mpr ⟨cert877, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1809149 : Nat.Prime 1809149 :=
  checked (a := 2) (fs := [(2, 2), (11, 1), (41117, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert41117, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1811759 : Nat.Prime 1811759 :=
  checked (a := 11) (fs := [(2, 1), (13, 1), (17, 1), (4099, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert4099, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert2068211 : Nat.Prime 2068211 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (206821, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert206821, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2095997 : Nat.Prime 2095997 :=
  checked (a := 2) (fs := [(2, 2), (7, 1), (74857, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert74857, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2336177 : Nat.Prime 2336177 :=
  checked (a := 3) (fs := [(2, 4), (146011, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert146011, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert2665669 : Nat.Prime 2665669 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (17, 1), (73, 1), (179, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert73, List.forall_mem_cons.mpr ⟨cert179, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert2759269 : Nat.Prime 2759269 :=
  checked (a := 6) (fs := [(2, 2), (3, 1), (229939, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert229939, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3045599 : Nat.Prime 3045599 :=
  checked (a := 7) (fs := [(2, 1), (1522799, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1522799, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert3365041 : Nat.Prime 3365041 :=
  checked (a := 17) (fs := [(2, 4), (3, 1), (5, 1), (7, 1), (2003, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert2003, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert3490463 : Nat.Prime 3490463 :=
  checked (a := 5) (fs := [(2, 1), (1745231, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1745231, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert3926249 : Nat.Prime 3926249 :=
  checked (a := 3) (fs := [(2, 3), (271, 1), (1811, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert271, List.forall_mem_cons.mpr ⟨cert1811, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3939641 : Nat.Prime 3939641 :=
  checked (a := 3) (fs := [(2, 3), (5, 1), (98491, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert98491, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert4153477 : Nat.Prime 4153477 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (19, 1), (18217, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert18217, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert4724947 : Nat.Prime 4724947 :=
  checked (a := 2) (fs := [(2, 1), (3, 3), (17, 1), (5147, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert5147, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert7798489 : Nat.Prime 7798489 :=
  checked (a := 11) (fs := [(2, 3), (3, 1), (293, 1), (1109, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert293, List.forall_mem_cons.mpr ⟨cert1109, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert7859581 : Nat.Prime 7859581 :=
  checked (a := 6) (fs := [(2, 2), (3, 1), (5, 1), (29, 1), (4517, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert4517, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert7996997 : Nat.Prime 7996997 :=
  checked (a := 2) (fs := [(2, 2), (7, 2), (40801, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert40801, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert9863059 : Nat.Prime 9863059 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (1643843, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1643843, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert12499801 : Nat.Prime 12499801 :=
  checked (a := 7) (fs := [(2, 3), (3, 1), (5, 2), (83, 1), (251, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert83, List.forall_mem_cons.mpr ⟨cert251, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert23990969 : Nat.Prime 23990969 :=
  checked (a := 3) (fs := [(2, 3), (449, 1), (6679, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert449, List.forall_mem_cons.mpr ⟨cert6679, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert26351359 : Nat.Prime 26351359 :=
  checked (a := 6) (fs := [(2, 1), (3, 1), (11, 1), (399263, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert399263, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert27892481 : Nat.Prime 27892481 :=
  checked (a := 3) (fs := [(2, 8), (5, 1), (7, 1), (11, 1), (283, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert283, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert29343959 : Nat.Prime 29343959 :=
  checked (a := 7) (fs := [(2, 1), (7, 1), (2095997, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert2095997, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert36520391 : Nat.Prime 36520391 :=
  checked (a := 13) (fs := [(2, 1), (5, 1), (761, 1), (4799, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert761, List.forall_mem_cons.mpr ⟨cert4799, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert37952471 : Nat.Prime 37952471 :=
  checked (a := 13) (fs := [(2, 1), (5, 1), (41, 1), (92567, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_cons.mpr ⟨cert92567, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert45177553 : Nat.Prime 45177553 :=
  checked (a := 10) (fs := [(2, 4), (3, 2), (7, 1), (44819, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert44819, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert46035859 : Nat.Prime 46035859 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (11, 1), (697513, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert697513, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert53838839 : Nat.Prime 53838839 :=
  checked (a := 13) (fs := [(2, 1), (43, 1), (626033, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_cons.mpr ⟨cert626033, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert55410629 : Nat.Prime 55410629 :=
  checked (a := 2) (fs := [(2, 2), (7, 1), (13, 1), (191, 1), (797, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert191, List.forall_mem_cons.mpr ⟨cert797, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert57154939 : Nat.Prime 57154939 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (239, 1), (39857, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert239, List.forall_mem_cons.mpr ⟨cert39857, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert57373621 : Nat.Prime 57373621 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (5, 1), (73, 1), (13099, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert73, List.forall_mem_cons.mpr ⟨cert13099, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert58687919 : Nat.Prime 58687919 :=
  checked (a := 11) (fs := [(2, 1), (29343959, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert29343959, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert64372463 : Nat.Prime 64372463 :=
  checked (a := 5) (fs := [(2, 1), (7, 1), (11, 1), (43, 1), (9721, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_cons.mpr ⟨cert9721, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert66186929 : Nat.Prime 66186929 :=
  checked (a := 3) (fs := [(2, 4), (601, 1), (6883, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert601, List.forall_mem_cons.mpr ⟨cert6883, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert71820457 : Nat.Prime 71820457 :=
  checked (a := 5) (fs := [(2, 3), (3, 1), (19, 1), (239, 1), (659, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert239, List.forall_mem_cons.mpr ⟨cert659, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert71972891 : Nat.Prime 71972891 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (11, 1), (73, 1), (8963, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert73, List.forall_mem_cons.mpr ⟨cert8963, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert73040783 : Nat.Prime 73040783 :=
  checked (a := 5) (fs := [(2, 1), (36520391, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert36520391, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert87536201 : Nat.Prime 87536201 :=
  checked (a := 3) (fs := [(2, 3), (5, 2), (437681, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert437681, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert107677679 : Nat.Prime 107677679 :=
  checked (a := 7) (fs := [(2, 1), (53838839, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert53838839, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert110821259 : Nat.Prime 110821259 :=
  checked (a := 2) (fs := [(2, 1), (55410629, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert55410629, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert165387983 : Nat.Prime 165387983 :=
  checked (a := 5) (fs := [(2, 1), (439, 1), (188369, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert439, List.forall_mem_cons.mpr ⟨cert188369, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert215918671 : Nat.Prime 215918671 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (5, 1), (11, 1), (73, 1), (8963, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert73, List.forall_mem_cons.mpr ⟨cert8963, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert230261233 : Nat.Prime 230261233 :=
  checked (a := 5) (fs := [(2, 4), (3, 1), (757, 1), (6337, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert757, List.forall_mem_cons.mpr ⟨cert6337, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert308582531 : Nat.Prime 308582531 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (61, 2), (8293, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert61, List.forall_mem_cons.mpr ⟨cert8293, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert396852011 : Nat.Prime 396852011 :=
  checked (a := 6) (fs := [(2, 1), (5, 1), (37, 1), (137, 1), (7829, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_cons.mpr ⟨cert137, List.forall_mem_cons.mpr ⟨cert7829, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert498241697 : Nat.Prime 498241697 :=
  checked (a := 3) (fs := [(2, 5), (83, 1), (149, 1), (1259, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert83, List.forall_mem_cons.mpr ⟨cert149, List.forall_mem_cons.mpr ⟨cert1259, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert615388757 : Nat.Prime 615388757 :=
  checked (a := 2) (fs := [(2, 2), (499, 1), (308311, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert499, List.forall_mem_cons.mpr ⟨cert308311, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert647755991 : Nat.Prime 647755991 :=
  checked (a := 11) (fs := [(2, 1), (5, 1), (7, 2), (1321951, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert1321951, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert647942413 : Nat.Prime 647942413 :=
  checked (a := 17) (fs := [(2, 2), (3, 1), (13, 1), (4153477, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert4153477, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1660067831 : Nat.Prime 1660067831 :=
  checked (a := 11) (fs := [(2, 1), (5, 1), (1861, 1), (89203, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert1861, List.forall_mem_cons.mpr ⟨cert89203, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1943267929 : Nat.Prime 1943267929 :=
  checked (a := 13) (fs := [(2, 3), (3, 1), (7, 1), (1597, 1), (7243, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert1597, List.forall_mem_cons.mpr ⟨cert7243, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert2335614863 : Nat.Prime 2335614863 :=
  checked (a := 5) (fs := [(2, 1), (7, 1), (19, 1), (37, 1), (307, 1), (773, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_cons.mpr ⟨cert307, List.forall_mem_cons.mpr ⟨cert773, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert5829803779 : Nat.Prime 5829803779 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (17, 1), (57154939, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert57154939, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert6054026999 : Nat.Prime 6054026999 :=
  checked (a := 11) (fs := [(2, 1), (409, 1), (1877, 1), (3943, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert409, List.forall_mem_cons.mpr ⟨cert1877, List.forall_mem_cons.mpr ⟨cert3943, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert7329687223 : Nat.Prime 7329687223 :=
  checked (a := 5) (fs := [(2, 1), (3, 1), (11, 1), (13, 1), (193, 1), (44263, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert193, List.forall_mem_cons.mpr ⟨cert44263, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert9349851149 : Nat.Prime 9349851149 :=
  checked (a := 2) (fs := [(2, 2), (11, 1), (17, 1), (12499801, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert12499801, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert11329553489 : Nat.Prime 11329553489 :=
  checked (a := 3) (fs := [(2, 4), (11, 1), (64372463, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert64372463, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert17489411333 : Nat.Prime 17489411333 :=
  checked (a := 2) (fs := [(2, 2), (5851, 1), (747283, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5851, List.forall_mem_cons.mpr ⟨cert747283, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert18699702299 : Nat.Prime 18699702299 :=
  checked (a := 2) (fs := [(2, 1), (9349851149, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert9349851149, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert19383033721 : Nat.Prime 19383033721 :=
  checked (a := 43) (fs := [(2, 3), (3, 1), (5, 1), (41, 1), (3939641, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_cons.mpr ⟨cert3939641, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert28558493713 : Nat.Prime 28558493713 :=
  checked (a := 5) (fs := [(2, 4), (3, 2), (7, 1), (53, 1), (409, 1), (1307, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert53, List.forall_mem_cons.mpr ⟨cert409, List.forall_mem_cons.mpr ⟨cert1307, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert36510385013 : Nat.Prime 36510385013 :=
  checked (a := 2) (fs := [(2, 2), (23, 1), (396852011, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert396852011, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert42764199259 : Nat.Prime 42764199259 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (11, 1), (647942413, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert647942413, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert52468233997 : Nat.Prime 52468233997 :=
  checked (a := 5) (fs := [(2, 2), (3, 1), (5851, 1), (747283, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5851, List.forall_mem_cons.mpr ⟨cert747283, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert69956761597 : Nat.Prime 69956761597 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (29, 1), (233, 1), (862769, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert233, List.forall_mem_cons.mpr ⟨cert862769, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert100223782343 : Nat.Prime 100223782343 :=
  checked (a := 5) (fs := [(2, 1), (23, 1), (2111, 1), (1032107, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert2111, List.forall_mem_cons.mpr ⟨cert1032107, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert101296838359 : Nat.Prime 101296838359 :=
  checked (a := 6) (fs := [(2, 1), (3, 3), (907, 1), (2068211, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert907, List.forall_mem_cons.mpr ⟨cert2068211, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert106250762573 : Nat.Prime 106250762573 :=
  checked (a := 2) (fs := [(2, 2), (577, 1), (46035859, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert577, List.forall_mem_cons.mpr ⟨cert46035859, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert130784112259 : Nat.Prime 130784112259 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (17, 1), (421, 1), (3045599, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert421, List.forall_mem_cons.mpr ⟨cert3045599, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert157404701977 : Nat.Prime 157404701977 :=
  checked (a := 5) (fs := [(2, 3), (3, 1), (29, 2), (7798489, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert7798489, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert163750641961 : Nat.Prime 163750641961 :=
  checked (a := 17) (fs := [(2, 3), (3, 1), (5, 1), (19, 1), (71820457, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert71820457, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert245625962941 : Nat.Prime 245625962941 :=
  checked (a := 2) (fs := [(2, 2), (3, 2), (5, 1), (19, 1), (71820457, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert71820457, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert261795832187 : Nat.Prime 261795832187 :=
  checked (a := 2) (fs := [(2, 1), (7, 1), (18699702299, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert18699702299, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert400625191157 : Nat.Prime 400625191157 :=
  checked (a := 2) (fs := [(2, 2), (23, 1), (29, 1), (83, 1), (1809149, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert83, List.forall_mem_cons.mpr ⟨cert1809149, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert472214105929 : Nat.Prime 472214105929 :=
  checked (a := 7) (fs := [(2, 3), (3, 2), (29, 2), (7798489, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert7798489, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1416642317767 : Nat.Prime 1416642317767 :=
  checked (a := 6) (fs := [(2, 1), (3, 2), (13, 1), (6054026999, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert6054026999, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert2514324984791 : Nat.Prime 2514324984791 :=
  checked (a := 14) (fs := [(2, 1), (5, 1), (74719, 1), (3365041, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert74719, List.forall_mem_cons.mpr ⟨cert3365041, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert2663466076633 : Nat.Prime 2663466076633 :=
  checked (a := 5) (fs := [(2, 3), (3, 1), (17, 1), (251, 1), (499, 1), (52121, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert251, List.forall_mem_cons.mpr ⟨cert499, List.forall_mem_cons.mpr ⟨cert52121, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert2997678465113 : Nat.Prime 2997678465113 :=
  checked (a := 3) (fs := [(2, 3), (206821, 1), (1811759, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert206821, List.forall_mem_cons.mpr ⟨cert1811759, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert4249926953299 : Nat.Prime 4249926953299 :=
  checked (a := 2) (fs := [(2, 1), (3, 3), (13, 1), (6054026999, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert6054026999, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert4712324979367 : Nat.Prime 4712324979367 :=
  checked (a := 6) (fs := [(2, 1), (3, 2), (261795832187, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert261795832187, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert5028649969583 : Nat.Prime 5028649969583 :=
  checked (a := 5) (fs := [(2, 1), (2514324984791, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert2514324984791, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert5329206160207 : Nat.Prime 5329206160207 :=
  checked (a := 21) (fs := [(2, 1), (3, 1), (113, 1), (137, 1), (57373621, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert113, List.forall_mem_cons.mpr ⟨cert137, List.forall_mem_cons.mpr ⟨cert57373621, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert7901153392003 : Nat.Prime 7901153392003 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (13, 1), (101296838359, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert101296838359, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert12429272382959 : Nat.Prime 12429272382959 :=
  checked (a := 11) (fs := [(2, 1), (19, 1), (31, 1), (73, 1), (109, 1), (137, 1), (9679, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert73, List.forall_mem_cons.mpr ⟨cert109, List.forall_mem_cons.mpr ⟨cert137, List.forall_mem_cons.mpr ⟨cert9679, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert12619465701617 : Nat.Prime 12619465701617 :=
  checked (a := 3) (fs := [(2, 4), (1583, 1), (498241697, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1583, List.forall_mem_cons.mpr ⟨cert498241697, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert12749780859877 : Nat.Prime 12749780859877 :=
  checked (a := 2) (fs := [(2, 2), (3, 2), (45061, 1), (7859581, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert45061, List.forall_mem_cons.mpr ⟨cert7859581, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert13838950660439 : Nat.Prime 13838950660439 :=
  checked (a := 7) (fs := [(2, 1), (179, 1), (359, 1), (107677679, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert179, List.forall_mem_cons.mpr ⟨cert359, List.forall_mem_cons.mpr ⟨cert107677679, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert16255633524941 : Nat.Prime 16255633524941 :=
  checked (a := 2) (fs := [(2, 2), (5, 1), (37, 1), (9403, 1), (2336177, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_cons.mpr ⟨cert9403, List.forall_mem_cons.mpr ⟨cert2336177, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert38249342579629 : Nat.Prime 38249342579629 :=
  checked (a := 2) (fs := [(2, 2), (3, 3), (45061, 1), (7859581, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert45061, List.forall_mem_cons.mpr ⟨cert7859581, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert47123249793671 : Nat.Prime 47123249793671 :=
  checked (a := 14) (fs := [(2, 1), (5, 1), (4712324979367, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert4712324979367, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert57374013869429 : Nat.Prime 57374013869429 :=
  checked (a := 2) (fs := [(2, 2), (244403, 1), (58687919, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert244403, List.forall_mem_cons.mpr ⟨cert58687919, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert114748027738859 : Nat.Prime 114748027738859 :=
  checked (a := 2) (fs := [(2, 1), (57374013869429, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert57374013869429, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert176235771534769 : Nat.Prime 176235771534769 :=
  checked (a := 39) (fs := [(2, 4), (3, 3), (11, 1), (997, 1), (4339, 1), (8573, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert997, List.forall_mem_cons.mpr ⟨cert4339, List.forall_mem_cons.mpr ⟨cert8573, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert344244083216503 : Nat.Prime 344244083216503 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (7, 2), (41, 1), (28558493713, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_cons.mpr ⟨cert28558493713, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert377707486604249 : Nat.Prime 377707486604249 :=
  checked (a := 3) (fs := [(2, 3), (153001, 1), (308582531, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert153001, List.forall_mem_cons.mpr ⟨cert308582531, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1032732249649411 : Nat.Prime 1032732249649411 :=
  checked (a := 26) (fs := [(2, 1), (3, 1), (5, 1), (17, 1), (23, 1), (203857, 1), (431881, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert203857, List.forall_mem_cons.mpr ⟨cert431881, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert1274762767289239 : Nat.Prime 1274762767289239 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (37, 1), (1153, 1), (1660067831, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_cons.mpr ⟨cert1153, List.forall_mem_cons.mpr ⟨cert1660067831, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert2868216226400741 : Nat.Prime 2868216226400741 :=
  checked (a := 2) (fs := [(2, 2), (5, 1), (53, 1), (4397, 1), (615388757, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert53, List.forall_mem_cons.mpr ⟨cert4397, List.forall_mem_cons.mpr ⟨cert615388757, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert3098196748948183 : Nat.Prime 3098196748948183 :=
  checked (a := 5) (fs := [(2, 1), (3, 1), (7, 1), (1009937, 1), (73040783, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert1009937, List.forall_mem_cons.mpr ⟨cert73040783, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert5881732890581299 : Nat.Prime 5881732890581299 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (9781, 1), (100223782343, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert9781, List.forall_mem_cons.mpr ⟨cert100223782343, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert9294590246844547 : Nat.Prime 9294590246844547 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (7, 1), (1009937, 1), (73040783, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert1009937, List.forall_mem_cons.mpr ⟨cert73040783, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert21779216646266753 : Nat.Prime 21779216646266753 :=
  checked (a := 3) (fs := [(2, 7), (1301, 1), (130784112259, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1301, List.forall_mem_cons.mpr ⟨cert130784112259, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert27883770740533583 : Nat.Prime 27883770740533583 :=
  checked (a := 5) (fs := [(2, 1), (7, 1), (852751, 1), (2335614863, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert852751, List.forall_mem_cons.mpr ⟨cert2335614863, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert83651312221600727 : Nat.Prime 83651312221600727 :=
  checked (a := 5) (fs := [(2, 1), (97, 1), (911, 1), (4271, 1), (110821259, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert97, List.forall_mem_cons.mpr ⟨cert911, List.forall_mem_cons.mpr ⟨cert4271, List.forall_mem_cons.mpr ⟨cert110821259, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert141161589373951177 : Nat.Prime 141161589373951177 :=
  checked (a := 7) (fs := [(2, 3), (3, 1), (5881732890581299, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5881732890581299, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert196024652723071451 : Nat.Prime 196024652723071451 :=
  checked (a := 2) (fs := [(2, 1), (5, 2), (677, 2), (17891, 1), (478111, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert677, List.forall_mem_cons.mpr ⟨cert17891, List.forall_mem_cons.mpr ⟨cert478111, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert250953936664802117 : Nat.Prime 250953936664802117 :=
  checked (a := 2) (fs := [(2, 2), (797, 1), (1189333, 1), (66186929, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert797, List.forall_mem_cons.mpr ⟨cert1189333, List.forall_mem_cons.mpr ⟨cert66186929, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert752861809994406293 : Nat.Prime 752861809994406293 :=
  checked (a := 2) (fs := [(2, 2), (1019, 1), (5059, 1), (36510385013, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1019, List.forall_mem_cons.mpr ⟨cert5059, List.forall_mem_cons.mpr ⟨cert36510385013, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1969915379975171911 : Nat.Prime 1969915379975171911 :=
  checked (a := 6) (fs := [(2, 1), (3, 3), (5, 1), (587, 1), (12429272382959, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert587, List.forall_mem_cons.mpr ⟨cert12429272382959, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert2258585429983218871 : Nat.Prime 2258585429983218871 :=
  checked (a := 6) (fs := [(2, 1), (3, 1), (5, 1), (17, 2), (101, 1), (251, 1), (599, 1), (773, 1), (22193, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert101, List.forall_mem_cons.mpr ⟨cert251, List.forall_mem_cons.mpr ⟨cert599, List.forall_mem_cons.mpr ⟨cert773, List.forall_mem_cons.mpr ⟨cert22193, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert2744181297429610879 : Nat.Prime 2744181297429610879 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (7, 1), (21779216646266753, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert21779216646266753, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert6775756289949656549 : Nat.Prime 6775756289949656549 :=
  checked (a := 3) (fs := [(2, 2), (7, 1), (11, 1), (53, 1), (877, 1), (171529, 1), (2759269, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert53, List.forall_mem_cons.mpr ⟨cert877, List.forall_mem_cons.mpr ⟨cert171529, List.forall_mem_cons.mpr ⟨cert2759269, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert20327268869848969489 : Nat.Prime 20327268869848969489 :=
  checked (a := 7) (fs := [(2, 4), (3, 2), (141161589373951177, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert141161589373951177, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert60981806609546908457 : Nat.Prime 60981806609546908457 :=
  checked (a := 5) (fs := [(2, 3), (7, 1), (37, 1), (167, 1), (176235771534769, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_cons.mpr ⟨cert167, List.forall_mem_cons.mpr ⟨cert176235771534769, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert182945419828640725279 : Nat.Prime 182945419828640725279 :=
  checked (a := 6) (fs := [(2, 1), (3, 1), (11, 1), (200297, 1), (13838950660439, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert200297, List.forall_mem_cons.mpr ⟨cert13838950660439, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert548836259485922175829 : Nat.Prime 548836259485922175829 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (41, 1), (491, 1), (853, 1), (2663466076633, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_cons.mpr ⟨cert491, List.forall_mem_cons.mpr ⟨cert853, List.forall_mem_cons.mpr ⟨cert2663466076633, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert1646508778457766527401 : Nat.Prime 1646508778457766527401 :=
  checked (a := 7) (fs := [(2, 3), (3, 1), (5, 2), (2744181297429610879, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert2744181297429610879, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert4939526335373299582189 : Nat.Prime 4939526335373299582189 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (29, 1), (301211, 1), (47123249793671, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert301211, List.forall_mem_cons.mpr ⟨cert47123249793671, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert14818579006119898746547 : Nat.Prime 14818579006119898746547 :=
  checked (a := 3) (fs := [(2, 1), (3, 6), (61, 1), (181, 1), (197, 1), (53381, 1), (87536201, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert61, List.forall_mem_cons.mpr ⟨cert181, List.forall_mem_cons.mpr ⟨cert197, List.forall_mem_cons.mpr ⟨cert53381, List.forall_mem_cons.mpr ⟨cert87536201, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert44455737018359696239517 : Nat.Prime 44455737018359696239517 :=
  checked (a := 2) (fs := [(2, 2), (61, 1), (541, 1), (26687, 1), (12619465701617, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert61, List.forall_mem_cons.mpr ⟨cert541, List.forall_mem_cons.mpr ⟨cert26687, List.forall_mem_cons.mpr ⟨cert12619465701617, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert133367211055079088718523 : Nat.Prime 133367211055079088718523 :=
  checked (a := 2) (fs := [(2, 1), (33851, 1), (1969915379975171911, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert33851, List.forall_mem_cons.mpr ⟨cert1969915379975171911, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert400101633165237266155537 : Nat.Prime 400101633165237266155537 :=
  checked (a := 13) (fs := [(2, 4), (3, 2), (7, 1), (151, 1), (223, 1), (761, 1), (342863, 1), (45177553, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert151, List.forall_mem_cons.mpr ⟨cert223, List.forall_mem_cons.mpr ⟨cert761, List.forall_mem_cons.mpr ⟨cert342863, List.forall_mem_cons.mpr ⟨cert45177553, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert1200304899495711798466543 : Nat.Prime 1200304899495711798466543 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (105683, 1), (4724947, 1), (400625191157, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert105683, List.forall_mem_cons.mpr ⟨cert4724947, List.forall_mem_cons.mpr ⟨cert400625191157, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert3600914697998610271830017 : Nat.Prime 3600914697998610271830017 :=
  checked (a := 3) (fs := [(2, 41), (9901, 1), (165387983, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert9901, List.forall_mem_cons.mpr ⟨cert165387983, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert10802744093514244722524161 : Nat.Prime 10802744093514244722524161 :=
  checked (a := 13) (fs := [(2, 42), (3, 1), (5, 1), (163750641961, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert163750641961, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert32408232280476763469905921 : Nat.Prime 32408232280476763469905921 :=
  checked (a := 14) (fs := [(2, 43), (3, 1), (5, 1), (245625962941, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert245625962941, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert97224696841263164642295809 : Nat.Prime 97224696841263164642295809 :=
  checked (a := 3) (fs := [(2, 44), (79, 1), (69956761597, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert79, List.forall_mem_cons.mpr ⟨cert69956761597, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert291674090523156175229288449 : Nat.Prime 291674090523156175229288449 :=
  checked (a := 7) (fs := [(2, 44), (3, 1), (1407599, 1), (3926249, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1407599, List.forall_mem_cons.mpr ⟨cert3926249, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert875022271568043558618267649 : Nat.Prime 875022271568043558618267649 :=
  checked (a := 7) (fs := [(2, 45), (3, 2), (13, 1), (29, 1), (7329687223, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert7329687223, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert2625066814703462172785115137 : Nat.Prime 2625066814703462172785115137 :=
  checked (a := 5) (fs := [(2, 46), (7, 1), (5329206160207, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert5329206160207, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert7875200444110034674634457089 : Nat.Prime 7875200444110034674634457089 :=
  checked (a := 3) (fs := [(2, 47), (11, 1), (449, 1), (11329553489, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert449, List.forall_mem_cons.mpr ⟨cert11329553489, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert23625601332309415613115138049 : Nat.Prime 23625601332309415613115138049 :=
  checked (a := 7) (fs := [(2, 48), (3, 1), (37, 1), (76667, 1), (9863059, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_cons.mpr ⟨cert76667, List.forall_mem_cons.mpr ⟨cert9863059, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert70876803996917550790230409217 : Nat.Prime 70876803996917550790230409217 :=
  checked (a := 3) (fs := [(2, 48), (11, 1), (1181, 1), (19383033721, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert1181, List.forall_mem_cons.mpr ⟨cert19383033721, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert212630411990742800746506354689 : Nat.Prime 212630411990742800746506354689 :=
  checked (a := 3) (fs := [(2, 49), (377707486604249, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert377707486604249, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert637891235972209824891056160769 : Nat.Prime 637891235972209824891056160769 :=
  checked (a := 19) (fs := [(2, 50), (3, 3), (7, 1), (2997678465113, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert2997678465113, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1913673707916610334374752157697 : Nat.Prime 1913673707916610334374752157697 :=
  checked (a := 3) (fs := [(2, 51), (13, 2), (5028649969583, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert5028649969583, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert5741021123749788218927796453377 : Nat.Prime 5741021123749788218927796453377 :=
  checked (a := 3) (fs := [(2, 52), (73, 1), (241, 1), (20759, 1), (3490463, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert73, List.forall_mem_cons.mpr ⟨cert241, List.forall_mem_cons.mpr ⟨cert20759, List.forall_mem_cons.mpr ⟨cert3490463, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert17223063371248797203230340677633 : Nat.Prime 17223063371248797203230340677633 :=
  checked (a := 5) (fs := [(2, 52), (3, 1), (1274762767289239, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1274762767289239, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert51669190113745882702933129166849 : Nat.Prime 51669190113745882702933129166849 :=
  checked (a := 3) (fs := [(2, 53), (7, 1), (19163, 1), (42764199259, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert19163, List.forall_mem_cons.mpr ⟨cert42764199259, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert155007570341236648309682111250433 : Nat.Prime 155007570341236648309682111250433 :=
  checked (a := 5) (fs := [(2, 54), (3, 1), (2868216226400741, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert2868216226400741, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert465022711023706215948554870980609 : Nat.Prime 465022711023706215948554870980609 :=
  checked (a := 11) (fs := [(2, 55), (3, 5), (73, 1), (672983, 1), (1081163, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert73, List.forall_mem_cons.mpr ⟨cert672983, List.forall_mem_cons.mpr ⟨cert1081163, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert1395068133071110325193553232265217 : Nat.Prime 1395068133071110325193553232265217 :=
  checked (a := 10) (fs := [(2, 56), (3, 1), (397, 1), (16255633524941, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert397, List.forall_mem_cons.mpr ⟨cert16255633524941, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert4185204399213320887517494386884609 : Nat.Prime 4185204399213320887517494386884609 :=
  checked (a := 3) (fs := [(2, 56), (7351, 1), (7901153392003, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7351, List.forall_mem_cons.mpr ⟨cert7901153392003, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert12555613197639947314284953082003457 : Nat.Prime 12555613197639947314284953082003457 :=
  checked (a := 5) (fs := [(2, 57), (3, 1), (13, 1), (79181, 1), (119851, 1), (235397, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert79181, List.forall_mem_cons.mpr ⟨cert119851, List.forall_mem_cons.mpr ⟨cert235397, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert37666839592919746682715541105278977 : Nat.Prime 37666839592919746682715541105278977 :=
  checked (a := 3) (fs := [(2, 58), (7, 2), (67, 1), (547, 1), (2609, 1), (27892481, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert67, List.forall_mem_cons.mpr ⟨cert547, List.forall_mem_cons.mpr ⟨cert2609, List.forall_mem_cons.mpr ⟨cert27892481, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert113000518778759100256414189735641089 : Nat.Prime 113000518778759100256414189735641089 :=
  checked (a := 3) (fs := [(2, 59), (196024652723071451, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert196024652723071451, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert339001556336276835565415460344168449 : Nat.Prime 339001556336276835565415460344168449 :=
  checked (a := 19) (fs := [(2, 60), (3, 2), (53, 1), (101, 1), (231611, 1), (26351359, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert53, List.forall_mem_cons.mpr ⟨cert101, List.forall_mem_cons.mpr ⟨cert231611, List.forall_mem_cons.mpr ⟨cert26351359, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert1017004669008830430603427076980604929 : Nat.Prime 1017004669008830430603427076980604929 :=
  checked (a := 13) (fs := [(2, 60), (3, 1), (7, 1), (61, 1), (6481, 1), (106250762573, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert61, List.forall_mem_cons.mpr ⟨cert6481, List.forall_mem_cons.mpr ⟨cert106250762573, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert3051014007026491272210615652625416193 : Nat.Prime 3051014007026491272210615652625416193 :=
  checked (a := 3) (fs := [(2, 61), (59, 1), (5051, 1), (116989, 1), (37952471, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert59, List.forall_mem_cons.mpr ⟨cert5051, List.forall_mem_cons.mpr ⟨cert116989, List.forall_mem_cons.mpr ⟨cert37952471, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert9153042021079473754374085709106511873 : Nat.Prime 9153042021079473754374085709106511873 :=
  checked (a := 5) (fs := [(2, 62), (3, 1), (7, 1), (2357, 1), (174143, 1), (230261233, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert2357, List.forall_mem_cons.mpr ⟨cert174143, List.forall_mem_cons.mpr ⟨cert230261233, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)


end PrimePathCheck
namespace PrimeRowLowerFinite
open OMA.S_oeis_a229609 PrimePathCheck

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



private theorem path_step {p q r k : ℕ} (prev : p ≤ T r k) (hp : q.Prime) (h : q < 3*p) :
    q ≤ T r (k+1) := by
  change q ≤ step^[k+1] (start r)
  rw [Function.iterate_succ_apply']
  apply Nat.le_findGreatest (P := Nat.Prime) _ hp
  change q ≤ 3*T r k - 1
  omega

theorem bound3 : (5.015914:ℝ) ≤ ((T 3 75 : ℝ)/3^76)*(1-(3:ℝ)/100000000) := by
  have h0 : 17 ≤ T 3 0 := by change 17 ≤ start 3; rw [start3]
  have h1 := path_step h0 cert47 (by decide)
  have h2 := path_step h1 cert139 (by decide)
  have h3 := path_step h2 cert409 (by decide)
  have h4 := path_step h3 cert1223 (by decide)
  have h5 := path_step h4 cert3659 (by decide)
  have h6 := path_step h5 cert10973 (by decide)
  have h7 := path_step h6 cert32917 (by decide)
  have h8 := path_step h7 cert98737 (by decide)
  have h9 := path_step h8 cert296201 (by decide)
  have h10 := path_step h9 cert888557 (by decide)
  have h11 := path_step h10 cert2665669 (by decide)
  have h12 := path_step h11 cert7996997 (by decide)
  have h13 := path_step h12 cert23990969 (by decide)
  have h14 := path_step h13 cert71972891 (by decide)
  have h15 := path_step h14 cert215918671 (by decide)
  have h16 := path_step h15 cert647755991 (by decide)
  have h17 := path_step h16 cert1943267929 (by decide)
  have h18 := path_step h17 cert5829803779 (by decide)
  have h19 := path_step h18 cert17489411333 (by decide)
  have h20 := path_step h19 cert52468233997 (by decide)
  have h21 := path_step h20 cert157404701977 (by decide)
  have h22 := path_step h21 cert472214105929 (by decide)
  have h23 := path_step h22 cert1416642317767 (by decide)
  have h24 := path_step h23 cert4249926953299 (by decide)
  have h25 := path_step h24 cert12749780859877 (by decide)
  have h26 := path_step h25 cert38249342579629 (by decide)
  have h27 := path_step h26 cert114748027738859 (by decide)
  have h28 := path_step h27 cert344244083216503 (by decide)
  have h29 := path_step h28 cert1032732249649411 (by decide)
  have h30 := path_step h29 cert3098196748948183 (by decide)
  have h31 := path_step h30 cert9294590246844547 (by decide)
  have h32 := path_step h31 cert27883770740533583 (by decide)
  have h33 := path_step h32 cert83651312221600727 (by decide)
  have h34 := path_step h33 cert250953936664802117 (by decide)
  have h35 := path_step h34 cert752861809994406293 (by decide)
  have h36 := path_step h35 cert2258585429983218871 (by decide)
  have h37 := path_step h36 cert6775756289949656549 (by decide)
  have h38 := path_step h37 cert20327268869848969489 (by decide)
  have h39 := path_step h38 cert60981806609546908457 (by decide)
  have h40 := path_step h39 cert182945419828640725279 (by decide)
  have h41 := path_step h40 cert548836259485922175829 (by decide)
  have h42 := path_step h41 cert1646508778457766527401 (by decide)
  have h43 := path_step h42 cert4939526335373299582189 (by decide)
  have h44 := path_step h43 cert14818579006119898746547 (by decide)
  have h45 := path_step h44 cert44455737018359696239517 (by decide)
  have h46 := path_step h45 cert133367211055079088718523 (by decide)
  have h47 := path_step h46 cert400101633165237266155537 (by decide)
  have h48 := path_step h47 cert1200304899495711798466543 (by decide)
  have h49 := path_step h48 cert3600914697998610271830017 (by decide)
  have h50 := path_step h49 cert10802744093514244722524161 (by decide)
  have h51 := path_step h50 cert32408232280476763469905921 (by decide)
  have h52 := path_step h51 cert97224696841263164642295809 (by decide)
  have h53 := path_step h52 cert291674090523156175229288449 (by decide)
  have h54 := path_step h53 cert875022271568043558618267649 (by decide)
  have h55 := path_step h54 cert2625066814703462172785115137 (by decide)
  have h56 := path_step h55 cert7875200444110034674634457089 (by decide)
  have h57 := path_step h56 cert23625601332309415613115138049 (by decide)
  have h58 := path_step h57 cert70876803996917550790230409217 (by decide)
  have h59 := path_step h58 cert212630411990742800746506354689 (by decide)
  have h60 := path_step h59 cert637891235972209824891056160769 (by decide)
  have h61 := path_step h60 cert1913673707916610334374752157697 (by decide)
  have h62 := path_step h61 cert5741021123749788218927796453377 (by decide)
  have h63 := path_step h62 cert17223063371248797203230340677633 (by decide)
  have h64 := path_step h63 cert51669190113745882702933129166849 (by decide)
  have h65 := path_step h64 cert155007570341236648309682111250433 (by decide)
  have h66 := path_step h65 cert465022711023706215948554870980609 (by decide)
  have h67 := path_step h66 cert1395068133071110325193553232265217 (by decide)
  have h68 := path_step h67 cert4185204399213320887517494386884609 (by decide)
  have h69 := path_step h68 cert12555613197639947314284953082003457 (by decide)
  have h70 := path_step h69 cert37666839592919746682715541105278977 (by decide)
  have h71 := path_step h70 cert113000518778759100256414189735641089 (by decide)
  have h72 := path_step h71 cert339001556336276835565415460344168449 (by decide)
  have h73 := path_step h72 cert1017004669008830430603427076980604929 (by decide)
  have h74 := path_step h73 cert3051014007026491272210615652625416193 (by decide)
  have h75 := path_step h74 cert9153042021079473754374085709106511873 (by decide)
  have hr : (9153042021079473754374085709106511873:ℝ) ≤ (T 3 75 : ℝ) := by exact_mod_cast h75
  calc (5.015914:ℝ) ≤ ((9153042021079473754374085709106511873:ℝ)/3^76)*(1-(3:ℝ)/100000000) := by norm_num
       _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hr (by positivity)) (by norm_num)


end PrimeRowLowerFinite
#print axioms PrimeRowLowerFinite.bound3
